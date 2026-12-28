#!/usr/bin/env bash
# Use Zebra's checked-in generated RPC sources. Host protoc versions must not
# rewrite the immutable reference checkout; QA wallet builds are not adapter work.
set -Eeuo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
ORIGINAL_PATH="$PATH"
CARGO_BIN="$(command -v cargo)"
TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT/target}"
GENERATED_RPC="$ROOT/vendor/zebra/zebra-rpc/proto/__generated__"
unset PROTOC ZALLET

if [[ $# -lt 1 || $# -gt 2 ]]; then
    printf 'usage: %s context|seeded|offline|historical [build|check|test|clippy]\n' "${BASH_SOURCE[0]}" >&2
    exit 2
fi

case "$1" in
    context) ADAPTER="context-oracle" ;;
    seeded) ADAPTER="seeded-provider" ;;
    offline|historical) ADAPTER="offline-native" ;;
    *)
        printf 'unknown Zebra adapter workspace: %s\n' "$1" >&2
        exit 2
        ;;
esac
case "${2:-build}" in
    build|check|test|clippy) ACTION="${2:-build}" ;;
    *)
        printf 'usage: %s context|seeded|offline|historical [build|check|test|clippy]\n' "${BASH_SOURCE[0]}" >&2
        exit 2
        ;;
esac
MANIFEST="$ROOT/crates/$ADAPTER/Cargo.toml"
LOCKFILE="$ROOT/crates/$ADAPTER/Cargo.lock"

[[ -f "$MANIFEST" ]] || { printf 'Adapter build: missing manifest %s\n' "$MANIFEST" >&2; exit 2; }
[[ -f "$LOCKFILE" ]] || { printf 'Adapter build: missing lockfile %s\n' "$LOCKFILE" >&2; exit 2; }
[[ -d "$GENERATED_RPC" ]] || { printf 'Adapter build: missing checked-in RPC sources %s\n' "$GENERATED_RPC" >&2; exit 2; }

TOOLS="$(mktemp -d "${TMPDIR:-/tmp}/zpoon-reference-build.XXXXXX")"
FIND_BIN="$(PATH="$ORIGINAL_PATH" command -v find)"
SORT_BIN="$(PATH="$ORIGINAL_PATH" command -v sort)"
CMP_BIN="$(PATH="$ORIGINAL_PATH" command -v cmp)"
RM_BIN="$(PATH="$ORIGINAL_PATH" command -v rm)"
if SHA256_BIN="$(PATH="$ORIGINAL_PATH" command -v sha256sum)"; then
    SHA256_COMMAND=("$SHA256_BIN")
elif SHA256_BIN="$(PATH="$ORIGINAL_PATH" command -v shasum)"; then
    SHA256_COMMAND=("$SHA256_BIN" -a 256)
else
    printf 'Adapter build: neither sha256sum nor shasum is available\n' >&2
    "$RM_BIN" -rf -- "$TOOLS"
    exit 2
fi
GENERATED_BEFORE="$TOOLS/generated-rpc.before.sha256"
GENERATED_AFTER="$TOOLS/generated-rpc.after.sha256"

snapshot_generated_rpc() {
    (
        cd "$GENERATED_RPC"
        "$FIND_BIN" . -type f -print | LC_ALL=C "$SORT_BIN" |
            while IFS= read -r file; do
                "${SHA256_COMMAND[@]}" "$file"
            done
    )
}

snapshot_generated_rpc >"$GENERATED_BEFORE"

cleanup() {
    local status=$?
    set +e
    if ! snapshot_generated_rpc >"$GENERATED_AFTER"; then
        printf 'Adapter build: unable to verify checked-in RPC sources after %s\n' "$ACTION" >&2
        status=2
    elif ! "$CMP_BIN" -s "$GENERATED_BEFORE" "$GENERATED_AFTER"; then
        printf 'Adapter build: refusing generated RPC source rewrite during %s\n' "$ACTION" >&2
        status=2
    fi
    "$RM_BIN" -rf -- "$TOOLS"
    trap - EXIT
    exit "$status"
}
trap cleanup EXIT

# Preserve explicitly needed build tools from any directory containing protoc,
# but never expose protoc itself to the upstream discovery branch.
for program in cargo rustc rustdoc rustup cmake pkg-config make ninja; do
    resolved="$(PATH="$ORIGINAL_PATH" command -v "$program" || true)"
    if [[ -n "$resolved" && -x "$resolved" && "$resolved" = /* ]]; then
        ln -s -- "$resolved" "$TOOLS/$program"
    fi
done

FILTERED=""
IFS=: read -r -a directories <<< "$ORIGINAL_PATH"
for directory in "${directories[@]}"; do
    [[ -n "$directory" ]] || continue
    if [[ -x "$directory/protoc" ]]; then
        continue
    fi
    FILTERED="${FILTERED:+$FILTERED:}$directory"
done
export PATH="$TOOLS${FILTERED:+:$FILTERED}"
if command -v protoc >/dev/null 2>&1; then
    printf 'Adapter build: protoc remains visible; refusing to mutate the reference checkout\n' >&2
    exit 2
fi

CARGO_OPTIONS=(
    --offline
    --locked
    --release
    --manifest-path "$MANIFEST"
    --target-dir "$TARGET_DIR"
)

case "$ACTION" in
    build)
        if [[ "$1" == historical ]]; then
            # Only the indexed qualification prefix needs the old Ed25519
            # verifier. Keep its symbols out of the Zebra process and bind the
            # exact executable, not just its name, into that process.
            SODIUM="${ZPOON_LEGACY_SODIUM_PREFIX:?set to the pinned libsodium 1.0.15 install}"
            HELPER="$TARGET_DIR/release/historical-pre-canopy-signature"
            mkdir -p -- "$TARGET_DIR/release"
            "${CC:-cc}" -O2 -Wall -Wextra -Werror -I"$SODIUM/include" \
                "$ROOT/crates/historical-native/eras/pre_canopy_verify.c" \
                "$SODIUM/lib/libsodium.a" -o "$TOOLS/historical-pre-canopy-signature"
            # Exactly 128 zero bytes must yield a verifier refusal. A version
            # or initialization failure is operational and must stop the build.
            if [[ "$(dd if=/dev/zero bs=128 count=1 2>/dev/null | "$TOOLS/historical-pre-canopy-signature")" != 0 ]]; then
                printf 'historical: incompatible pre-Canopy verifier\n' >&2
                exit 2
            fi
            pin="$("${SHA256_COMMAND[@]}" "$TOOLS/historical-pre-canopy-signature")"
            export ZPOON_PRE_CANOPY_VERIFIER_SHA256="${pin%% *}"
            "$CARGO_BIN" build "${CARGO_OPTIONS[@]}" --bin historical-canopy-reference
            mv -- "$TOOLS/historical-pre-canopy-signature" "$HELPER"
            "${SHA256_COMMAND[@]}" "$HELPER" "$TARGET_DIR/release/historical-canopy-reference"
        elif [[ "$ADAPTER" == offline-native ]]; then
            "$CARGO_BIN" build "${CARGO_OPTIONS[@]}" --bin offline-native --example offline_checks
        else
            "$CARGO_BIN" build "${CARGO_OPTIONS[@]}"
        fi
        ;;
    check)
        "$CARGO_BIN" check "${CARGO_OPTIONS[@]}"
        ;;
    test)
        "$CARGO_BIN" test "${CARGO_OPTIONS[@]}" --all-targets
        ;;
    clippy)
        "$CARGO_BIN" clippy "${CARGO_OPTIONS[@]}" --all-targets --no-deps -- -D warnings
        ;;
esac
