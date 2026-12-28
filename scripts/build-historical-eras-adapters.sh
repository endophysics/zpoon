#!/usr/bin/env bash
# Build the full-era adapters against configured SDKs; instrument the legacy
# verifier translation unit without modifying its pinned checkout.
set -Eeuo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ $# -ne 5 ]]; then
  printf 'usage: %s LEGACY_SDK ERA_SDK OUTPUT_DIR SOURCE_ARCHIVES PARAMS\n' "$0" >&2
  exit 2
fi
LEGACY_SDK="$1"
ERA_SDK="$2"
OUT_DIR="$3"
INPUTS="$4"
PARAMS="$5"
LEGACY_ARCHIVE="$INPUTS/zcash-0512e9eb00f97172346e0fac854625d59771e4f7.tar.gz"
ERA_ARCHIVE="$INPUTS/zcash-6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d.tar.gz"
FRAGMENT="$ROOT/crates/historical-native/eras/Makefile"
LEGACY_SOURCE="$ROOT/crates/historical-native/eras/legacy_era_adapter.cpp"
ERA_SOURCE="$ROOT/crates/historical-native/eras/modern_era_adapter.cpp"
ERA_OFFLINE_POLICY="$ROOT/crates/historical-native/eras/offline_deprecation.cpp"
ERA_LIFECYCLE_CHECK="$ROOT/tests/historical_mainnet_lifecycle.cpp"

fail() { printf '%s\n' "historical-eras: $*" >&2; exit 2; }
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | awk '{print $1}'; else shasum -a 256 "$1" | awk '{print $1}'; fi; }
configured_sdk() { [[ -f "$1/src/Makefile" && -f "$1/src/config/bitcoin-config.h" ]] || fail "SDK is not configured: $1"; [[ -x "$1/src/zcashd" || -x "$1/src/.libs/zcashd" ]] || fail "SDK is not built: $1/src/zcashd"; }

MODE="${HISTORICAL_ERA_BUILD:-all}"
case "$MODE" in legacy) configured_sdk "$LEGACY_SDK";; modern) configured_sdk "$ERA_SDK";; all) configured_sdk "$LEGACY_SDK"; configured_sdk "$ERA_SDK";; *) fail "invalid build selection: $MODE";; esac
[[ -f "$FRAGMENT" && -f "$LEGACY_SOURCE" && -f "$ERA_SOURCE" ]] || fail "missing full-era adapter sources"
[[ -f "$LEGACY_ARCHIVE" && -f "$ERA_ARCHIVE" ]] || fail "missing captured source archive"
[[ "$(sha256 "$LEGACY_ARCHIVE")" == "715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f" ]] || fail "legacy source archive hash mismatch"
[[ "$(sha256 "$ERA_ARCHIVE")" == "f821bdd35612b030c977798cbd13038cc6972eca925d9a66b979f0eb6993ca54" ]] || fail "era source archive hash mismatch"

for file in sprout-verifying.key sprout-proving.key sapling-spend.params sapling-output.params sprout-groth16.params; do [[ -f "$PARAMS/$file" ]] || fail "missing required parameter: $file"; done
[[ "$(sha256 "$PARAMS/sprout-verifying.key")" == "4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82" ]] || fail "Sprout verifying key hash mismatch"
[[ "$(sha256 "$PARAMS/sprout-proving.key")" == "8bc20a7f013b2b58970cddd2e7ea028975c88ae7ceb9259a5344a16bc2c0eef7" ]] || fail "Sprout proving key hash mismatch"
[[ "$(sha256 "$PARAMS/sapling-spend.params")" == "8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13" ]] || fail "Sapling spend parameter hash mismatch"
[[ "$(sha256 "$PARAMS/sapling-output.params")" == "2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4" ]] || fail "Sapling output parameter hash mismatch"
[[ "$(sha256 "$PARAMS/sprout-groth16.params")" == "b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50" ]] || fail "Sprout Groth16 parameter hash mismatch"

mkdir -p "$OUT_DIR"
if [[ "$MODE" == legacy || "$MODE" == all ]]; then
  legacy_observed="$(cd "$OUT_DIR" && pwd)/legacy-observed"
  python3 "$ROOT/scripts/legacy-era-sources.py" "$LEGACY_ARCHIVE" "$LEGACY_SDK" "$legacy_observed"
  legacy_src="$(cd "$LEGACY_SDK/src" && pwd)"
  make -C "$legacy_src" -f "$FRAGMENT" historical-era-adapter \
    ERA_ADAPTER_INCLUDE_FLAGS="-I$ROOT/crates/historical-native/eras -I$legacy_src/zcash -I$legacy_src/zcash/circuit -I$legacy_src/snark -DBINARY_OUTPUT -DMONTGOMERY_OUTPUT -DCURVE_ALT_BN128 -DBOOST_SPIRIT_THREADSAFE -DSTATIC" \
    ERA_ADAPTER_SOURCES="$LEGACY_SOURCE $legacy_observed/legacy_observed_joinsplit.cpp" \
    ERA_ADAPTER_OUTPUT="$OUT_DIR/historical-era-legacy"
  printf '%s\n' "built $OUT_DIR/historical-era-legacy"
fi
if [[ "$MODE" == modern || "$MODE" == all ]]; then
  probe_dir="$(mktemp -d "$OUT_DIR/.era-lifecycle.XXXXXXXX")"
  trap 'rm -rf -- "$probe_dir"' EXIT
  make -C "$ERA_SDK/src" -f "$FRAGMENT" historical-era-adapter \
    ERA_ADAPTER_SOURCES="$ERA_LIFECYCLE_CHECK $ERA_OFFLINE_POLICY" ERA_ADAPTER_OUTPUT="$probe_dir/probe"
  "$probe_dir/probe" "$probe_dir"
  make -C "$ERA_SDK/src" -f "$FRAGMENT" historical-era-adapter \
    ERA_ADAPTER_SOURCES="$ERA_SOURCE $ERA_OFFLINE_POLICY" ERA_ADAPTER_OUTPUT="$OUT_DIR/historical-era-modern"
  printf '%s\n' "checked Mainnet offline lifecycle; built $OUT_DIR/historical-era-modern"
fi
