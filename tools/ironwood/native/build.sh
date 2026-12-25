#!/usr/bin/env bash
# Build narrow scratch-only instrumentation. Requires a populated Cargo cache.
set -euo pipefail

if [[ $# != 5 ]]; then
    echo "usage: $0 MAIN_WORKTREE V7_WORKTREE PINNED_ZEBRA_CHECKOUT CARGO_REGISTRY_CACHE NEW_SCRATCH_DIR" >&2
    exit 2
fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
main=$(cd "$1" && pwd)
v7=$(cd "$2" && pwd)
zebra=$(cd "$3" && pwd)
registry=$(cd "$4" && pwd)
mkdir "$5"
work=$(cd "$5" && pwd)

main_pin=263d702bd70f771e94743c01ce158a497ca38b37
v7_pin=3fa275b55c0324022045ff5bb9ee131e4d5020a3
zebra_pin=534549fe6b4c851b4785515fd03380cbea9e1a23
export RUSTUP_TOOLCHAIN=1.100.0
jobs=${CARGO_BUILD_JOBS:-4}

cd "$work"
mkdir -p src/main/vendor/zebra src/v7 logs
printf '%s\n' "main $main_pin" "v7 $v7_pin" "zebra $zebra_pin" > source-pins.txt
rustc -Vv > compiler.txt
cargo -V >> compiler.txt

git -C "$main" archive "$main_pin" Cargo.toml profiles xtask crates/{offline-native,validation-core,validation-runner,zebra-oracle} | tar -xf - -C src/main
git -C "$v7" archive "$v7_pin" crates/{offline-native,shielded-native} | tar -xf - -C src/v7
git -C "$zebra" archive "$zebra_pin" | tar -xf - -C src/main/vendor/zebra
cp -R src/main src/historical-original
cp -R src/v7 src/control

# Authenticate the .crate archives against the locked SHA256, then extract fresh.
for row in \
    'orchard-0.16.0 4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f' \
    'halo2_proofs-0.4.1 d886268046f1ceedd464c95382a64c7e86520b029b18e02ee92bf94f5120817d'; do
    read -r crate checksum <<< "$row"
    printf '%s  %s\n' "$checksum" "$registry/$crate.crate" | shasum -c -a 256
    tar -xf "$registry/$crate.crate" -C src
    patch --batch -s -p1 -d "src/$crate" < "$here/patches/$crate.patch"
done
patch --batch -s -p1 -d src/main < "$here/patches/historical.patch"
patch --batch -s -p1 -d src/control < "$here/patches/v7-controls.patch"

# Cargo path overrides keep the lockfiles and dependency graph unchanged. The
# plain workers never see those overrides or the qualification-only mutations.
paths="paths=['$work/src/orchard-0.16.0','$work/src/halo2_proofs-0.4.1']"
for route in v7 historical; do
    case "$route" in
        v7) manifest=src/v7/crates/shielded-native/Cargo.toml; original_manifest=$manifest; control_manifest=src/control/crates/shielded-native/Cargo.toml; binary=shielded-native ;;
        historical) manifest=src/main/crates/offline-native/Cargo.toml; original_manifest=src/historical-original/crates/offline-native/Cargo.toml; binary=historical-canopy-reference ;;
    esac
    CARGO_TARGET_DIR="$work/target-original-$route" cargo build -j "$jobs" --release --locked --offline --manifest-path "$original_manifest" --no-default-features --bin "$binary" > "logs/$route-original.log" 2>&1
    CARGO_TARGET_DIR="$work/target-capture-$route" cargo build -j "$jobs" --release --locked --offline --manifest-path "$manifest" --no-default-features --bin "$binary" --config "$paths" > "logs/$route-capture.log" 2>&1
    if [[ "$route" == v7 ]]; then
        CARGO_TARGET_DIR="$work/target-control" cargo build -j "$jobs" --release --locked --offline --manifest-path "$control_manifest" --no-default-features --bin "$binary" --config "$paths" > logs/v7-control.log 2>&1
    fi
done
