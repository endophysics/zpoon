#!/bin/sh
# Build the two experimental fixture tools against an existing, matching
# offline-native dependency build. This does not modify that build directory.
# Usage: sh tools/nu8_suffix_spends_build.sh DEPS_DIR RAND_0_10_RLIB OUTPUT_DIR
# DEPS_DIR must come from crates/offline-native built with rustc 1.91.0;
# RAND_0_10_RLIB is the rand 0.10.3 rlib in that same dependency directory.
set -eu
[ "$#" -eq 3 ] || { echo 'expected DEPS_DIR RAND_0_10_RLIB OUTPUT_DIR' >&2; exit 2; }
deps=$1
rand=$2
out=$3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$out"
set --
for crate in zebra_chain sapling_crypto orchard incrementalmerkletree zcash_note_encryption serde_json hex zcash_proofs; do
    match=''
    for candidate in "$deps"/lib"$crate"-*.rlib; do
        [ -f "$candidate" ] || continue
        [ -z "$match" ] || { echo "ambiguous $crate rlib in $deps" >&2; exit 1; }
        match=$candidate
    done
    [ -n "$match" ] || { echo "missing $crate rlib in $deps" >&2; exit 1; }
    set -- "$@" --extern "$crate=$match"
done
rustc +1.91.0 --edition=2021 -O -L "dependency=$deps" "$@" \
    "$here/nu8_suffix_spends_scan.rs" -o "$out/nu8-suffix-spends-scan"
rustc +1.91.0 --edition=2021 -O -L "dependency=$deps" "$@" --extern "rand=$rand" \
    "$here/nu8_suffix_spends_factory.rs" -o "$out/nu8-suffix-spends-factory"
