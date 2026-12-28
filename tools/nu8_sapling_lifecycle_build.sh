#!/bin/sh
# Build the isolated qualification factory against a matching pinned 1.91.0
# offline-native dependency directory. No Cargo fetch, prover or build of a
# production actor is performed here.
# Usage: tool DEPS_DIR RAND_0_10_RLIB OUTPUT_BINARY
set -eu
[ "$#" -eq 3 ] || { echo 'expected deps, rand 0.10 rlib and output binary' >&2; exit 2; }
deps=$1
rand=$2
out=$3
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
set --
for crate in incrementalmerkletree sapling_crypto serde_json hex zcash_note_encryption zcash_proofs bls12_381 jubjub; do
    match=''
    for candidate in "$deps"/lib"$crate"-*.rlib; do
        [ -f "$candidate" ] || continue
        [ -z "$match" ] || { echo "ambiguous $crate rlib in $deps" >&2; exit 1; }
        match=$candidate
    done
    [ -n "$match" ] || { echo "missing $crate rlib in $deps" >&2; exit 1; }
    set -- "$@" --extern "$crate=$match"
done
rustc +1.91.0 --edition=2021 -O -L "dependency=$deps" --extern "rand=$rand" "$@" \
    "$here/nu8_sapling_lifecycle_factory.rs" -o "$out"
