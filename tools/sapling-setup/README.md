# Offline verification of the historical Sapling setup

This tool checks the original Sapling Spend and Output setup files against their selected keys and circuit matrices. It is an offline verification tool, not a transaction validator or an MPC participant. It never uses ceremony secrets or generates replacement parameters.

## Public inputs and provenance

Use the selected `output.r1cs`, `spend.r1cs`, `output.vk`, `spend.vk`, `sapling-output.params`, and `sapling-spend.params` from the existing setup packet. The verifier pins each original length and SHA-256, binds the key prefix by literal equality, and checks through the end of the original ceremony suffix. Do not concatenate, reserialize, truncate, or regenerate these files.

The bases come from the [official Powers of Tau download endpoint](https://download.z.cash/downloads/powersoftau/phase1radix2m0) identified by the [ceremony maintainer](https://forum.zcashcommunity.com/t/where-to-download-the-phase1radix2mxx-that-was-used-to-start-phase2-of-sapling/48918/4). Download the corresponding basename from that endpoint or use the retained identical files:

| Basename | Bytes | SHA-256 |
| --- | ---: | --- |
| `phase1radix2m1` | 1,440 | `0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0` |
| `phase1radix2m13` | 4,718,880 | `a20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387` |
| `phase1radix2m17` | 75,497,760 | `1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2` |

These match the [2019 transcript replay's published SHA-256 values](https://gist.github.com/ianamunoz/da3c0e205b3e21eb55625490d230be6d); the [original Zcash Foundation publication](https://zfnd.org/conclusion-of-the-powers-of-tau-ceremony/) also names the public torrent. Output uses `m13` and Spend uses `m17`. The `m1` representation supplies the common public `[τ]G2` by subtracting its two G2 Lagrange points. Both the radix-2 auxiliary basis and each role's full basis are checked; a digest alone does not establish basis consistency. This recipe does not replay the separate pre-phase-2 Powers of Tau contributor transcript.

The historical matrix recorder instantiates the public `Spend` and `Output` calls from [the exact archived Sapling verifier](https://github.com/zcash/sapling-mpc/blob/7934d34502745f3a8c03a7f98355a990d42930b7/src/bin/verify.rs). The synthesis code is pinned at [`eb409fa3cf8df215ae8d35f5e385751a0c5ffb85`](https://github.com/zcash-hackworks/sapling-crypto/tree/eb409fa3cf8df215ae8d35f5e385751a0c5ffb85), with the original lock, Bellman `0.1.0`, pairing `0.14.2`, and phase2 `0.2.2`. The recorder allocates constant one before synthesis and appends the original density rows; the compiler's ordinary zero padding comes only at evaluation. The selected SDK matrices and original-synthesis captures are **byte-identical for both roles**. The comparison tool can also distinguish equivalent encodings (only term order/duplicate terms at the same row, matrix slot and wire) from changed row/wire semantics. The delivery lane requires literal equality for these two observed captures.

## Offline runs

Set `P` to the immutable setup packet, `B` to the three pinned bases, and `OUT` to a new result directory. Use pinned Rust `1.91.0` plus a C compiler and a populated Cargo cache (or run `cargo +1.91.0 fetch --locked` before going offline). For the selected independent verifier, use `tools/sapling-setup` from main commit `c0239539fb260f5deee5d147ad318612da8930d9` or NU8 commit `9ff85820947b91aa224f756ac768c79a5f8c78e8` in a separate build tree. Both contain the exact `producer/tools/sapling-setup` sources retained in the ceremony packet. The integrated revision also includes an optional static library; it is not needed to run the independent verifier.

```sh
T=tools/sapling-setup
cargo +1.91.0 build --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 --bin sapling-setup
BIN="$T/target/release/sapling-setup"
RAYON_NUM_THREADS=2 cargo +1.91.0 test --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 --bin sapling-setup
for role in output spend; do
  RAYON_NUM_THREADS=4 "$BIN" verify "$role" "$P" "$B" > "$OUT/$role-native.json" || exit
done
```

The JSON is a deterministic native observation, not a proof or a receipt of another invocation. A successful full run reports the actual input identities, all checked populations and the reconstructed initial-core digest and exact ordered challenge records. `transcript <role> <packet>` is a faster standalone diagnostic for the historical contribution chain and final cross-group delta at the recorded initial digest; it deliberately does **not** check the basis, reconstruct the digest or admit the skipped query points. Exit status 1 reports an invalid supplied setup input, and exit status 2 reports CLI or I/O failure; external resource refusal is not an invalid-setup verdict.

To reproduce the archived synthesis, set `A` to the retained upstream source archives and registry crates, and set `H` to the comparison directory. Python 3.12+ is used for safe archive extraction. Give `prepare_historical_capture.py` a **fresh** output workspace. `--fetch` acquires missing public archives and validates every pinned digest; omit it for an offline reconstruction with `A` populated. No upstream circuit source, implementation or version is changed: the staged build only registers the extra binary and exposes its already-locked Bellman dependency.

```sh
mkdir -p "$H"
WORKSPACE=$(python3 "$T/prepare_historical_capture.py" "$A" "$OUT/archived-capture-build")
(cd "$WORKSPACE" && cargo +1.91.0 run --offline --locked --release --jobs 2 \
  --features verification --bin historical_capture -- "$H")
for role in output spend; do
  "$BIN" matrix "$role" "$P" "$H" > "$OUT/$role-matrix.json" || exit
done
```

Keep the original materials, captured matrices, retained native executable, source and binary identities, commands, Rust version, outcome, wall time and peak resident memory together. The role-04 reader (`tools/delivery_sapling_ceremony.py`) reads the retained native observations and executable dependencies without executing either actor. It binds the per-host results, compares their deterministic outputs, and directly compares the archived and selected matrix bytes. See its `check(root, packet, source)` interface for the bundle-relative paths.

## Checked meaning and boundary

* On selected original input, both cryptographic-group encodings are canonical, finite and checked for subgroup membership at every required point. Sparse A/B omission is applied only after evaluating each original wire; IC including constant wire zero and H/L are dense. A and each B group are compared in order, and all six fixed key fields are bound.
* The checker uses each original phase-1 basis coordinate. If `U_i=[L_i(τ)]G1`, `ω_i` is an ordered domain root and `H₀=[τⁿ−1]G1`, the per-index equation is `e(U_i,[τ]G2) = e([ω_i](U_i+H₀/n),G2)`. Summing the `U_i` to the generator fixes the normalization; nonzero `H₀` rules out domain roots. Independent equations check the other group, the two phase-one scalar shifts and each H power step. No scalar is recovered.
* The reconstructed initial Bellman serialization is hashed and checked against the exact original transcript root. Each contribution uses the archived BLAKE2b-512 prefix and pairing `0.14.2`/rand `0.4.2` challenge map. Both its response ratio and its cumulative delta transition are checked. Intermediate proving keys are not in the original suffix; final H/L are checked independently at **every** slot against the initial one and final delta, not the upstream random linear combination.
* Native execution relies on the selected compiler, SDK BLS12-381 implementation and portable `blst` pairing equality; old circuit capture relies on the archived compiler interface and recorder. The observations do not constitute a kernel-checked ground historical theorem, prove general recorder/compiler correctness, prove ceremony honesty/erasure, or discharge knowledge extraction.

### Optional compiled Lean pairing comparison

The integrated source includes `lean_pairing.c` and `libsapling_setup.a` for the **offline** Lean checker only. Build the archive and shim explicitly; the portable logical checker and kernel proof do not depend on these C symbols. The compiled caller substituting the extern trusts the numeric equality of the two pairing evaluations after canonical Jacobian conversion. The primitive consumes exactly 864 bytes of big-endian `G1, G2, G1, G2` coordinates in XYZ order, Fp2 c1 before c0, and recognizes zero Z as identity. The caller admits the subgroup points; the primitive is not a wire admission interface. The shim uses a borrowed byte array and ignores the borrowed logical fallback.

```sh
cargo +1.91.0 rustc --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 \
  --lib -- --print native-static-libs
cargo +1.91.0 test --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 --lib
LEAN_PREFIX=$(cd lean && lean --print-prefix)
cc -O2 -Wall -Wextra -Werror -I"$LEAN_PREFIX/include" -c "$T/lean_pairing.c" -o "$OUT/setup_pairing.o"
```

Link `setup_pairing.o` and then `target/release/libsapling_setup.a` with the host's ordered `native-static-libs` flags. On the pinned Darwin arm64 build these were `-liconv -lSystem -lc -lm`; obtain the Linux flags from the on-host command rather than using Darwin's flags. The focused ABI control compares independently evaluated pairings on nonunit Jacobian G1/G2 coordinates, one changed equation and the two different identity sides. Do not add these objects to any consensus acceptance worker.
