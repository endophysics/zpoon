# Offline verification of the historical Groth16 setup

This tool checks the original Sapling Spend, Sapling Output and Sprout JoinSplit Groth16 setup files against their selected keys and circuit matrices. It is an offline verification tool, not a transaction validator or an MPC participant. It never uses ceremony secrets or generates replacement parameters.

## Sapling public inputs and provenance

Use the selected `output.r1cs`, `spend.r1cs`, `output.vk`, `spend.vk`, `sapling-output.params`, and `sapling-spend.params` from the existing setup packet. The verifier pins each original length and SHA-256, binds the key prefix by literal equality, and checks through the end of the original ceremony suffix. Do not concatenate, reserialize, truncate, or regenerate these files.

The bases come from the [official Powers of Tau download endpoint](https://download.z.cash/downloads/powersoftau/phase1radix2m0) identified by the [ceremony maintainer](https://forum.zcashcommunity.com/t/where-to-download-the-phase1radix2mxx-that-was-used-to-start-phase2-of-sapling/48918/4). Download the corresponding basename from that endpoint or use the retained identical files:

| Basename | Bytes | SHA-256 |
| --- | ---: | --- |
| `phase1radix2m1` | 1,440 | `0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0` |
| `phase1radix2m13` | 4,718,880 | `a20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387` |
| `phase1radix2m17` | 75,497,760 | `1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2` |

These match the [2019 transcript replay's published SHA-256 values](https://gist.github.com/ianamunoz/da3c0e205b3e21eb55625490d230be6d); the [original Zcash Foundation publication](https://zfnd.org/conclusion-of-the-powers-of-tau-ceremony/) also names the public torrent. Output uses `m13` and Spend uses `m17`. The `m1` representation supplies the common public `[τ]G2` by subtracting its two G2 Lagrange points. Both the radix-2 auxiliary basis and each role's full basis are checked; a digest alone does not establish basis consistency. This recipe does not replay the separate pre-phase-2 Powers of Tau contributor transcript.

The historical matrix recorder instantiates the public `Spend` and `Output` calls from [the exact archived Sapling verifier](https://github.com/zcash/sapling-mpc/blob/7934d34502745f3a8c03a7f98355a990d42930b7/src/bin/verify.rs). The synthesis code is pinned at [`eb409fa3cf8df215ae8d35f5e385751a0c5ffb85`](https://github.com/zcash-hackworks/sapling-crypto/tree/eb409fa3cf8df215ae8d35f5e385751a0c5ffb85), with the original lock, Bellman `0.1.0`, pairing `0.14.2`, and phase2 `0.2.2`. The recorder allocates constant one before synthesis and appends the original density rows; the compiler's ordinary zero padding comes only at evaluation. The selected SDK matrices and original-synthesis captures are **byte-identical for both roles**. The comparison tool can also distinguish equivalent encodings (only term order/duplicate terms at the same row, matrix slot and wire) from changed row/wire semantics. The delivery lane requires literal equality for these two observed captures.

## Sapling offline runs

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

## Sprout JoinSplit

These are the Groth16 parameters introduced for Sprout JoinSplit at Sapling activation, **not** the original PHGR Sprout ceremony files. Use the complete official [`sprout-groth16.params`](https://download.z.cash/downloads/sprout-groth16.params), the literal `sprout-groth16.vk` bundled by [pinned Zebra](https://github.com/ZcashFoundation/zebra/blob/534549fe6b4c851b4785515fd03380cbea9e1a23/zebra-consensus/src/primitives/groth16/sprout-groth16.vk), the archived circuit matrix, and the original [`phase1radix2m1`](https://download.z.cash/downloads/powersoftau/phase1radix2m1) and [`phase1radix2m21`](https://download.z.cash/downloads/powersoftau/phase1radix2m21) files. The parameter SHA-256 also appears in the repository's [historical profile](../../profiles/configured-regtest-nu5-sprout.json); the [pinned protocol § Groth16 zk-SNARK Parameters](../../atlas/source/zcash-zips-source/protocol/protocol.tex#L13585-L13603) publishes a distinct BLAKE2b-512 digest of the complete file. The basis SHA-256 values are from the same public Powers of Tau replay listed above.

| Filename used by the checker | Bytes | SHA-256 |
| --- | ---: | --- |
| `sprout-groth16.params` | 725,523,612 | `b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50` |
| `sprout.vk` | 1,828 | `4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc` |
| `sprout.r1cs` | 491,661,641 | `0471baa2cd78a4fbc7c8b135f779e1b2e310b9a12d168ad693b38552b3154bd1` |
| `phase1radix2m1` | 1,440 | `0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0` |
| `phase1radix2m21` | 1,207,959,840 | `90bf83253252120d8162c3c68687ef4c7da94127e2d67683c94a61ac4b471182` |

The literal key is the first 1,828 parameter bytes. The core ends at byte offset 725,470,776 (exclusive); the original suffix is a 64-byte initial-core hash, a big-endian `u32` count, and 97 ordered 544-byte contribution records through EOF. The initial-core hash is `239ca50e59d973a997d6350cb0199803a845fd12587aaeb4cf29249f9d3bcbdd220f90b66a700e277cc752e689b24742dd64dbb8756345ead4cd373c68d10543`. The 97 records reuse the same phase2 `0.2.2` challenge and update format as Sapling; these are not the separate pre-phase-2 Powers of Tau contributor records.

The [archived verifier](https://github.com/zcash/sapling-mpc/blob/7934d34502745f3a8c03a7f98355a990d42930b7/src/bin/verify.rs) instantiates the 29-level, two-input/two-output JoinSplit from the same pinned `sapling-crypto` source. The selected `ZPR1CS01` tag-2 capture preserves ordered rows and wire namespaces. Its ten primary wires are constant one followed by the nine explicit scalars in verifier order. Its 1,989,085 synthesis rows are followed by ten `Input(i) * 0 = 0` density rows, in primary order. The coefficient evaluation domain is `2^21`, with 108,057 trailing zero rows which are **not** serialized. There are 1,956,940 auxiliary wires. The selected population is six fixed key fields, ten IC, 2,097,151 H, 1,956,940 L, 1,956,950 A, and 515,309 in each B group. The compiler omits identity A and B evaluations only; H, L and IC are dense. The original constructor fixes gamma to the G2 generator and initializes both deltas to their generators. The offline checker admits only canonical finite subgroup points in this selected setup; this is not a change to the deployed verifier's key codec.

Set `P`, `F` and `OUT` to absolute paths for the packet, witness fixture staging, and a fresh result directory. `B` is the basis directory (it may be `P`) and `A` holds the pinned source archives described above. Copy the pinned key to `P/sprout.vk`, and place the downloaded or retained original files under their listed basenames. To reproduce the pinned matrix when not retained, use Python 3.12+, [`capture_sprout.py`](capture_sprout.py), and the `--sprout` entry point of the staged [`historical_capture.rs`](historical_capture.rs):

```sh
T=tools/sapling-setup
mkdir -p "$P" "$OUT"
cp vendor/zebra/zebra-consensus/src/primitives/groth16/sprout-groth16.vk "$P/sprout.vk"
WORKSPACE=$(python3 -B "$T/prepare_historical_capture.py" "$A" "$OUT/archived-capture-build")
python3 -B "$T/capture_sprout.py" prepare "$F"
(cd "$WORKSPACE" && cargo +1.91.0 run --offline --locked --release --jobs 2 \
  --features verification --bin historical_capture -- --sprout "$P" "$F")
python3 -B "$T/capture_sprout.py" check "$P" > "$OUT/sprout-capture.json"
```

The recorded archived capture used `rustc` and Cargo 1.100.1 on Darwin (`cargo +1.100.1` in the capture command), with the locked archive dependencies. The release setup verification used the project toolchain 1.91.0 on Linux.

The example assignments and their all-row validation are circuit evidence, not inputs to setup verification. To compare a separately archived capture, use `"$BIN" matrix sprout "$P" "$H"` with the new `sprout.r1cs` in `H`; this mode requires literal equality and does not check the setup. The optional SDK comparison instead checks every ordered matrix occurrence against the unmodified Sprout circuit of the pinned SDK, with the historical density suffix. Set `SDK_ARCHIVE` to the [published `zcash_proofs-0.31.0.crate`](https://static.crates.io/crates/zcash_proofs/zcash_proofs-0.31.0.crate), and populate the locked SDK crate cache before going offline:

```sh
python3 -B "$T/capture_sprout.py" compare-sdk "$P" \
  --sdk-archive "$SDK_ARCHIVE" --sdk-build "$OUT/sdk-sprout-compare" --sdk-rust 1.100.1
```

Build on a 64-bit host with pinned Rust `1.91.0`, a C toolchain and the locked crate cache populated (use `cargo +1.91.0 fetch --manifest-path "$T/Cargo.toml" --locked` before going offline if necessary). No Lean evaluator or optional C shim is needed. The standalone verifier needs several GiB of RAM in addition to the approximately 2.43 GB of retained inputs; use a host with at least 8 GiB available to the process and keep the output directory outside the packet. Choose a Rayon thread count appropriate to the host. The full check performs over 14 million individual pairing equalities; do not put it on a transaction or consensus path.

```sh
T=tools/sapling-setup
cargo +1.91.0 build --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 --bin sapling-setup
BIN="$T/target/release/sapling-setup"
RAYON_NUM_THREADS=16 "$BIN" verify sprout "$P" "$B" > "$OUT/sprout-native.json"
```

The successful observation has `format: zpoon-sprout-setup-origin-v1` and `check: full-native-association`. Keep it with the original inputs, source and binary identities, toolchain, command, status and measured resource usage. `"$BIN" transcript sprout "$P"` yields `phase2-transcript-only`: it checks the exact suffix, every response and cumulative delta transition and the cross-group final delta, but neither proves the initial hash matches the matrix/basis nor checks the skipped queries. It is not a partial run of the full certificate.

## Checked meaning and boundary

* On selected original input, both cryptographic-group encodings are canonical, finite and checked for subgroup membership at every required point. Sparse A/B omission is applied only after evaluating each original wire; IC including constant wire zero and H/L are dense. A and each B group are compared in order, and all six fixed key fields are bound.
* The checker uses each original phase-1 basis coordinate. If `U_i=[L_i(τ)]G1`, `ω_i` is an ordered domain root and `H₀=[τⁿ−1]G1`, the per-index equation is `e(U_i,[τ]G2) = e([ω_i](U_i+H₀/n),G2)`. Summing the `U_i` to the generator fixes the normalization; nonzero `H₀` rules out domain roots. Independent equations check the other group, the two phase-one scalar shifts and each H power step. No scalar is recovered.
* The reconstructed initial Bellman serialization is hashed and checked against the exact original transcript root. Each contribution uses the archived BLAKE2b-512 prefix and pairing `0.14.2`/rand `0.4.2` challenge map. Both its response ratio and its cumulative delta transition are checked. Intermediate proving keys are not in the original suffix; final H/L are checked independently at **every** slot against the initial one and final delta, not the upstream random linear combination.
* Standalone Rust execution relies on the selected compiler, SDK BLS12-381 implementation and portable `blst` pairing equality; historical circuit capture relies on the archived compiler interface and recorder. The native JSON is an observation about the chosen bytes, not a Lean proof term, not execution of the logical Lean checker, and not a kernel-checked ground historical certificate. Neither execution establishes general recorder/compiler correctness, ceremony honesty/erasure, or knowledge extraction.

### Offline Sprout Groth16 setup checker

From the repository root, build `sprout_setup_reference` normally with
Lean. Build `sprout_setup_certificate` separately, on Linux with the
pinned Lean and Cargo caches:

```sh
python3 -B tools/sapling-setup/build-sprout-certificate --mode lean-reference "$OUT/lean-sprout"
python3 -B tools/sapling-setup/build-sprout-certificate --mode ffi-accelerated "$OUT/lean-sprout"
"$OUT/lean-sprout/sprout_setup_reference" --controls
"$OUT/lean-sprout/sprout_setup_certificate" --controls
```

For the expensive selected setup check, either executable takes a directory
containing `sprout.r1cs`, `sprout-groth16.params`, `phase1radix2m21` and
`phase1radix2m1`, or those four original paths in that order. Both check
the setup association and recognize the same ordered JoinSplit artifact.
Use `CertifiedCircuit.loadReference` with `SetupInputFiles` to consume the
dependent result in Lean, not the command's stdout.

The reference executable uses Lean pairing and does not link the Sprout
wrappers. The accelerated executable additionally assumes that the C/Rust
projective pairing, field arithmetic, subgroup tests, point encoding,
SHA-256 and BLAKE2b-512 implement the corresponding Lean operations,
including the Lean ABI. The linker wrappers act throughout that executable;
there is no reference switch inside it. The printed JSON identifies the
mode, foreign contracts, role and original input identities. It is a
compiled observation, not a kernel-checked certificate, a claim of
ceremony honesty or knowledge, or execution of the separate Rust scanner.

The bounded controls require genuine finite/infinity pairing positives and
negatives and check a synthetic two-slot basis before and after a finite
point substitution. Accelerated mode also runs the linked ABI controls.
These observations do not establish universal agreement with Lean.

### Offline Sapling setup checkers

The integrated source includes `lean_pairing.c` and `libsapling_setup.a` for the **offline** Lean checker only. Build the archive and shim explicitly; the portable logical checker and kernel proof do not depend on these C symbols. The compiled caller substituting the extern trusts the numeric equality of the two pairing evaluations after canonical Jacobian conversion. The primitive consumes exactly 864 bytes of big-endian `G1, G2, G1, G2` coordinates in XYZ order, Fp2 c1 before c0, and recognizes zero Z as identity. The caller admits the subgroup points; the primitive is not a wire admission interface. The shim uses a borrowed byte array and ignores the borrowed logical fallback.
```sh
cargo +1.91.0 rustc --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 \
  --lib -- --print native-static-libs
cargo +1.91.0 test --manifest-path "$T/Cargo.toml" --offline --locked --release --jobs 2 --lib
LEAN_PREFIX=$(cd lean && lean --print-prefix)
cc -O2 -Wall -Wextra -Werror -I"$LEAN_PREFIX/include" -c "$T/lean_pairing.c" -o "$OUT/setup_pairing.o"
```

Link `setup_pairing.o` and then `target/release/libsapling_setup.a` into
`sapling_setup_certificate_accelerated`, with the host's ordered
`native-static-libs` flags. On the pinned Darwin arm64 build these were
`-liconv -lSystem -lc -lm`; obtain the Linux flags from the on-host command.
Use the normal `sapling_setup_certificate_client` target for Lean reference
execution. Both accept `--controls` or `spend|output MATRIX PARAMS
PHASE1_RADIX PHASE1_M1`. The selected radix is m17 for Spend and m13 for
Output; m1 is a distinct common input. Both print mode-tagged observations.
Only accelerated mode assumes that the packed pairing primitive agrees
with Lean. The common bounded pairing and radix controls exercise both
verdicts; the accelerated control also distinguishes the linked packed
primitive from its logical fallback. Do not link these objects into any
consensus acceptance worker.
