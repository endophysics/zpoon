# Concrete SHA-256 and SHA256d

`Zcash.Primitives.Sha256.Exec` exports `hash` and `double` on `ByteArray`;
`Digest` contains exactly 32 raw bytes. Import `Zcash.Primitives.Sha256.Proofs`
for the refinement. [External example](../examples/public/Sha256Client.lean).
No native library, corpus, new Lake package or change of toolchain is required.

## Reuse decision

[Immutable revisions, file and dependency digests](../requirements/sha256-upstream.json).
The other candidates were source inspections, not builds or axiom audits of those projects.

| Candidate | Inspected result and domain | Decision |
|---|---|---|
| [lean4-hash](https://github.com/pure-algebra/lean4-hash/tree/ab7eda433f0390fde7aa240189761540c9744c79/Hash/Sha256), MIT, Lean 4.33.1 | `Api.lean`'s `sha256_spec`: `(sha256 msg).toList = Spec.sha256_bytes msg.data.toList` for every `ByteArray`, via `Fast.sha256_eq_impl` and `Bridge.sha256_bridge`. Independent bit model, whole message, no foreign call. | Selected. Six modules, 1,361 lines, only Lean core outside this closure. Preserve the underlying proofs, use our own typed public wrapper. |
| [EthLib](https://github.com/ethereum/EthLib/blob/9568f48aa6427bc663c34932432c82edc9c3206d/EthLib/Cryptography/Proofs/Hash/Sha256.lean), CC0, Lean 4.36.0 | `hash_eq_spec (message : ByteArray) (admitted : message.size < 2 ^ 61) : hash message = Spec.hash message`; includes padding, input words and prime-root work. | Credible bounded alternative, nine local imports including the root, shared bytes and padding infrastructure; would need a separate extension argument for the total interpretation. |
| [HACL*](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/code/hash/Hacl.Hash.SHA2.fsti), Apache-2.0 | F* SHA2_256 initialization, update, final block and finish contracts against the hash definitions under their buffer and length preconditions; inspected corresponding generated C. | Not a Lean refinement of a `ByteArray` call. No FFI axiom or second implementation. |

`Fips/{Vec,Spec,Impl,Lengths,Bridge,Fast}` is an extraction, not a rewrite.
Change the namespace and import paths and omit the 19-line unrelated SHA-224
negative at the end of `Bridge`. Keep the [upstream notice](../lean/Zcash/Primitives/Sha256/Fips/LICENSE-MIT).
`Vec` is the upstream helper, not a new vector library. `Bridge` privately
imports all of `Init.Data.Vector.Basic`, `Init.Data.Array.DecidableEq` and
`Init.Data.Array.Basic`. No upstream gates, generated tables, scripts or
manifest run in the package. Local glue transports list equality into the
width-indexed digest, proves the length-domain and double-hash facts and
instantiates the existing exchange and original-byte relations. The Lean
4.37.1 ceiling is `propext`, `Quot.sound` and `Classical.choice`; the latter
is permitted here even where upstream used a stricter ceiling.

## Authority and boundary

[FIPS 180-4, August 2015](https://csrc.nist.gov/pubs/fips/180-4/upd1/final),
PDF SHA-256 `0455b406d89648d20cbde375561e19c245b9815e894164c2670772e3d54deb82`.
The review boundary is the transcription, not a theorem about the PDF.
In `Fips.Spec` check the 32-bit modular word operations and big-endian
conventions (§§3–4), Ch/Maj, large rotations 2/13/22 and 6/11/25,
small rotations and shifts 7/18/3 and 17/19/10 (§4.1.2), the 64 K words
(§4.2.2), the eight-word SHA-256 IV (§5.3.3), the one bit and least zero
fill to 448 mod 512, then 64 length bits (§5.1.1), parsing (§5.2.1),
schedule offsets 2/7/15/16, 64 rounds, feed-forward, ordered chaining and
H0 through H7 serialization (§6.2). `Fips.Fast` refines through `Fips.Impl`;
`hash_eq_model` ends at the bit model, not an observed table.

`Standard bytes` means `bytes.size < 2^61`, exactly `8 * bytes.size < 2^64`.
`lengthBytes_no_wrap` proves the big-endian field within this domain;
`lengthBytes_modular` describes the total extension, **not** FIPS conformance
outside it. `bytes_bits_roundtrip` preserves all bytes. `Batch.standard_input`,
`Batch.standard_second` and `ConcreteSha.standard_inputs` cover the guarded
message intervals and raw 32-byte intermediate. A Merkle pair is 64 bytes.
The batch input cap and 64 MiB request envelope are operational, not new
consensus rules. `double_eq_model` feeds the first raw output, never its
wire-number rendering or display hex, to the second call.

Historical source binding remains with the selected protocol/ZIP snapshot
`fe4349d6a619e05226c261a9b2517c86a5fe18bf` and the existing projection,
identity, transaction-tree and Script rules. `PreV5.decodeLocal_iff` retains
the exact decoder and `IdentityDomain` (including historical unflagged
aliases, excluding flagged V5/V6); `original_batch` keeps the source ordinal.

## Opt-in backend

Use `mixed_block_commitments_probe SHA_BATCH BLAKE_BATCH --concrete-sha-history INITIALIZE --note-tree NATIVE`
with optional `--blake-audit HEIGHTS` (comma-separated state observations).
The positional hash executables are for interface compatibility, not fallbacks.
`shaMode: local` and `blakeMode: local` identify this selection. For comparison
`--script-history` retains both external workers, and `--concrete-blake-history`
retains external block SHA. `script_vm_probe NATIVE --concrete-sha` selects
local SHA for individual Script cases. Changing a local hash is an association
failure, not proof of consensus invalidity. Publication is still the existing
checked history actor's responsibility.

| Reached family | Local selection and consumer | Remaining premises |
|---|---|---|
| Block fingerprint | Single SHA, `Batch.local_fingerprint` | Exact framing and transport budget |
| Header, eligible original transactions, transaction Merkle pairs | Raw double SHA, `Batch.local_indexed`, `PreV5.original_batch`, `ConcreteSha.Installed.source` | Existing wire, planning, count and resource conditions; state and reception time |
| Checked mixed validation | `ConcreteSha.validateExactM_installed`, `validateExact_installed`: local SHA and BLAKE, concrete recovery guard, same checked completion and installed state | Sinsemilla and Pedersen replies in the staged correspondence, associated receipt results, contextual parent |
| Script SHA256, HASH256, legacy signing | `ScriptSha.local_sha256`, `local_hash256`, `signing_dispatch`, `ConcreteSha.Installed.input_source` | Source input selection and residual primitive truth, not a whole Script or SHA oracle |
| HASH160 | `ScriptSha.hash160_dispatch`, `hash160_binding`: local SHA then provider RIPEMD160 on the 32 raw bytes | RIPEMD160 on that exact input |
| SHA-1, plain RIPEMD160, ECDSA | Provider, `ScriptSha.Truthful` | Their own correctness, including the actual verification result |

The runtime replays retained local results, not a hash substituted after
verification. The broader validator still depends on receipt providers;
internal hashing in those providers, cryptographic security, correctness of
the compiler and equivalence of the native backend are not established here.

## Qualification

`python3 -B tools/zpoon.py check --sha-output /fresh/fast` runs the mandatory
`concrete-sha-fast` gate and reconsumes its receipt. Omit `--sha-output` to
discard the evidence after checking. The gate builds and elaborates
`Tests.ConcreteShaDependencies`, checks complete Lake artifact groups, runs
`sha256_vectors` against pinned NIST/OpenSSL answers, and runs `script_vm_probe`
with a failing provider trap. The reader tests are also registered in
`catalog-integrity`. No native worker, Zebra checkout or original history
is needed for these local SHA witnesses.

Set `ZPOON_LAKE` to select Lake (an absolute path works without a global
`lean`). The build, private audit and `lake env lean --version` query use
that selection. The gate checks the observed release and source commit in
`vectors/producer.json` against `toolchains.lock.toml`, including on detached
review. This checks consistency, not compiler correctness or binary provenance.

`hash-a8` and `hash-aa` are empty-message controls. For each of `sha256` and
`hash256`, `direct-<algorithm>-{55,56,63,64,65,55-alt}` pushes binary bytes
(including zero and high-bit bytes), hashes them, and uses `OP_EQUAL` against
the independent digest. The two 55-byte inputs differ at one byte. Check
the exact input, site, opcode, ordinal, digest and terminal stack verdict in
`direct/local.stdout.jsonl`; a provider invocation is a failure even if its
output is correct.

The **separate native lane** requires the complete pinned Zebra checkout
(`requirements/vendor-zebra.json`), issued Script VM capsule, built Rust
providers, `file`, and a Lean toolchain with a writable build directory:

```sh
python3 -B tools/qualification.py --root . --output /fresh/native concrete-sha-native \
  --expected-contract-digest "$CONTRACT" --script-capsule "$ISSUED" \
  --sha-backend "$SHA_BATCH" --blake-backend "$BLAKE_BATCH" \
  --note-tree-backend "$HISTORICAL_CANOPY_REFERENCE"
```

The native receipt covers paired Script requests and wire, three compiled
dispatch controls, and paired genesis-initialized mixed history. `faults/`
retains the patches, actual commands, results and provider traffic. Compilation
failure, timeouts and missing prerequisites do not count as behavioral kills.
`history/manifest.json` separates observed families from promised ones.
Its counts are semantic requests per ordinary/fork lane, not physical hash
evaluations inside pure replay, rechecking or opaque workers. In particular,
the original history reaches HASH160 and ECDSA but no direct SHA256/HASH256
or legacy signing. Standalone V1, V2 and unflagged aliases 5 and 2147483647
are original-format transactions with supplied previous outputs, not installed
blocks. The selected profile activates Overwinter at height 2, before a
coinbase matures; the checked actor accepts no externally supplied UTXO state.

### Timing scope

`stepNanos` remains the staged interval in paired diagnostics. Local SHA
also reports `totalValidationNanos`, from the same start through mandatory
pure replay, comparison and the publication decision. The start follows
outer JSON/request and receipt decoding; parsing the original block inside
validation, worker waits and internal trace collection are included.
`accepted-replayed-published` includes `shaExact`; `staged-refused-retained`
has no successful replay and includes retaining the parent. Final state
snapshots, response diagnostics, serialization and writing are outside
both intervals. These elapsed times are neither consensus limits nor a
resource-sufficiency claim. Older staged-only records supply no total.

### Detached review

Use `tools/sha_review.py` from a separately trusted **complete checkout**
at the issued revision with the pinned Zebra sources. Supply the expected
index SHA-256 from the independent handoff, never from the distribution.
The directory must include `delivery-index.json`, `sha_review.py` and the
three `.tar.xz` archives. Preflight authenticates all members; it does not
replace any of the semantic checks. Destinations must be fresh.

```sh
python3 -B "$TRUSTED/tools/sha_review.py" preflight "$TRUSTED" "$DELIVERY" "$INDEX_SHA256"
for scope in source realization history; do
  python3 -B "$TRUSTED/tools/sha_review.py" verify "$TRUSTED" "$DELIVERY" \
    "$INDEX_SHA256" "$scope" "$NEW/$scope"
done
```

The reader reconsumes observations and identities, not archived executables.
Rebuild and run the actual gates to make a fresh execution claim.
