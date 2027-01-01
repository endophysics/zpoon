# Network upgrade qualification

Use this workflow for any network upgrade. The
[requirements catalog](../requirements/model.json) owns the rules, proof
claims, and required scenarios. The [coverage view](consensus-coverage.md)
is generated from it; neither this guide nor a passing receipt changes what
the catalog requires.

For a **scoped affected checkpoint** instead, include the role capsule's
`capsule.py`, `index.json` and every listed `.tar.xz` sibling required by role
`04`. Use the separately communicated index digest from a clean extraction:

```sh
python3 -I -S -B capsule.py read index.json "$INDEX_SHA256" 04
```

The checkpoint handoff lists its selected routes, original source and build
identities, and any dependencies for re-execution separately. The role reader
checks the included observations and helper closure; it does not run the native
actors or certify either whole branch. There is no evidence-size cap: include
causal inputs rather than trimming or splitting to meet an upload threshold.
Keep arm64/aarch64 executable binaries out of the bundle, with their original
build, architecture and observation identities retained. Selected x86_64 Linux
actor bytes may be included as evidence and are not executed by the reader.

For the optional [Ironwood formal route](ironwood.md), qualify the single
library's public and linked roots before interpreting any comparison. The
bounded comparison and its input lineage do not qualify a network upgrade.

## 1. Define the boundary

Set `UPGRADE` to the catalog label being qualified, for example `NU7`.

```sh
python3 -B tools/zpoon.py query --upgrade "$UPGRADE"
python3 -B tools/zpoon.py query --upgrade "$UPGRADE" --missing
python3 -B tools/zpoon.py query --upgrade "$UPGRADE" --semantics --missing
```

Record the pinned authority, every affected provision, and any deliberate
disagreement with the native reference. Identify the selected branch,
activation parameters, applicable predecessor, and first unsupported
successor. Keep three claims separate:

- **Source and refinement:** Read the registered declarations and their
  definitions. State what is derived by Lean and what requires faithful native
  parsing, cryptography, commitments, and tree or history operations.
- **Configured history:** Replay the indexed original prefix and compare
  complete state across activation. Verify ordered native receipts and
  rejection without committed state change, followed by successful repair.
  Cover additional activation, payout, rotation, or expiry boundaries when
  the selected rules require them.
- **Supplied-context probes:** Compare independent expectations, Lean and the
  pinned reference before, at, and after each relevant boundary. Use inputs
  that change the expected result under a plausible wrong rule. Public
  parameter agreement and supplied-parent tests do not establish public
  ancestry or the reachability of the supplied state.

For difficulty, `Zcash.Spec` exposes the chronological `DifficultyContext`
and relational `SourceDifficulty`; `Zcash.Exec` supplies
`DifficultyInput.calculate` on the retained array; `Zcash.Proofs` supplies
soundness, completeness, uniqueness, and the full-history bridge. See the
pure [downstream examples](../examples/downstream). Height selects the
profile's spacing and averaging window. `WellSized` describes cache shape;
`DerivedFrom` binds that cache to a supplied complete chronology. Retaining
the last 113 headers preserves the exact target window and both medians
whenever the chosen window plus the eleven-record median window fits. This
works in height order regardless of timestamp order, including absence
outcomes. Neither cache provenance nor the pure theorems establish accepted
ancestry, original-byte fidelity, or deployment admission.

Use the exact difficulty vectors to compare the published source rule with
pinned Zebra on supplied histories. They retain the configured Testnet H102
disagreement (source `0x03040000`, Zebra `0x0303e946`) and H103 agreement
(`0x0303ebaa`). The required H480 histories and public activation heights
are outside that discrepancy. The component proves no native implementation
or proof-of-work result.
The sealed fixture inventory checks that each designated wrong computation
changes the final compact bits, not just an intermediate. Compiled
source witnesses construct the chronological retarget directly. The
mandatory adversarial gate checks their used declarations transitively:
compiled controls route through `median_source` and `expectedBitsAt_sound`
and must fail the dependency audit, not theorem elaboration. Unused imports
are not dependencies. Countermodels complement the paired Lean/Zebra
observations; neither establishes native implementation correctness.


For legacy V1, give the caller's original byte array and a half-open
transaction extent to `Zcash.Transaction.V1.decodeExact`. The representation
includes signed i64 output values even when a monetary validator would
reject them. An exact parse reconstructs the original bytes, including the
opaque scripts; `decodePrefix` instead returns the endpoint before any suffix.
The `V1Projection` bridge derives the historical record and uses a supplied
legacy digest on the original slice. The caller still supplies which slice
is transaction `i` in the block and the meaning of that digest. Subsection
“Mixed legacy blocks” below removes the supplied-slice premise for V1 and
effective V2. Native cryptography is outside both proofs.

`Zcash.Transaction.V1.LocalityProofs` separates transaction bytes from
their enclosing view. `ViewWireSpec.replace_source` transports the
independent grammar to any valid replacement cursor at the same start
whose limit reaches the endpoint and whose backing array agrees on the
half-open consumed interval. `decodePrefix_locality` then preserves all
materialized fields (including script bytes), script and transaction
coordinates, and the consumed endpoint, but returns the replacement
buffer and limit. The default budgets follow from the 41-byte input and
9-byte output minima; arbitrary smaller explicit budgets are not covered.
`decodeExact_restrict_to_prefix` succeeds at that endpoint and
`decodePrefix_locality_with_trailing` rejects a proper suffix only in exact
mode. The [downstream example](../examples/downstream/LegacyV1.lean) uses the
restriction theorem; `Tests.WireV1` independently fixes the values and spans
of a nonzero-offset transaction across two surrounding buffers.
The same-start corollaries also cover replacing bytes before the start and
replacing or appending a suffix. They do not relocate a transaction or
preserve an enclosing block's hash, ancestry, or framing witness.

The locality gate is the pure build (including the ordinary and downstream
examples), config and coverage checks, and the fast adversarial tier.
The bounded/native observations in `byte-semantics.tar.gz` are retained
baseline evidence, not a rerun of this proof follow-up. They bind source
`df8a728a29aaf86a883d1924c109a1b1bc9b42357b6d6fbd383137612a2e5d7d`
and contract `3fe430bbeb573ba8cafecb355adb264e1a5afd0ddcbe9575d1dab69a29e68d18`.

The mandatory `legacy-v1-byte-component` lane binds `inputs/corpora/mainnet`
height zero and its first transaction at `[1488,1692)`. It compares every
projected field and full script contents against independently fixed values
and the pinned PHGR zcashd adapter's `project` response. A separate two-input,
two-output fixture checks ordering, asymmetric words and opaque scripts. The
native `project` stage preserves a negative signed-i64 value; the separate
Lean monetary check refuses it. This does not exercise native admission.
Seven native field substitutions are refused after exact parsing. The
independent coupled proof controls catch a shared wrong byte order and shared
locktime normalization without counting either as a native rejection.

### Raw headers and all-V1 block payloads

Use `Zcash.Header.Wire` for the standalone header and `Zcash.Block.V1`
for a block payload whose transaction bodies all select the original,
unflagged version word `1`. The raw header keeps the version bits, signed
int32 interpretation, internal-order hashes and commitment bytes, raw
time and `nBits`, the nonce, and the canonical length-prefixed solution.
The signed version rule is at least four, not exactly four, and is not
a codec constraint. The commitment's era-specific meaning is separate.

| Equihash parameters | Solution bytes | CompactSize bytes | Header bytes | Selected source |
|---|---:|---:|---:|---|
| `(200, 9)` | 1,344 | 3 | 1,487 | Protocol Mainnet/Testnet; [Canopy PoW](../profiles/zcash-historical-canopy-pow-regtest-v4.json) and the configured NU5–NU7 profiles |
| `(48, 5)` | 36 | 1 | 177 | [Fixed Sprout](../profiles/zcash-historical-fixed-sprout-regtest-v1.json) and [historical eras](../profiles/zcash-historical-eras-regtest-v3.json) Regtest |

`ExpectedSolutionLength` is a structural predicate on those parameters,
not a test of Equihash or a rule selected by the word “Regtest.” The
Equihash input is the first 108 bytes; the 32-byte nonce is separate. The
header ID uses the *whole* header including the nonce, encoded solution
length and solution, and excludes the following transaction count.

The [protocol block-header section](../atlas/source/zcash-zips-source/protocol/protocol.tex#L14630-L14708)
gives the layout, signed version and contextual conditions; it classifies
transaction framing as P2P encoding. The
[Equihash section](../atlas/source/zcash-zips-source/protocol/protocol.tex#L14862-L14894)
and [difficulty filter](../atlas/source/zcash-zips-source/protocol/protocol.tex#L14988-L15001)
specify obligations distinct from the wire decoder.
The pinned zcashd [header serializer](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/block.h#L43-L51),
[block vector](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/block.h#L103-L105),
[Equihash input](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/block.h#L145-L164),
[header hash](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/block.cpp#L13-L16),
[CompactSize](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/serialize.h#L263-L317)
and [vector serialization](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/serialize.h#L699-L753)
anchor the counted payload. This is neither a disk or network wrapper
nor a `headers` (`CountedHeader`) message.

The [pinned Zebra parser](../vendor/zebra/zebra-chain/src/block/serialize.rs)
applies version and block-size checks in deserialization and its
[solution type](../vendor/zebra/zebra-chain/src/work/equihash.rs)
accepts particular lengths. The pinned zcashd raw parser uses vectors
and caps CompactSize at `MAX_SIZE`. These are native stage restrictions;
the Lean relations use canonical full-u64 lengths fitting the supplied
view, without silently inheriting either parser's rules. Zero transactions
and ten-byte V1 bodies are representable, not admitted. Default count
budgets follow from the positive V1 minimum; an explicit smaller budget
can refuse work. Non-V1 results retain the original word and its index.

The independent framing grammar covers the header, count, and ordered
transactions with adjacent non-overlapping spans. Prefix locality needs
agreement only on the consumed range at the same start and a valid
replacement limit reaching the endpoint. Exact framing succeeds at
that endpoint and rejects a proper suffix. The block projection checks
each transaction on its own grammar-derived restricted cursor; no host
offset or supplied `BlockFraming` predicate identifies the occurrence.
The component derives the whole historical record and compares it with
the supplied typed native record. The raw fingerprint takes the whole
consumed payload; the header and transaction IDs take their separately
proved original spans. None of these laws proves the digest callbacks.

`legacy-v1-block-framing-component` checks complete native-decoded header
fields (including nonce and solution), block and indexed V1 fields on
original Mainnet genesis and an independent asymmetric multi-V1 payload.
It binds the pre-Canopy `project` stage, not admission; known offsets
are expectations, never parser inputs. `FaithfulBlockProjection` retains
its native-return premise. PoW and Equihash validity,
Merkle authentication, accepted ancestry, and contextual admission
remain separate. See the [whole-block consumer](../examples/downstream/LegacyV1Block.lean).

### Mixed legacy blocks

`Zcash.Transaction.EffectiveV2` uses the effective version for framing, not
for era admission: unflagged raw words `2` through `0x7fffffff` use the same
body and retain their original bytes. A canonical JoinSplit count follows
`lockTime`. Each record has 1,802 bytes, including the 296-byte BCTV14 proof
and two 601-byte ciphertexts. A nonempty vector adds one 32-byte public key
and one 64-byte signature; a zero count adds neither. The complete span,
including any authorization, is the legacy transaction-ID preimage.

The [protocol field table](../atlas/source/zcash-zips-source/protocol/protocol.tex#L14362)
defines the public amounts as unsigned 64-bit words. The source projection
interprets them as unsigned integers; `nativeCAmount` interprets the same bits
as [zcashd's signed `CAmount`](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/amount.h#L14).
`nativeCAmount_in_range_iff` proves that the native nonnegative range selects
exactly the unsigned amount domain for any money limit below the sign bit.
`validJoinSplit_eq_nativeValidJoinSplit` extends that equality of verdicts to
both amounts and the at-least-one-zero condition. A high-bit word demonstrates
why the raw projected values need not agree. These monetary checks are not
part of decoding and do not establish equality of unguarded deltas.
BCTV14 prefix shape independently checks seven G1 lead bytes and the G2 lead
byte at their fixed offsets. It does not check coordinate ranges,
decompression, curve membership, subgroup order, or proof validity. The raw
decoder accepts broader representations than the native parser, including
counts permitted by canonical CompactSize but above native caps.

`Zcash.Block.Legacy` uses the same counted framing as the all-V1 decoder and
includes all its payloads with unchanged endpoints and bytes. The mixed
projection derives every typed historical field by restricting each original
indexed occurrence to its own endpoint. The caller supplies three separate
digest functions, not offsets. The native component checks both original
configured Sprout blocks, an original Mainnet mixed block, and fixed synthetic
controls. It compares complete historical records, complete native-decoded
Sprout fields, and exact digest preimages; synthetic version aliases are not
historical observations. See the
[mixed-block consumer](../examples/downstream/LegacySproutBlock.lean).

### Supported blocks through ZIP 229 V6

`Zcash.Transaction.Envelope` reads the four-byte version word and exactly
one four-byte group if the flag is set. A complete unrecognized envelope
keeps both original discriminators but gives no body endpoint. Unflagged
raw `3`, `4`, `5`, and `6` still select effective V2. The exact flagged pairs
`0x80000003` / `0x03c48270`, `0x80000004` / `0x892f2085`,
`0x80000005` / `0x26a7270a`, and `0x80000006` / `0xd884b698` select V3, V4,
V5, and V6, respectively. Unknown formats have no fabricated extent. The byte
lanes compare the literal envelope inventory and reject differing or missing
results.

`Zcash.Block.Supported` frames mixed V1, effective-V2, V3, V4, V5, and V6 payloads.
V3 keeps its BCTV14 JoinSplits; V4 adds signed i64 balance, complete Sapling
descriptions, Groth16 JoinSplits, and two independent conditional tails.
Raw expiry and balance are separate from contextual admission. The
[Overwinter](../examples/downstream/OverwinterBlock.lean) and
[Sapling](../examples/downstream/SaplingBlock.lean) consumers derive indexed
records, exact sizes, and transaction-ID preimages from whole-payload decoding.

`v3-overwinter-sprout-component` compares complete typed records, native
reserialization, exact extents and each digest input domain on two original
Overwinter Mainnet blocks and separately identified synthetic fixtures. A
named kernel-checked control rejects a coupled swap of lock time and expiry.
`v4-sapling-component` compares all retained records and raw Sapling fields on
the original Mainnet blocks at heights 419,200–419,202 and separately labeled
synthetic payloads. Two named kernel controls catch normalization of a nonzero
empty-Sapling balance and tying binding-signature presence to JoinSplit count.
These byte lanes do not qualify signature digests; see
[Overwinter V3 signature digests](#overwinter-v3-signature-digests).
Hash correctness, universal native fidelity, cryptographic verification,
Merkle authentication, admission, and ancestry remain separate.

### NU5 V5 original bytes

The ZIP 225 codec retains every physical field, including separate Sapling
effects and authorization arrays, one shared anchor, the entire Orchard flag
byte, and one length-prefixed aggregate Orchard proof. The raw grammar keeps
unknown embedded branch words and full signed balances. It consumes the actual
proof length; the NU6.2 length rule is a separate contextual check.

The [public block consumer](../examples/downstream/Nu5Block.lean) starts at
the original mixed block payload, obtains a V5 occurrence and an indexed
authorization slice, and derives its field data independently of identity.
Historical assembly takes two explicitly external digest roles on the exact
source occurrence. It requires a reserved-bit premise before converting the
raw Orchard flags to the historical boolean record. No ZIP 244 digest or
native projection fidelity is proved by that adapter.

From the project root with the pinned toolchains and vendored Zebra:

```sh
(cd lean && lake build historical_v5_probe historical_legacy_identity_probe)
cargo build --locked --offline --release -p zebra-oracle --bin v5-zebra-observe --bin sha256-batch
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/v5" v5-nu5-component \
  --zebra-v5 "${CARGO_TARGET_DIR:-target}/release/v5-zebra-observe" \
  --sha-backend "${CARGO_TARGET_DIR:-target}/release/sha256-batch"
```

The component compares Lean to an independent reference on bounded originals
and asymmetric literals, then compares pinned Zebra's typed reader and
reserialization on their shared domain. Refusals, resource bounds, and
observation-integrity controls are recorded separately from successful
comparisons and compiled semantic mutations. No proving parameters are needed.

The mixed-block lane requires V1, effective V2, V3, V4, and V5 coverage, including
multiple distinct V5 transactions in one block. It compares each V5 view with
an independent parse of that occurrence's original byte interval and rejects
cross-occurrence substitutions even with the coordinates corrected.

### NU6.3 V6 original bytes

The ZIP 229 codec uses the original flagged envelope, then reads the common
physical fields, Orchard, and a separately counted Ironwood component. Even
when both pools are absent, V6 needs the Ironwood zero count. The raw reader
retains full signed balances, original flags, actual proof lengths and all
opaque proof, signature and ciphertext bytes. It does not impose contextual
branch, flag, amount or proof-length policy.

The [V6 block example](../examples/downstream/V6OriginalBytes.lean) starts from
original block bytes and an index. It derives the exact V6 slice, reads
same-index authorization material from either pool, and reconstructs the
transaction. Historical record conversion checks narrowing guards, then
derives the represented fields from that occurrence and supplies its ordinal
and original slice to separate caller-supplied transaction-ID and
authorization-digest roles. An absent Sapling balance and a present zero
balance remain distinct in the raw view; the historical record holds only
the number. The Orchard contextual rejection for bit 2 is not an Ironwood
restriction.

The mixed V1–V6 executor derives both V6 digest roles; see
[mixed block commitments](#mixed-v1v6-block-commitments). Its complete
framing, DTO and resource checks run before either constructor hash provider.

The ordinary bounded suite requires `v6-original-byte-component`. To run
that component alone with the provisioned original NU6.3 corpus:

```sh
(cd lean && lake build historical_v6_probe)
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin v6-zebra-observe
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/v6" v6-original-byte-component \
  --v6-probe lean/.lake/build/bin/historical_v6_probe \
  --v6-native "${CARGO_TARGET_DIR:-crates/offline-native/target}/release/v6-zebra-observe" \
  --inputs "$INPUTS"
```

The gate compares complete Lean views, materialized values and actual
assembled records with a [separate bounded reader](../tools/v6_reference.py).
It compares refusal stages on competing failures and exercises the checked
writer on edited values, with independently constructed changed bytes and
adjacent in-domain controls. Fixed-size `Hash32` fields cannot have the wrong
width by construction; the writer's CompactSize bounds cover lengths too
large for a practical runtime fixture.

The mutation consumer checks the exact build plan, patch, source, selected
compiler and bound witness diagnostics. A successful direct Lean build may
emit warnings and informational messages in JSON; its stderr must be empty.
The baseline Lake build may emit plaintext warnings, but must end with a
success summary and cannot contain top-level failure markers. The consumer
imports every rebuilt module with the same compiler and only its mutation
overlay on the project search path. Empty or unreadable compiled outputs do
not count as builds. Coupled cases rebuild their selected correspondence
and projection proofs; other mutants target represented DTO fields, parser
boundaries and the pre-hash capability check. Importability is not evidence
of how an artifact was produced; the receipts still trust the local runner
to launch the recorded commands.

The gate calls pinned Zebra's transaction reader and writer on
the four retained originals: H420 (Ironwood-only), H424 (dual-pool), H425
(Sapling output-only), and H429 (Sapling spend). The production reader
checks canonical bounded CompactSize, branch, amount and cryptographic field
encodings, flags, proof lengths and coinbase structure. Native read failures
report no consumed endpoint. A successful read followed by a selected suffix
is a separate exact-wrapper refusal. These are codec observations, not proof
verification or transaction-admission results.

### V5 ZIP 244 transaction digests

`v5-zip244-digests` qualifies bounded V5 transaction-level constructions, not
block admission. Its independent semantic roles are the T.1--T.4 effect tree,
the transaction identity root, the separate A.1--A.3 authorizing-data
commitment, and the signature digest. The latter takes an explicit legal
hash-type, target or shielded use site, and a complete *ordered*
previous-output vector. NONE, SINGLE, and ANYONECANPAY do not weaken that
context relation; they only select the ZIP 244 component messages that are
committed.
The shielded use relation distinguishes Sapling spends and bindings (including
output-only bundles), and Orchard actions and bindings; those use-site indices
locate authorization data only and never become transparent-input commitments.

Historical signing uses the effective format and branch selected by actual
preparation, not the transaction's encoded branch alone. Before preparation,
the public endpoints check the selected V5 DTO and every earlier DTO against
its original block occurrence: SHA-256d for pre-V5 identities, ZIP 244 for V5.
The ordered vector attributes each spent output to the supplied parent or to
that earlier original transaction and output ordinal. No caller-supplied
previous-output vector is used by these endpoints. The computed projection
installs the TxID in `hash` and the separate authorizing-data commitment in
`authDigest`. See the [public Lean consumer](../examples/downstream/Zip244.lean).
Header and later DTO fidelity, parent-state authenticity, Script execution,
signature/proof validity, transaction-Merkle inclusion, and block commitments
remain separate. The closed prepared-path cases use a supplied finite parent;
their success does not establish consensus admission.
The prepared use-site tests run all four shielded constructors. They check
the selected original authorization span independently of the common digest,
including nonzero Sapling spend and Orchard action indices, and require
nearby missing-authorization refusals. Output-only Sapling binding and
coinbase binding are separate cases. Raw shielded digest observations
establish decoded source shapes only; they do not execute use-site selection.
The span-only locator theorem places the exact 64-byte authorization field
inside the selected occurrence's interval and establishes readback from the
original block bytes. The locator does not check signing-era admission or
branch agreement. Compiled prefix controls report predecessor-output,
identity and order refusals separately from a forward reference that
reaches preparation and fails with a missing UTXO.

The staged endpoint checks every derived BLAKE2b-256 request/reply
association, including stage, node, occurrence, optional signing request,
personalization, message and 32-byte reply. The statement requires a
Truthful primitive interpretation; an associated reply is not by itself
evidence that the helper computed BLAKE2b correctly.
The gate requires every reviewed leaf, intermediate, root, budget, and
primitive-parameter control; a positive family count cannot cover an
omitted experiment. It checks the complete poisoned batch against the
independently expected edit, including unchanged siblings and prior batches.
An association failure stops before dependent dispatch. An isolated false
digest with the correct echo must pass association and fail independent
comparison at the poisoned node. One replay keeps the original occurrence
and input but changes the signing-request ID.

The Lean JSONL probe caps a request line at 16 MiB, the decoded source at
2,000,000 bytes, and the previous-output vector at 48,780 entries. It caps a
decoded previous script at 2,000,000 bytes and their aggregate at 4,000,000
bytes. These are harness limits, not consensus rules. Requests are LF-delimited
(CRLF also works); the probe flushes each response without waiting for EOF.
A malformed or truncated line yields one protocol refusal; an overlong line
yields one resource refusal and is drained through its next newline. Neither
dispatches a primitive request. The streaming controls use reduced caps on
the same compiled path. The Python reference checks canonical wire grammar,
not JSONL transport. Zebra has an exact object schema, a larger backing
source cap, and terminates on an overlong request instead of draining it.

From the project root, build the bounded probe and both native helpers, then
use a fresh `$RUN/zip244` directory:

```sh
(cd lean && lake build historical_v5_digest_probe Zcash.Validation.Historical.V5PreparedEndpointProofs)
cargo build --locked --offline --release -p zebra-oracle --bin zip244-zebra-observe --bin blake2b256-batch
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/zip244" v5-zip244-digests \
  --zebra-zip244 "${CARGO_TARGET_DIR:-target}/release/zip244-zebra-observe" \
  --blake-backend "${CARGO_TARGET_DIR:-target}/release/blake2b256-batch"
```

The gate requires independently stated decoded source conditions, not
fixture labels, live fixture-generator output, or aggregate counts. This
includes all 250 undefined byte tags, both ciphertext partitions, both
previous-script framing widths, and the exact source and context of each
applicable pinned vector slot. Signed previous-output amounts are checked at
both i64 bounds and outside them, including the complete vector under ACP.
Representability does not imply a monetary amount is allowed.

The receipt binds generated and dispatched requests to the same jobs,
occurrences, and contexts and distinguishes applicability, attempts, dispatch,
raw worker output, associated responses, and independent comparisons. A failed
run retains its last established stage and partial records without credit
for passed obligations.

Zebra compares final TxID, authorization commitment, and signature digest
only in its reviewed typed V5 domain. The gate distinguishes typed-reader,
source-fidelity, and observer-precondition refusals from operational failures.
For example, a well-formed `SINGLE` context with no corresponding output
must reach the intended signing guard, not a wire or resource refusal. The
SDK helper's empty-output fallback is not evidence of checked signing. Native
comparator controls challenge digest values, source and context association,
classification, and refusal boundaries separately from the Lean comparator.

### V6 ZIP 229 transaction digests

`v6-zip229-digests` compares the actual Lean construction, every staged
BLAKE2b-256 preimage and result, and an independent `hashlib` reference from
original V6 bytes. Native Zebra calls observe final digests in their typed
domain. Mandatory native-reader rows cover transparent output amounts at
−1, zero, `MAX_MONEY`, `MAX_MONEY + 1`, and the signed i64 maximum, plus
fully null coinbase outpoints with valid boundary lengths, too-short or
overlong scripts, and noncanonical height encoding. The H424 shielded
suffix splice is also tested with an over-range transparent output. All
these rows retain raw digest success. Native typed reader refusals and
observer guards such as an unavailable `SINGLE` output are separate
observations; neither is a raw-grammar or consensus verdict.
V5 keeps its original anchor-sensitive effect path; a later V6 in the mixed
block route must now be included with both ZIP 229 roles, not refused or dropped.

The pinned `zcash_primitives 0.31.0` has a fixed empty NU7 V6 header, TxID,
and shielded signature hash. It has no applicable fixed V6 authorization or
six-mode signing vectors. Those paths are qualified by independent computed
comparisons, not relabeled upstream literals. `NU63-DIGEST-001` through
`004` are local characterization vectors with a shared native hash backend,
not independent signing expectations.

Prepared signing checks actual selected and earlier computed DTOs before
using the ordered resolution vector maintained by preparation. Successful
public transparent and shielded endpoints conclude the independent V6
`DigestSpec`, checked context, selected policy and branch. Transparent
success entails the exact request suffix and legal mode; external Script
fidelity is only needed to attribute that request to actual Script. Shielded
success locates the exact original 64-byte field for its pool and use.
Truthful staged signing composes to the same result under its operational
limit; preparation computes its DTO hashes through separate interpretations.
An exact reply echo is association evidence, not proof of hash truth.

The indexed prepared fixture compares actual requests and spans at zero
and one in Sapling, Orchard and Ironwood; out-of-range and absent-component
requests must reach the distinct missing-authorization boundary. The
comparison rejects one-item sources, duplicate items, and substituted
ordinals, scoped receipts or spans. Three building selector faults and
a corresponding coupled Ironwood source/executable fault are challenged
by the unchanged witness. The genuine lane calls the Lean source locator
on the original occurrences, separately from native proof and signature
verification. H425 derives its transparent context from H422; H429 has
no transparent inputs and retains the known-anchor Sapling proof negative.
Neither establishes full prepared-state provenance for the genuine lane.

The source-field mode theorem fixes the original header and all shielded
effects, not the full transparent payload. NONE and SINGLE keep their
sequence commitments when ACP is not set; SINGLE still binds the selected
output. ACP accepts explicitly transported selected ordinals, not an
arbitrary change to the selected input or its previous output.

From the project root, use a fresh `$RUN/zip229` and the configured original
NU6.3 corpus under `$INPUTS/corpora/nu63`:

```sh
(cd lean && lake build historical_v5_digest_probe historical_v6_digest_probe \
  Zcash.Validation.Historical.V6SignatureDigestProofs \
  Zcash.Validation.Historical.V6PreparedSigningStagedProofs Zcash.Transaction.Digest.V6.Properties)
cargo build --locked --offline --release -p zebra-oracle --bin zip229-zebra-observe --bin blake2b256-batch
(cd crates/offline-native && cargo build --locked --offline --release --bin zip229-genuine-observe)
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/zip229" v6-zip229-digests \
  --inputs "$INPUTS" \
  --zebra-zip229 "${CARGO_TARGET_DIR:-target}/release/zip229-zebra-observe" \
  --zip229-genuine "${CARGO_TARGET_DIR:-crates/offline-native/target}/release/zip229-genuine-observe" \
  --blake-backend "${CARGO_TARGET_DIR:-target}/release/blake2b256-batch"
```

To copy the exact targeted requests, responses, diagnostics, mutation
artifacts and selected NU6.3 raw inputs for review:

```sh
python3 -B tools/historical_review_capsule.py export-zip229 "$RUN/zip229" "$CAPSULE" --inputs "$INPUTS"
python3 -B tools/historical_review_capsule.py verify-zip229 "$RELOCATED_CAPSULE" \
  --expected-manifest-sha256 "$MANIFEST_SHA256"
```

Verification checks the relative inventory and original content identities
without consulting the recorded machine paths. The original receipts and
diagnostics are copied verbatim; executable identities are recorded, not
distributed. The capsule is for inspection, not a full native replay kit.

### Pre-V5 transaction identity and transaction Merkle root

`historical-legacy-identity` is a focused component lane over original
supported V1, effective-V2, V3, and V4 block bytes. It takes no transaction
IDs, leaf lists, spans, or roots from its caller. Lean derives each complete
original transaction interval, issues two ordered single-SHA requests, uses
the first raw 32-byte digest as the second input, and interprets the second
raw digest in `Hash32` wire order. This is a pre-V5 representation domain, not
a height test: unflagged aliases retain their original version word, and V4
remains in scope wherever its bytes occur.

In the upgrade views this path covers the active V1/effective-V2 layouts in
Genesis and Sprout, V3 in Overwinter, and only V4 from Sapling through
NU6.3. A block containing any V5 or V6 transaction is outside its domain,
even if the other transactions are supported. NU7 retires V4, but the
library can still read historical V4 data. See
`operation:transaction:historical-version-format` and
[`Format.acceptsVersion`](../lean/Zcash/Transaction/Historical.lean) for
contextual format admission. Later-era discovery does not extend the
historical mutation flag to Zebra's duplicate-ID policy or change the
fixture provenance below.

V5 wire framing can succeed without enabling identity: the staged operation
checks the whole block before requesting any hashes. The opt-in provider
wrapper delegates the original bytes unchanged when that capability is absent.

The SHA backend accepts only occurrence-tagged one-round byte requests. Its
checked protocol refuses missing, duplicate, stale, misassociated, or
non-32-byte replies. `Checked` association is not a SHA proof: the required
`Truthful` premise remains the explicit boundary between the planner and an
implementation of the single-SHA interpretation. Backend failure, input-size
limits, and malformed transport are operational failures, not malformed
transaction bytes or a block-validity verdict.

The tree preserves leaf order, hashes exactly
`left.toWireBytes ++ right.toWireBytes`, and duplicates an unpaired last node
only while reducing a non-singleton level. Empty reduction is the historical
zero-root/false helper result; block nonemptiness is separate. The reported
historical mutation flag is narrower than duplicate detection: pinned zcashd
[`CBlock::BuildMerkleTree`](https://github.com/zcash/zcash/blob/0512e9eb00f97172346e0fac854625d59771e4f7/src/primitives/block.cpp)
sets it only for an equal final real pair at an even level. The first-party
Rust observation's [`transaction_merkle_and_mutation`](../crates/offline-native/src/historical/nu5_primitives.rs#L1463) notices any real equal
sibling, while pinned Zebra
[`534549fe6b4c851b4785515fd03380cbea9e1a23`](https://github.com/ZcashFoundation/zebra/tree/534549fe6b4c851b4785515fd03380cbea9e1a23)
[`merkle_root_validity`](https://github.com/ZcashFoundation/zebra/blob/534549fe6b4c851b4785515fd03380cbea9e1a23/zebra-consensus/src/block/check.rs#L230-L264)
first compares the root and then rejects any repeated transaction ID before
later checks. These are deliberately separate component observations, not a
claim of an all-consensus disagreement or an equivalence between mutation and
`Nodup`.

The lane verifies the actual
[source archive](https://github.com/zcash/zcash/archive/0512e9eb00f97172346e0fac854625d59771e4f7.tar.gz)
`zcash-0512e9eb00f97172346e0fac854625d59771e4f7.tar.gz` with SHA-256
`715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f`,
observes its `CTransaction::UpdateHash`/`CHash256`/`BuildMerkleTree` path,
and compares nonempty roots with pinned Zebra
[`reduce_merkle_root`](https://github.com/ZcashFoundation/zebra/blob/534549fe6b4c851b4785515fd03380cbea9e1a23/zebra-chain/src/block/merkle.rs#L165-L192).
It retains independent hashlib expectations, seven original blocks, synthetic
representation and mutation shapes, actual request/reply traces, native
observations, Lean results, and named comparison/transport refusals. Its
registered runtime target is `historical_legacy_identity_probe`. It does
not establish native parser fidelity, SHA-256 implementation correctness,
proof verification, PoW, admission, or ancestry. To run just this lane on
provisioned Linux, with `INPUTS` containing the legacy adapter and pinned
parameter/source archives:

```sh
(cd lean && lake build historical_legacy_identity_probe)
cargo build --locked --offline --release -p zebra-oracle --bin sha256-batch --bin zebra-merkle-observe
backends=${CARGO_TARGET_DIR:-target}/release
python3 -B tools/qualification.py --root . --output "$RUN/legacy-identity" historical-legacy-identity \
  --worker lean/.lake/build/bin/historical_legacy_identity_probe \
  --inputs "$INPUTS" --source-archives "$INPUTS/sources" \
  --sha-backend "$backends/sha256-batch" --zebra-merkle "$backends/zebra-merkle-observe"
```

### Overwinter V3 signature digests

The [public example](../examples/downstream/V3SignatureDigest.lean) starts
from an exact bounded V3 cursor and explicit signing context. The raw helper
accepts any branch and any 32-bit hash-type word. Mode selection reads the
low five bits and `ANYONECANPAY`; the final message retains all four bytes
of the raw word, little-endian. The digest stays in raw byte order. A valid
input with no matching SINGLE output still has a digest; an invalid input
index is an error. No-input is a separate target, not a magic index, and
does not imply there is a JoinSplit to authorize.

The historical transparent adapter derives the Overwinter branch from
selection and takes the amount from that input's resolved output in the
immediately preceding transaction state. Its raw signature byte is
zero-extended. The standalone adapter requires a script-context witness.
The [checked Script route](script-execution.md) instead derives the program
from the actual trial: a P2SH redeem script need not equal the spent
output's `scriptPubKey`. The JoinSplit authorization adapter requires
actual authorization and fixes ALL with no transparent input. Neither
adapter verifies a signature or replaces an aggregate native check.

Lean prepares the ZIP 143 component messages and then the final message.
Disabled components are literal zeroes; enabled empty messages are
hashed. The proof assumes truthful personalized BLAKE2b-256 results for
the exact requests. BLAKE2b is unkeyed, unsalted, and configured for
32-byte output; personalization is a parameter, not prepended text.
The primitive controls reject both truncating a 64-byte result and hashing
the personalization as a message prefix, even when the replies associate
correctly and contain exactly 32 bytes.
`Batches.decodeExact_truthful_iff` binds the returned view and digest to
the entire supplied interval under that premise; `Batches.decodeExact_ideal`
derives completion from the wire grammar, raw context and primitive limits.
`single_nonselected_outputs_irrelevant` preserves the digest relation
when the selected optional output and other committed fields are unchanged.
Bounds, bad signing contexts, mismatched replies, and process failures
remain distinct failures, not zero digests or consensus verdicts.
The existing primitive and reply boundary can also be used for a future
ZIP 243 implementation; V4 requires its own field relation and proofs.

`historical-v3-signature-digest` compares the actual process path with
independently constructed Python messages and literal ZIP 143 vectors,
and with the pinned zcashd `SignatureHash` on the same serialization and
signing context. The contexts supplied for the original Mainnet blocks
347500 and 347501 are synthetic. These comparisons do not prove the
BLAKE2b implementation, process marshalling, script execution, or
admission. The ZIP 143 operations appear as active only in Overwinter;
the library can analyze historical V3 bytes without asserting V3
admission in later eras.

The separate `fixtures/zip143/zip_0143_edge_cases.json` export covers all six
canonical modes (including SINGLE at a nonzero in-range index) and script
lengths 0, 252, and 253 on a transparent-only transaction with nonnegative
amounts. It uses the seven-column `zcash-test-vectors` schema from base
`78321beacb0e0477e33cd002b56585a107c2708c` without changing the ten
original vectors. The gate checks its digest literals and runs the same
bytes and contexts through Zebra's typed reader and `Transaction::sighash`
(Zebra revision `534549fe6b4c851b4785515fd03380cbea9e1a23`,
`zebra-chain` 16.0.0, `zcash_primitives` 0.31.0). The portable cases add
coverage without replacing the wider raw-helper inputs.

```sh
(cd lean && lake build historical_signature_digest_probe)
cargo build --locked --offline --release -p zebra-oracle --bin blake2b256-batch --bin zip143-zebra-observe
backends=${CARGO_TARGET_DIR:-target}/release
python3 -B tools/qualification.py --root . --output "$RUN/v3-signature-digest" historical-v3-signature-digest \
  --worker lean/.lake/build/bin/historical_signature_digest_probe \
  --inputs "$INPUTS" --source-archives "$INPUTS/sources" \
  --blake-backend "$backends/blake2b256-batch" --zebra-zip143 "$backends/zip143-zebra-observe"
```

### Sapling V4 signature digests (ZIP 243)

The raw endpoint consumes exactly one flagged V4 transaction with the Sapling
group ID and canonical counts. It hashes the encoded signed `valueBalance`
even when both Sapling action vectors are empty. This is representation
support, not admission: the contextual Sapling balance check rejects a
nonzero balance without either action vector. ZIP 256 distinguishes that
original encoding from the zero to which some native readers normalized it;
a native refusal or normalized read is not a successful comparison of the
original digest.

The same signed amount representation and unnormalized 32-bit hash word are
available to raw callers. The transparent authorization wrapper instead uses
the actual signature suffix byte and the value of the resolved previous output.
A caller supplies `scriptCode` with the explicit script-fidelity premise; it
need not equal that output's locking script. The transaction-wide JoinSplit,
Spend, and binding message uses ALL with no transparent target.

Contextual V4 selection uses the existing containing-block registry from
Sapling through NU6.3. V4 and V5 coexist where the policy permits both; NU7
does not admit V4. For NU5 the registry retains `0xc2d6d0b4`, as in ZIP 252
and pinned Zebra, notwithstanding the conflicting literal in pinned protocol
§4.10. Raw V4 analysis does not imply admission in a chosen epoch.

The checked staged endpoint `V4.Batches.decodeExactM` issues up to six
component requests and one dependent final request. It distinguishes wire,
target/amount, resource, and provider protocol errors. The downstream
`V4SignatureDigest` example applies the exact-byte theorem to a truthful
exchange and recovers the original indexed output interval. Truthfulness is
an explicit premise, not a result of judging response association.

The pre-Canopy zcashd `SignatureHash` observer preserves a raw 32-bit hash
word and signed `CAmount`; `NOT_AN_INPUT` is a distinct sentinel. The pinned
Zebra reader requires exact typed V4 reserialization and a registered branch.
For a transparent target it uses `Transaction::sighash` for canonical modes
and `sighash_v4_raw` for other byte tags. It refuses words wider than one
byte and amounts outside Zebra's nonnegative range. With no target, Zebra's
authorization API uses ALL regardless of the supplied byte, so the observer
requires raw type `0x01` exactly. After an exact source round trip it reports
other byte tags as `context/no-input-hash-type` and upper words as
`context/raw-hash-type-word`, without returning a digest. Lean and the
zcashd raw helper retain the broader domain. Zebra's V4 sighash shares
librustzcash; wrappers around it do not count as separate authorities.

The process gate runs the original pinned vectors, independent raw-parser
transcripts, portable vectors, native observations, and live reply controls.
After provisioning the adapters and building the probe and Rust consumers:

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/zip243" \
  historical-v4-signature-digest --inputs "$INPUTS" --source-archives "$INPUTS/sources" \
  --worker lean/.lake/build/bin/historical_signature_digest_probe \
  --blake-backend target/release/blake2b256-batch \
  --zebra-zip243 target/release/zip243-zebra-observe
```

## 2. Select the contract

If the Lean upgrade identity source changed, run
`python3 -B tools/zpoon.py config generate --refresh-upgrades`. Inspect
`python3 -B tools/zpoon.py contract diff`; select intentional changes with
`python3 -B tools/zpoon.py contract update --apply` and refresh the generated
view with `python3 -B tools/zpoon.py docs`. Do not hand-edit either derived
file or treat reselection as a qualification run.

For a reusable export add `--closure-output DIR --closure-retain-artifacts`
to `contract diff` or `contract update --apply`. Name extra registered Lake
workers with repeated `--closure-target NAME`. Reuse requires both
`--closure-base BASE/closure.json` and `--closure-base-sha256 SHA256`,
where the digest is independently supplied. Output directories must be new.
`--closure-checkpoint` compares against the uncached exporter on the
installed build; for an independent clean build use `--export-sha256`
with its complete export digest instead. Neither check reruns a campaign.
Use `python3 -I -S -B tools/closure_readback.py verify DIR/closure.json
--sha256 SHA256 --require-retained` (plus `--base BASE/closure.json
--base-sha256 BASE_SHA256` for a delta) for detached logical readback.
This authenticates the producer's compiled evidence, not a local kernel run.

Portable captures include the root Lake configuration, selected module
sources and companions, and the selected executables' link responses and
traces. An older receipt lacking these inputs is not a standalone reusable
base. Keep its original reader and source authority, or issue a new capture.
Unsupported compiler options (including forced C headers) block reuse:
an ordinary Lake rebuild might still consume the same stale object. For
delivery capsules, `dependencies` checks archive seals only. Use `read`
to verify member reconstruction and the requested role's claims.

## 3. Run the registered checks

Use the [native setup and fixture recipes](native-checks.md) to provision
Linux, the pinned tools and Zebra, and `INPUTS`, the root of the corpora,
adapters, parameters, and upstream source archives. Use the profile to
select the corpus and pin its inputs. If generating a continuation, keep
the checked predecessor bytes and indexes; the producer's writable state
is not a replay input.

Set `ZPOON_EXPECTED_CONTRACT_SHA256` to the independently selected digest.
Run the focused command once per required integration `PROFILE` selector.
Use one fresh `RUN` directory for the session; each command uses its own
new child directory.

```sh
: "${ZPOON_EXPECTED_CONTRACT_SHA256:?set the selected contract digest}"
export ZPOON_EXPECTED_CONTRACT_SHA256
RUN=$(mktemp -d)
python3 -B tools/zpoon.py config check
python3 -B tools/zpoon.py docs --check
python3 -B tools/zpoon.py check
python3 -B tools/zpoon.py verify --suite integration --profile "$PROFILE" \
  --inputs "$INPUTS" --run-dir "$RUN/$PROFILE"
python3 -B tools/zpoon.py adversarial --tier fast --run-dir "$RUN/fast"
python3 -B tools/zpoon.py verify --suite bounded --inputs "$INPUTS" --run-dir "$RUN/bounded"
```

Public CI runs the pure checks and fast cases. The full bounded suite runs
on a provisioned Linux host and includes all required profiles and the
mandatory adversarial campaign. It does not include a long Mainnet replay.

## 4. Assemble the review handoff

Supply an exact source archive or immutable checkout, including the selected
contract, dependency pins, and the pinned Zebra tree. Bind observations to the
source closure, contract, toolchains, profiles, corpus indexes, and executable
identities of that run. Provide the indexed raw inputs or an exact recovery
route, and map each requirement to its implementation, claim, ordinary check,
and evidence selector.

Keep per-case and per-operator outcomes, their distinguishing observations,
and the omission controls that protect required inventories. A proof-failure
mutation is not a compiled positive countermodel; retain the baseline and
mutant witnesses and their compilation results where the gate requires them.
For replay evidence, retain actual parent/child observations and the original
bytes, native exchanges, reference decision, and state comparisons for each
selected transition. Scope an isolated native mutation to the operation
actually observed; it is not a worker commit.

Keep raw observations with host paths private. Export portable receipts with
hashes and lengths, a manifest, and regular-file checksums. Record the hashes
of separately provisioned inputs even when binaries, SDKs, and proving
parameters are not included. A newer checkout does not inherit an earlier
run's source-closure identity.

## Read a sealed handoff

Verify the delivered archive hash and run `sha256sum --check --quiet SHA256SUMS`
at its extracted top level on Linux. Read the commit, source closure, and
contract from its verified `manifest.json`. Recompute the source closure with
[`source_closure`](../tools/observations.py) (from `source/`, run
`PYTHONPATH=tools python3 -B -c 'from pathlib import Path; from observations import source_closure; print(source_closure(Path.cwd()))'`).
It includes the Zebra symlink targets as well as file contents.

Pure checks work in the complete source extraction. The native context and
seeded lanes also inspect Zebra's Git revision. In a Git checkout, initialize
the pinned submodule. For a source archive, attach the pinned Git metadata
without replacing the already verified vendor bytes (from `source/`):

```sh
zebra=$(python3 -c 'import json; print(json.load(open("requirements/vendor-zebra.json"))["revision"])')
git -C vendor/zebra init --quiet
git -C vendor/zebra fetch --depth=1 https://github.com/ZcashFoundation/zebra.git "$zebra"
git -C vendor/zebra update-ref HEAD FETCH_HEAD
git -C vendor/zebra read-tree HEAD
```

Run the same qualification workflow with the archive's contract digest and
its `inputs/` root after provisioning the omitted inputs. If the capsule uses
the NU6.3 format, run `tools/historical_review_capsule.py verify` under Python;
use `verify-nu7` for the NU7 format. In either case pass the capsule directory
and `--expected-manifest-sha256` from the verified handoff. The verifier
checks consistency of retained records; it does not recompute omitted full
state or verify the captured cryptography.

For changes to historical transaction versions, the ordinary Lean tests and
adversarial campaign cover the selected format, effective layout, and branch
checks separately from full validation. The coupled source/executable cap
control must fail an independent positive source witness. A native alias probe
may establish legacy framing and preservation of the transaction ID preimage;
a changed block with its original commitments is not an acceptance test.

## Retained evidence examples

These records are scoped to their named source and contract, not to later
checkouts. Use the catalog for current claims, not copies of old theorem types.

### NU6.2 Linux run

The retained Linux run used source closure `4ada32bce9585c6b3d56e3a86033c42abf724cf7183826b660212a163401a8d6`,
contract `8baa775f8605d8f31b7ecb9dbd54b0f7556779b79264619101a0e9fa44bc6473`,
and Zebra `534549fe6b4c851b4785515fd03380cbea9e1a23`.

| Gate | Retained result |
|---|---|
| Bounded Linux suite | 19 passing lanes, 14,944 reported executions |
| Configured NU6.2 | 521 historical executions, including 420 original blocks from genesis through H419 |
| Fast adversarial | 185 component cases, 7 behavioral distinctions, 2 proof distinctions |
| Mandatory adversarial | 265 component cases, 97 mutations, 19 evidence controls, 4 pinned Zebra V4 comparisons |

The configured tip was `001a6a8bb20b81b235589de8ddeefaefcda2feaf68c769c607bda40b9a0da7f5`.
The H412 Orchard proof and the pre-restriction note spend verified after
reactivation. Its two H420 raw controls refused without jobs or state
change, including one that claimed H419. Mainnet funding comparisons
through H3,428,142 were parameter checks; the bounded Mainnet corpus was
genesis only.

### NU6.3 legacy boundary

The configured profile replays through H479 and refuses both H480 candidates
before producing jobs, even with a false coinbase height. In the source,
`SourceAcceptedHistory.beforeNu7` requires a positive cutoff and applies
only when the scheduled profile lacks the NU7 parameter object. That
limitation does not apply to an explicit opt-in. Follow the registered
`SourceGenesisState`, `GenesisOrigin`, and `SourcePreparedStep.ledgerDelta`
into `SourceAcceptedHistory.monetary_sound` and its
`interpretedExecutionHistory_monetary_sound` corollary. The native fixture
guide retains the original/projection distinctions for the Ironwood and
Sapling controls.

### NU7 source review archive

The qualified archive records its reviewed baseline separately in
`manifest.json`. The primary selector `configured-regtest-nu7` retains the
H0–479 prefix; `configured-regtest-nu7-funding` uses its own prefix and
funding schedule. Selector names do not assert a public Regtest deployment.
The early configured Testnet threshold in the source is `0x03040000`, not
pinned Zebra's `0x0303e946`; the two required histories activate outside
that discrepancy.

| Requirement | Implementation or check | Selector under `evidence/` |
|---|---|---|
| Authority, activation, header context, V4 retirement, and budgets | `atlas/source/source.lock.json`; `Zcash.Upgrades.Historical`; `Zcash.Header.Historical`; public policy/header probes and configured replay | `public-headers.json`; `configured-regtest-nu7.json` → `nu7PublicParameterLedger`, `nu7Ledger.landmarks` and `controls` |
| Prefix, seed, and scheduled bound | `tools/historical_nu7_evidence.py:qualify_nu7_ledger`; `SourceSeedToUnclaim`; `sourceScheduledSupplyBound` | `configured-regtest-nu7.json` → `nu7Ledger.prefix`, `landmarks.pre-activation`, and `accounting`, with the NU7 and NU6.3 raw indexes |
| Fee split, reissuance, and ledger refinement | `Zcash.Accounting.Historical`; historical `LedgerProofs` and `AcceptanceProofs`; paired supplied-context checks | `policy-observers/`; `nu7PublicParameterLedger`; capsule primary transitions |
| Inherited pools, native V5/V6, repair, and cold replay | `historical_replay.rs`; both configured selectors; `workerFinalize_rejection_nsm_nonmutation` for every finalization error | Both configured ledgers; `capsule/selection.json`; `lean-audit.json` |
| Live funding and exclusive obligation end | Historical accounting source, executable, and proofs; configured funding lane | `configured-regtest-nu7-funding.json` → `nu7FundingLedger.fundingPayments` and `controls`; funding negative and repair exchanges |
| Q1 capsule semantics | `tests/review_capsule_controls.py` and the ordinary capsule verifier | `controls/catalog-integrity.json`; `controls/review_capsule_controls.log` |
| Q2 compiled genesis countermodels and required operators | `tools/historical_genesis_mutants.py`, `tools/historical_nu7_accounting_mutants.py`, and the mandatory gate | `compiled-witnesses/`; `campaign-mandatory.json` → `plannedCases`, `cases`, `selectedOperators`, `experiments`, and `evidenceControls` |
| Source ownership and generic execution-to-source refinement | `tools/integrity.py`; `tests/lean_integrity_mutations.py` exercises the authoritative gate with an `acceptPrepared` alias | `lean-audit.json`; `controls/lean-integrity.json`; `controls/lean_integrity_mutations.log` |
| Independent difficulty semantics and exact native targets | `SourceDifficulty`, calculator refinement and the full-history bridge; exact median, rounding and cap probes, and compiled semantic countermodels | `difficulty/difficulty-comparison.json`; `compiled-witnesses/difficulty-*/`; `lean-audit.json` |
| Historical selector scope and remaining semantic work | `requirements/model.json`; `query --semantics`, `config check`, and `docs --check` | `source/docs/consensus-coverage.md`; independent source/contract identities in the handoff manifest |

The separate [retained seed audit](historical-validation.md#seed-backing-on-a-retained-branch)
checks the occurrence inventory, checkpoint transfer and backing of each
candidate path. Its gate does not infer a future budget from a present bound.
It distinguishes zero modeled genesis issuance from the configured subsidy
function at zero. Separate retained histories test reissuance at activation
and one block later. The complete review release includes both current
capsules, the pinned Zebra tree and the original campaign archives.

The configured seed calculation uses scheduled issuance at H1–479 minus
the six issued coordinates at the actual accepted H479 snapshot:
240,625,000,000 − 240,624,979,999 = 20,001 zatoshis. The parent stores zero.
The public seed-to-underclaim relation remains an explicit premise. The
capsule's old-branch mutation distinguishes native authorization, not worker
acceptance. The public accounting vectors and configured histories do not
authenticate public ancestry.

After running the applicable checks above, reproduce the audit and export
with the same source and ordinary tools:

```sh
python3 -B tests/review_capsule_controls.py
python3 -B tests/lean_integrity_mutations.py
python3 -B tools/nu7_review_audit.py "$RUN/lean-audit.json"
python3 -B tools/nu7_review_evidence.py "$RUN/bounded/observations.json" \
  "$RUN/fast/adversarial.json" "$RUN/evidence"
```

### Experimental V7 envelope

`work/nu8-v7-envelope` starts at `e123a4cd40da0c23159feff53c663d44d70ade82`.
Its only format authority is [ZIP 248](../atlas/source/zcash-zips-source/zips/zip-0248.rst)
at `fe4349d6a619e05226c261a9b2517c86a5fe18bf` (SHA-256
`4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf`).
The provision links on `operation:transaction:experimental-v7-envelope` cover
selection, the four common words, records, mandatory map rules and the
boundary with bundle-aware parsing and consensus. See also `protocol.tex`
9257–9261 and 13761–13767 for integer order and flag convention, and
[ZIP 204](../atlas/source/zcash-zips-source/zips/zip-0204.rst) 247–277 for
minimal full-u64 CompactSize. Unlike the older five-word draft, this revision
has `07 00 00 80 20 a3 87 87`, branch and expiry, **no** outer lock time.

Import `Zcash.Experimental.NU8` and open `Zcash.Transaction.V7.Envelope`.
`decodePrefix` returns a view and next cursor; `decodeExact` also exhausts
the selected limit. Both retain raw u32 branch and expiry. `decodeChecked`
adds nonzero branch and expiry 0 or 1–499999999, not branch recognition,
height or coinbase checks. Each map has a mandatory count. Entries start
with type and variant. Deltas carry a nonzero signed i64; effects and auth
carry a length and opaque bytes. Types strictly increase within each map.
Variants agree across maps; auth requires an effect, not conversely.
Unknown types, unbalanced values and invalid inner syntax can all pass.
`View.join` preserves role-specific ordinals and physical spans, with no
fabricated zero delta. `effectEnd` precedes the auth count. Use
`runPayload` on the selected occurrence: the callback receives its exact
original subcursor and must preserve bytes and limit and finish there.
Callback semantics still require a body-specific proof. See the
[downstream example](../examples/downstream/V7Envelope.lean).

`WithBudget` readers check minimum remaining bytes (10 or 3 per entry)
before per-map and remaining aggregate entry caps, then read the records
without copying bodies. After framing they check individual and cumulative
payload bytes, map rules, exactness and finally intrinsic fields, in that
order. Defaults use the starting cursor's remaining bytes for each cap.
Errors locate the absolute field or count start, the transaction start for
selection/intrinsic checks, or the endpoint for whole-map and trailing checks.
`resourceRefused` is not malformed input. `encodeWithBudget` validates the
materialized value before testing total output size including its prefix.

The JSON-lines inspector takes batches up to 16 MiB; bytes are lowercase
hex, integers decimal strings, spans half-open absolute offsets. Pinned Zebra
has no matching reader. The independent Python grammar checks every field,
interval, payload, join and reconstructed byte, not just the verdict.

The [reviewed request inventory](../fixtures/v7-envelope-requests.json)
contains SHA-256 of each complete request using `observations.canonical_hash`.
It was frozen from the reviewed `e3acea2691` request stream (SHA-256
`855cc0ac7b7b2e744db9d8d9010519e4750871804df7b8383d567bb003a469b3`):
104 curated cases and a separate `generated` group of eight. Intentional
witness changes require reviewing the request, its digest and the inventory
pin in `scenario:experimental-v7-envelope`. That scenario separately names
each mandatory fault, witness, preserved positive and classification. Checking
never updates either inventory.

Use the provisioned checkout and the independently selected contract digest.
Choose `ZPOON_LAKE` if the pinned Lake launcher is not on `PATH`. Use a fresh
output directory outside the source closure:

```sh
: "${ZPOON_EXPECTED_CONTRACT_SHA256:?set the reviewed integrity contract digest}"
RUN=$(mktemp -d)
python3 -B tools/qualification.py --root . --output "$RUN/component" \
  v7-envelope --v7-probe lean/.lake/build/bin/v7_envelope_probe \
  --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256"
```

The gate builds `Zcash.Experimental.NU8`, the inspector and the historical
projection target, builds downstream `V7Envelope`, runs `tools/v7_integrity.py`
and `tools/zpoon.py check`, then executes the built inspector, stable guards
and Lean mutations. It checks the source closure and resolved Lean/Lake
identities across stages. Lake may reuse valid build products; the receipt
records the build pipeline, not a proof of the compiler or host.
`receipt.json` binds the audit, command logs, `v7-requests.jsonl`, full
`v7-evidence.json` observations and the final mandatory controls. Family
counts mix requests, guards, mutations and tests; they are not a transaction
count. For focused checks, run `python3 -B tests/v7_reference_controls.py -v`
or `python3 -B tests/v7_runner_controls.py "$RUN/component/v7-evidence.json" -v`
on the unchanged checkout with its original build products.

The envelope operation alone treats all payloads as opaque. Neither experimental
operation widens V1–V6 dispatch or supplies registry activation, fees, digests,
cryptography, block parsing, state transitions or deployment policy.

### Experimental V7 shielded payloads

`operation:transaction:experimental-v7-shielded` uses the same immutable
[ZIP 248](../atlas/source/zcash-zips-source/zips/zip-0248.rst). Lines 450–601,
603–677, 679–697 and 767–835 cover the map, framing, balancing and selected
local rules; 1203–1218, 1534–1545 and 1710–1729 cover metadata, contexts and
derived counts; 2254–2387 and 2533–2683 define the two physical layouts.
Only individual 96/756/820-byte effects reuse the older field codecs.

Import `Zcash.Experimental.NU8`, open `Zcash.Transaction.V7.Shielded` and
call `project budget cursor` as in [V7Shielded](../examples/downstream/V7Shielded.lean).
A successful `Checked` contains the exact raw envelope and a `Source` proof.
It does not select an upgrade or assert intrinsic header validity. A variant-zero
occurrence of type 2, 3 or 4 requires both payloads by key, not equal ordinals.
`Owner.physical` distinguishes the original signed delta from omission;
`Owner.balance` gives zero on absence. Positive releases value from the pool.
`Projection.remainder` retains all unsupported occurrences, including unknown
variants of these types. `Checked.reconstruct` re-encodes known fields, never
substituting original known payloads for a failed writer.

`readSignature` is raw framing; `readRecord` also requires nonempty info and
no associated data for sighash variant zero. Other nonzero variants retain
their bytes without algorithm support. `spendSites` and `actionSites` use
pool-local indices. Every Action points to the one aggregate proof, even with
disabled flags or repeated commitments. Variant-zero `context` is empty for
binding, two little-endian bytes below index 65536, and unavailable above
that domain. Unknown algorithms have no context here. No message is computed.

The probe consumes JSON lines with lowercase `bytes` hex, decimal strings
`start`, `limit` (exclusive) and `budget` fields `perMap`, `entries`, `payload`,
`totalPayload`, `items`. One item is charged per Spend, Output or Action across
all three pools. Authorization cardinalities follow these lists, with a
66-byte minimum per checked signature. A budget refusal is operational.
The 16 MiB probe batch limit is a transport bound, not a consensus rule.

```sh
RUN=$(mktemp -d)
python3 -B tools/qualification.py --root . --output "$RUN/shielded" \
  v7-shielded --shielded-probe lean/.lake/build/bin/v7_shielded_probe \
  --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256"
```

This runs the envelope gate afresh, builds all three inspectors and downstream
examples, checks their kernel closures and the selected pure contract, then
executes the [shielded inventory](../fixtures/v7-shielded-requests.json).
The independent Python oracle shares the reviewed outer parser, encoder and
strict comparator, not Lean payload selection, counting or reconstruction.
Dummy cryptographic bytes exercise layout only. There is no matching pinned
production V7 comparison. `shielded-evidence.json` records per-pool and role
inventories, generated shapes, absolute intervals, materialized bytes, exact
failures, comparator controls and isolated Lean faults. The coupled Orchard
flag fault must still elaborate the body and projection equivalences. A
failed compilation, lost positive or unrelated rejection earns no kill.
The guards also exercise stable V5-only and V6-only blocks at the NU8 cutoff.
This is component evidence, not a complete bounded-suite result.

The frozen shielded inventory retains the original 97 identities. For each of
`orchard` and `ironwood`, `*-proof-27` and `*-proof-28` carry 64,064 and
66,336 proof bytes (`fd40fa` and `fe20030100`). `-short` and `-long` change
only the proof length and corresponding bytes; `*-proof-28-wrapped` carries
800 bytes. All retain the full signature suffix. Those negatives must reach
`shape/proofSize`. `outputs-{252,253}` and `*-actions-{252,253}` exercise
the `fc`/`fdfd00` count transition. Only the large Action witnesses raise the
request allowances to 600,000 bytes per payload and 850,000 combined.
`coupled-proof-u16` narrows the shared formula in one isolated Lean unit:
both 27-Action positives must survive, both valid 28-Action cases must now
fail at the proof check, and both wrapped cases must now reconstruct.

For each coupled fault the actual `lean --run` invocation also emits
`<label>.audit.json`. `tools/v7_mutation_audit.py` requires the three local
decoder equivalences for that lane, their local source and executable owners,
the same statement fingerprints and direct type dependencies as the reviewed
facade, and permitted axioms. The consumer regenerates the source, checks its
identity and the audit, command, completion and input/output transcripts.
`proof-omission/` holds separate successful executions of the envelope zero
and shielded cross-address faults with the proof work removed. Their unchanged
probe responses must **not** earn elaboration credit. These are evidence
controls, not additional behavioral kills.

#### Review provenance

The shielded candidate starts on `work/nu8-v7-shielded` at the
`experimental/nu8` base `b2146e12e057bd3ec880a727655fe0ee0a394cd2`
(accepted envelope review repairs). Its parent is the heading edit
`2a407cbcd53a0b5d4e952d796ca6b68dcfcd6b49`, following the envelope
implementation `e3acea269111e16308a861c05a590898cdad8b52`. The working
snapshot incorporates mainline content through `b5f5bfbd129218c16aa78cdf6d1bc32a2cd5ef09`
(Script sigops, after `e2194fd31c14c4e94200a94719e0590925bab4a2` Sapling
statement inputs), not a second Git parent. The handoff's dirty-tree
inventory and receipt source closure identify content beyond HEAD. No
branch name selects a wire format or authorizes a transaction.

An archive without `vendor/zebra` cannot reproduce the closure as extracted.
Materialize the exact revision with `python3 -B tools/zpoon.py vendor zebra`
(or supply `--repository /path/to/local/zebra`). The [vendor pin](../requirements/vendor-zebra.json)
binds revision `534549fe6b4c851b4785515fd03380cbea9e1a23`, 1,642 files
and content SHA-256 `54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c`.
Lake products are rebuilt, not treated as source. Replay the gate with
the independently reviewed contract digest, never the digest of the JSON file.

### Experimental V7 PQ authorization

`v7_pq_probe` takes [typed coin requests](#experimental-typed-coin-resolution)
at a configured active draft cut, branch and epoch `0x42e13092`. It returns
the retained parent and either `conditional-pq` with the shared proposal
and complete ordered `coverage`, or a refusal. `attempts` on a script
refusal ends at its first failing input. An empty PQ list needs no
invented check. Signing filters cannot suppress work. Imported inventory
and funding remain supplied assumptions, not authenticated history.

The [public consumer](../examples/downstream/V7PQ.lean) reads the original
interval, actual coin, full signing vector, local PQ message and accounting
row from the same submission. `PQ.check_iff` characterizes association and
successful execution; `check_refusal` characterizes a failed prefix.
`OriginalJob.signing` uses the full mixed-kind vector, not a second list.
`PQ.input_execution` also recovers a `VM.BodyRun` over the same opened
body, arguments, encoded length, lock time, PQ sequence and recorded events.
This is soundness for successful runs, not a converse for arbitrary source
traces. `VM.Steps` gives adjacent original instruction frames, unconditional
charges and literal/disabled checks even when skipped, and the post-state
item and byte limits. The terminal main stack is one true item; the bounded
alternate stack need not be empty. `VM.Answer` and `VM.CheckStack` distinguish
empty false from a reached, charged, successful nonempty verification.

The Script composition edge is limited to instruction framing, number and
truth encodings, pure local stack equations and their preservation.
`VM.local_preserved` projects a permitted reached local step **after** the PQ
guards and bounds to one event-free legacy instruction with the same stack
and alternate stack. ROLL, time checks, branch rules, hashes and PQ checks
have their own rules. No legacy phase, flags or redeem-script behavior is
imported. `VM.execute_body` proves the stepwise result, independently of
the cryptographic interpretation of the replies.
`Execution.cost` separates reached checks from the static charge (checking
opcodes in the body, even if skipped, capped by the encoded script budget).
Outputs contribute no sigops. `interval_cost` requires ordered, nonoverlapping
spans in one enclosing interval. A block consumer must establish a common
original buffer and complete coverage and add the actual other sigops.
This does not check the global limit, finality, legacy or shielded spends,
choose deployment, or install a child state.

The machine opens the final minimal push against `ZcashIP273Script` before
execution. It charges nonempty checks separately, even for equal bytes.
It checks budget before dispatch and rejects wrong widths without a call.
ADD interprets the number after the signature result, accepting a five-byte
*result* but only four-byte minimal operands. This ordering fixes observability,
not a new consensus precedence between simultaneous errors. Empty signatures
check key width but invoke no verifier. A false nonempty result terminates
the input. `capability`, `identity`, `malformed`, `association`, `limit`,
`provider`, `cancelled` and `timeout` are not cryptographic verdicts.

Each attempt reports `failure: null` or a typed `phase`, `reason` and `pc`
alongside the occurrence, input index and events. Only instruction failures
carry a PC. A diagnostic replay checks the consumed events and actual failure
without calling a provider again. `refusals.json` identifies the stage,
prior event prefix and preserved control. `continuations.jsonl` pairs each
script refusal with a separate valid request on the same probe and checks
both original parents. Strict IF/NOTIF use a balanced body that would finish
successfully under permissive truthiness.
The diagnostic order is specific to this executor, not a consensus
precedence rule for multiple simultaneous faults. Opening precedes initial
bounds. At each PC the frame, literal, count and unconditional exclusions
precede branch-sensitive operands. On a completed instruction the combined
stack bounds precede the next frame; at end, branch balance precedes
cleanstack. A malformed tail therefore need not erase earlier calls.

Source pushes include the body, leaving at most 999 initial arguments.
The 1,000-push cleanup case parses and reaches the operation limit; 1,001
pushes fail during parsing. A push after 999 empty arguments reaches the
permitted 1,000 items and fails cleanstack, not the initial bound. A second
DUP instead exceeds the post-step item limit. Encoded scripts stop at 174,080
bytes; the next byte is refused by the component before body execution.
Initial item and combined byte overflows in the direct VM tests use arbitrary
executor states, not original-script witnesses.

The isolated [Apache-2.0 dependency](../crates/bonsai-native/vendor/bonsai/LICENSE)
is `zpq-blake2-160` 0.4.0-rc.1 from
[the revision cited by ZIP 274](https://github.com/valargroup/bonsai/tree/a501c23f777b02e37f31af8c46231b5f0ce5f46f).
Its manifest, source, example, README and license are vendored unchanged.
The worker uses the locked verifier without default features. Neither the
main workspace nor Zebra needs a dependency change. `fixture-factory` is
only for regenerating the frozen public test material; never fund those keys.
The transaction API passes the 40-byte key, 32-byte message, `ZcashT` and
7,812-byte signature separately. The verifier applies the pure prefix once.
`Bonsai.verify_iff` relates reconstruction to FORS, chain and ordered path
witnesses under full unkeyed zero-salt BLAKE2s-256 and BLAKE2b-512, with
domain personalization and truncation **after** hashing. Neither the regular
signer mask nor counter minimality is required. `verified` and `hashed`
require authentic replies and a refining native implementation. A matching
echo alone cannot prove a worker is truthful. No compiler, I/O, unforgeability,
key lifetime or security-audit claim follows.

With the pinned checkout at `$BONSAI`, independently selected `$CONTRACT`,
and fresh external `$RUN` and `$CAPSULE` paths:

```sh
(cd lean && lake build v7_pq_probe v7_pq_vectors)
(cd examples/downstream && lake build V7PQ)
cargo +1.98.1 build --release --locked --manifest-path crates/bonsai-native/Cargo.toml
NATIVE="$PWD/crates/bonsai-native/target/release/bonsai-native"
BINARY=$(shasum -a 256 "$NATIVE" | cut -d' ' -f1)
LOCK=$(shasum -a 256 crates/bonsai-native/Cargo.lock | cut -d' ' -f1)
(cd lean && .lake/build/bin/v7_pq_probe "$NATIVE" "$BINARY" "$LOCK") < requests.jsonl
python3 -B tools/qualification.py --root . --output "$RUN" v7-pq \
  --probe lean/.lake/build/bin/v7_pq_probe --native "$NATIVE" \
  --upstream "$BONSAI" --expected-contract-digest "$CONTRACT"
python3 -B tools/v7_pq_review.py export --gate "$RUN" --native "$NATIVE" \
  --revision "$REVISION" --contract "$CONTRACT" --upstream "$BONSAI" --output "$CAPSULE"
python3 -B tools/v7_pq_review.py verify --capsule "$CAPSULE" --expected-sha256 "$DELIVERY"
```

Use the producing commit for `$REVISION` and independently retain the
printed SHA-256 of `delivery.json` as `$DELIVERY`. Run the reader from a
trusted matching checkout, not from either archive. It rechecks both trees,
all replies, the custody and second-counter cases, the selected KATs, cases,
artifacts and classifications without running capsule binaries. The evidence
includes original transaction bytes, public signatures, full worker exchanges
and native executable files. Use `--trace` only for public fixtures.

The independent Python verifier uses `hashlib`, not the upstream generator.
The observer is selected for `aarch64-apple-darwin` with Rust/Cargo 1.98.1,
the recorded Apple SDK and compiler, and the pinned dependency lock. Provision
the toolchain and Cargo registry cache before issuance. The disposable build
uses `--locked --offline`, an isolated Cargo home, explicit target, remapped
workspace and `instrument` (upstream `std`, no signer). Its compiler, flags,
overlay, lock and executable are checked separately from the production
worker and its feature graph. The selected binary hash is platform-specific,
not a cross-platform reproducibility claim. The observer records full calls:
message hashing uses concatenation instead of streaming, and each original
tree/digit output is observed before truncation. Full-input/output multisets
allow different independent call orders. The compiled Lean reconstruction
looks up exact domain/input pairs and checks reached intermediates against
`reconstruct` and `verify`, including all pinned negatives, challenges and
false transaction checks. Only the algorithm comparison deduplicates
transaction checks, by the entire key, message, context and signature tuple.
The native dispatch stream retains every call. Framing rejection consumes
no hash. For later refusals the observer stops at the failed digit predicate
or final comparison; a process failure is never a negative verdict.

The table may contain unused unique entries. Empty domains, missing exact
keys in populated domains, changed personalization/input, malformed entries,
duplicates and truncated outputs are separate controls. Missing lookups
must abort with their specific diagnostic under `LEAN_ABORT_ON_PANIC=1`,
with no response. Restoring the key recovers the positive. Altering the
full final output instead changes the root and verdict. Neither is counted
as a compiled source mutation. The isolated two-bit digit-prefix substitution
uses unchanged hash inputs, rejects a genuine positive at layer zero and
preserves a second positive. It is a coupled reference regression because
the relation and construction share the predicate. Python model variants
remain separate from compiled Lean substitutions. Changing a key root
also changes the message digest and can fail before the final comparison.
The final-comparison model control is not a native late-stage rejection.

The gate normally builds fresh mutation closures. A preserved `mutations/`
directory may be supplied with `--mutation-output` and its independently
selected `--expected-mutation-digest` (`mutation-sha256`). Reuse checks the
selected scripts, sources, Lean compiler/sysroot, module roles, profile,
binary and lock identities, exact witness requests, pristine observations,
mutant responses and preserved controls. It does not confer current evidence
on a changed source, contract, family, or execution result.

### Experimental shielded candidate effects

Import `Zcash.Experimental.NU8` and use `ShieldedState.construct` for the
pure byte consumer or `ShieldedState.submit` for the staged computation.
[`V7State.lean`](../examples/downstream/V7State.lean) demonstrates the two
strengths. A contextual result checks an original V5–V7 block's header
commitments, resolver, public economic stages, owning-parent anchors,
ordered freshness and the three tree constructions. Each proposed slice
preserves unrelated entries and registers only its final root. The root
handoff is not an MMR update. `submit` returns the retained state on both
success and failure. Pre-V5 rows are outside this resolver domain.

The V7-only option checks the original resolved shielded jobs and receipt
coverage after tree construction. It does not check transparent authorization.
Contextual results expose every V5/V6 ordinal as outstanding; requesting the
stronger result with one of those rows returns `oldAuthorization`. The
verifier's meaning, SHA and compression truth are separate premises. A
well-shaped but false final compression can change the proposal: the gate
checks the precise change, not a purported consensus rejection.

`contextual_sources`, `contextual_position`, `contextual_fresh_prefix` and
the map lookups in the example use the constructed candidate. With explicit
parent tree representations, `contextual_trees` recovers the proposed
frontiers and roots over the exact appended streams and their counts.
`authorized_sapling` and `authorized_actions` take construction and checked
authorization of that same candidate. The original signed occurrence fixes
the bundle balance and checked calls without assuming verifier correctness.
Sapling statement meaning requires the adapter premise; Action raw receipt
meaning and representation/verifier meaning remain distinct. The gate builds
the public example first, then audits private dependencies and axioms.

The probe imports an explicitly supplied local cut, not deployment or
ancestry. Use the block request shape below without caller transactions,
plus `authorize` and `retained` as in `tools/v7_state_cases.py`. Retained
words are wire hex; the block context history root is display hex. The
resolver supplies the legacy UTXO projection and the extra PQ and FDLDF
coordinates. Matching local state does not authenticate these extensions,
funding, MMR peaks or an imported history. The resolver's stronger public
amount domain still applies. Synthetic mixed and balance fixtures exercise
state rules, not valid proofs. Full deployment, block acceptance and state
installation remain outside the component; historical NU8 remains unsupported.

#### Request and failure contract

`v7_state_probe TREE NATIVE` reads one UTF-8 batch (maximum 16 MiB), ignoring
empty lines. Each nonempty line gets one ordered JSON response. A refusal has
`error` (short code), `detail` (`category`, `stage`, and applicable `pool`,
`ordinal`, `key`, `key2`, `reason`), `id`, `retained`, `saplingTrace`,
`actionTrace` and `native`. Ordinals and field indices are zero-based. For an
unsupported V7 tag `key` and `key2` are the type and variant. Absent locations
are omitted; the shared Action provider error cannot identify a pool.

| `detail.category` | Interpretation |
|---|---|
| `request` | JSON/envelope, resolver, context, association or ambiguous SHA table |
| `unsupported` | Unsupported version, tag, commitment mode, deployment capability or requested authorization strength |
| `resource` | Component envelope, framing count, message, digest, verifier input or tree work budget |
| `parent` | Malformed retained input, inconsistent local cut, cached frontier, count or root |
| `rule` | Block or payload rule, header comparison, economics, anchor, freshness, field encoding or tree capacity |
| `provider` | Transport, malformed reply, missing SHA answer, association or execution inconsistency |
| `invalid` | Correctly associated, checked negative shielded verification |

The outer cut is capped at 256 KiB of block bytes, 4,096 resolver entries
and a 2,000,000 resolver budget. Association is checked before these limits.
The lower staged block adapter's 2,000,000-byte raw guard, padded-tree
guard and digest input limits are component bounds here, not new NU8
consensus verdicts. The shielded scheduling count restriction (strictly
below 65,536) and 32-level tree capacity are domain rules, not caller budgets.
A verifier representation refusal is not a checked cryptographic negative.

A JSON parse error or duplicate outer field yields `id: null`, as does a
missing or non-string outer ID. Otherwise the response uses that ID, never
a conflicting resolver ID. Decoder refusals have `retained: null`, no job
and empty observations. Decoded attempts allocate a fresh tree job, echo
the same imported parent and report only completed exchanges. Neither
response installs anything. A failed submission retires both provider
sessions; the per-exchange watchdog is joined before another request.
Unusable configuration, overlong or non-UTF-8 batches, exhausted job
identities, unexpected IO exceptions, failed cleanup or broken output
terminate the process. Do not treat partial output as a completed batch.
These IO properties are exercised separately from `submit_preserves`.

Use a fresh external `$RUN`, a verified `vendor/zebra`, a separate matching
`$ZEBRA` checkout and an independently selected `$CONTRACT`. The public
factory transcript supplies effects and signed bytes, not verdicts. Its
request keys include the ordered messages. The gate reruns the unmodified
native verifier, rebuilds private proof and mutation closures independently,
and compares every request and result with the original-field reader and
interval-tree model. The latter shares native compression only. Provider
faults target the last Ironwood round between two native three-pool positives.
The gate records fresh provider sessions after transport failures. The
`boundary.stdin` batch interleaves authorized Orchard requests with individual
failures, including matching versus foreign budgets. The reader re-derives
the exact stream and checks all fields, including subsequent tree job IDs.
Use the `.tar.xz` suffix for this capsule and include the complete module
artifacts and elaborated environment.
```sh
(cd lean && lake build v7_state_probe +Tests.V7StateDependencies)
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference
cargo build --locked --offline --release --manifest-path crates/shielded-native/Cargo.toml
ZPOON_QUALIFICATION_JOBS=2 python3 -B tools/qualification.py --root "$PWD" \
  --output "$RUN/gate" v7-shielded-state --expected-contract-digest "$CONTRACT" \
  --probe "$PWD/lean/.lake/build/bin/v7_state_probe" \
  --tree "$PWD/crates/offline-native/target/release/historical-canopy-reference" \
  --native "$PWD/crates/shielded-native/target/release/shielded-native" \
  --fixtures fixtures/v7-shielded-state/factory.jsonl
python3 -B tools/v7_state_review.py export --root "$PWD" --output "$RUN/gate" \
  --revision "$(git rev-parse HEAD)" --vendor "$ZEBRA" --archive "$RUN/state.tar.xz" \
  --descriptor "$RUN/state.json"
```

With the separately recorded descriptor SHA-256, use the matching trusted
reader, not executable code from the archive. Reconsumption checks source
and module inventories, the elaborated export, case identities, original
bytes, ordered primitive calls and mutations. It does not execute archived
programs, prove the builder honest or independently prove primitive results.
Keep the archive, `state.json`, export receipt, separately pinned reader and
both reader outputs together. Use Python 3.11 or later from the selected reader
root. Set `RUN` to the relocated delivery and `ZEBRA` to a separate checkout.
The single archived vector is not the dependency. To provision a fresh tree:

```sh
git clone --no-checkout https://github.com/ZcashFoundation/zebra.git "$ZEBRA"
git -C "$ZEBRA" checkout --detach 534549fe6b4c851b4785515fd03380cbea9e1a23
```

Both commands below recompute the full file inventory against the reader's
`requirements/vendor-zebra.json`. Use the descriptor digest from the separate
selection record, not a digest inferred from the received archive.

```sh
python3 -B tools/v7_state_review.py verify --vendor "$ZEBRA" \
  --archive "$RUN/state.tar.xz" --descriptor "$RUN/state.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256" > relocated.json
python3 -B tests/v7_state_review_controls.py --vendor "$ZEBRA" \
  --archive "$RUN/state.tar.xz" --descriptor "$RUN/state.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256" > controls.json
```

### Experimental V1–V7 block construction

Import `Zcash.Experimental.NU8` and use `Zcash.Experimental.NU8.Block`.
`Wire.decodePrefix` returns the next original cursor. `Wire.decodeExact`
requires the entire bounded interval. Both accept the empty grammar and
opaque V7 envelope entries; neither decides era eligibility. An unflagged
version 7 uses the historical effective-V2 layout, not the flagged V7 pair.

`decodeExact` preflights the entire nonempty inventory, including old DTO
admission, V7 typed payloads and message limits. It returns the original
views, absolute spans, ordered typed rows, raw SHA fingerprint, SHA256d
header identity and both trees. The transaction tree retains the historical
tail-mutation observation, distinct from duplicate IDs. Authorization uses
actual pre-V5 `ff` leaves and zero padding. `decode_source` and
`authorization_change` do not assume hash injectivity. The latter requires
aligned effects (all bytes for pre-V5), not equal spans or unchanged lengths.

`check` separately compares the parent, externally selected nonzero epoch
for V5–V7, Merkle root and history/authorization commitment. Supply the
**retained** history root before append or reset. Its authenticity and the
selected deployment, cut and commitment mode are obligations of the caller.
Other header modes are not checked as history/authorization. Only a
successful comparison enables the probe's resolver handoff. It derives
`.all` transactions from the rows; supplied transactions are refused.
V1–V4 construction remains available, but those rows cannot enter the
resolver. [Consumer proofs](../examples/downstream/V7Block.lean)
join V7 legacy execution and V7-only finished shielded answers to original
occurrences. See the [shared interface](block-authorization/README.md).
They do not authorize PQ spends, authenticate funding or parent coins, or
install a proposal. A constructed block can have invalid signatures.

`v7_block_probe PROFILE pure|staged|local` reads JSON lines. Supply `id`,
`job`, `sourceHex`, `start`, `limit`, `countBudget`, `budget` and `shaRows`
(raw input/digest hex pairs for the finite SHA interpretation). Use
`framingOnly` and optionally `prefix` for wire observations. The optional
`context` contains `cut`, `epoch`, `history` (display order) and `mode`
(`historyAuthorization` or `other`); `resolver` takes the typed-coin
request without `transactions`. See `tools/v7_block_cases.py` and
`tools/v7_block_reference.py` for executable examples and SHA inputs.

The outer ID, job, budget and contextual epoch must match the nested
request. A foreign request or supplied `transactions` stops the JSONL
process with exit 1 and a diagnostic, not a block response. The gate runs
each alone on each route and compares both output streams. A different
decoded parent cut after a successful header check instead returns a
resolver context error and the unchanged parent. A count that cannot fit
the remaining bytes fails before the count budget; exact consumption
precedes the empty-computation check. Only framing can return a prefix.

After header success and request decoding the probe distinguishes:

1. **Resolver request.** Check aggregate limits and the cut, then inspect
   each original interval in order: capability, ordinal, exact frame,
   TxID and (for V7) authorization root. Stop at the first failure and
   return the original parent. A V5/V6 frame one byte over budget fails
   at that ordinal, even before a later unsupported row. This is not a
   no-exchange preflight failure. The ordinary route reports `unsupported:i`;
   the interpreted route renders the full resolver error.
2. **Authorization and preparation.** Only after inspection check the draft
   epoch, resolve coins, sign and account. A signing `budget` refusal is not
   a frame error. With `interpreted`, `prepare` propagates these failures
   and requires V7 signing rows (`notV7`) before reading evidence. The
   schedule binds the original fields, spans, roles and signing messages
   in transaction and pool order. It does not decode points or fold keys.
3. **Evidence decoding.** Check cardinality first, then each exact request
   echo and its reply in order. A worker `rejected` reply with a reason
   stops here with `representation`. Decode all keys, calls and Boolean
   observations before checking represented inputs. Preparation and
   decoding failures stop the process with a diagnostic and no response.
   Each is qualified in isolation.
4. **Completion.** `finish` first checks the schedule and represented call
   inputs (`association` on mismatch), then the supplied truth bits
   (`invalid` if any is false, otherwise `covered`). The report retains
   the actual decoded answers, including the position of each false bit.

For Orchard and Ironwood, `checkAction` checks the original public inputs,
point coordinates, flags, proof and ordered signatures. The binding call
must use the separately returned `derived` key. A coherent substitution
of both keys can therefore be `covered` (or `invalid` with a false receipt)
even though the key differs from the native commitment fold. An Action
ephemeral key is echoed but is not a proof column: an identity EPK fails
the separate source-representation premise, not this association check.
A noncanonical nullifier fails the check itself. In contrast, `checkSapling`
admits the original spend and output points, including output EPKs, and
recomputes the binding key. A coherent wrong key still fails association.

The qualification records these interpreted outcomes separately from
comparison with the mathematical input reference. Neither an exact echo
nor `covered` establishes `ActionRepresentation`, receipt meaning or
verifier meaning. The genuine authorization gate retains those obligations.

The optional `interpreted` array carries complete ordered shielded job
echoes, derived keys and calls for the selected V7 examples. The Orchard
payloads in `resolver-shielded-finish` repeat proof and signature bytes at
different positions. The truth bits are interpreted, **not** native proof
or signature verification. A separate single-job case preserves a positive
when a coupled change to `finish` and `Covered` accepts only a prefix of
the required jobs. The independent consumer requires the complete schedule.

`Staged.decode_success` assumes truth only for successfully checked batches
on this job's channels. Association alone does not imply truth.
`Staged.local_success` discharges BLAKE with the Lean implementation;
SHA is still interpreted. The probe's staged provider uses local BLAKE
with transport controls, not a separately verified native implementation.
The staged V7 primitive controls alter the occurrence and role index;
authorization-parent controls alter cardinality, width, order and stage.
An echoed false combined digest is a truthfulness challenge detected by
independent recomputation, not a transport failure. The no-call audit
counts both SHA and BLAKE exchanges with a live positive neighbor.
Resolver cut and same-width source mutations act after header success.
The capability-first mutation selects a later unsupported row instead of
the earlier over-budget V5 frame; the exact-budget V5 case must still pass.


Run with a fresh external `$RUN`, an independently selected `$CONTRACT`
and the pinned external `$ZEBRA` checkout. The gate uses the existing
offline native observer, not a new V7 production oracle.
Set `ZPOON_QUALIFICATION_JOBS=2` to build the isolated proof and mutation
closures concurrently. The default is serial.

```sh
(cd lean && lake build v7_block_probe mixed_block_commitments_probe \
  historical_nu8_raw_probe +Tests.V7BlockDependencies)
cargo build --locked --release -p zebra-oracle --bin sha256-batch --bin blake2b256-batch
cargo build --locked --release --manifest-path crates/offline-native/Cargo.toml \
  --no-default-features --bin mixed-block-zebra-observe
cp crates/offline-native/target/release/mixed-block-zebra-observe target/release/
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/gate" v7-block \
  --probe "$PWD/lean/.lake/build/bin/v7_block_probe" \
  --native "$PWD/target/release/mixed-block-zebra-observe" \
  --expected-contract-digest "$CONTRACT"
python3 -B tools/v7_block_review.py export --root "$PWD" --output "$RUN/gate" \
  --vendor "$ZEBRA" --revision "$(git rev-parse HEAD)" \
  --archive "$RUN/block.tar.gz" --descriptor "$RUN/block.json" > "$RUN/trusted-export.json"
python3 -B tools/v7_block_review.py verify --vendor "$ZEBRA" \
  --archive "$RUN/block.tar.gz" --descriptor "$RUN/block.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256"
```

Deliver `block.tar.gz`, the separate `block.json` **and** the export
command's JSON stdout (`trusted-export.json`) together. Keep the two JSON
files outside the tarball. For repeat deliveries, prefix all three filenames
with the same revision and pass the renamed files to `verify`. Communicate
`descriptorSha256`, source revision and selected contract through a trusted
channel. Obtain `$DESCRIPTOR_SHA256` from that channel,
not by hashing a received descriptor. Use a matching
trusted reader checkout and the complete external Zebra tree pinned in
`requirements/vendor-zebra.json` (revision `534549fe6b4c851b4785515fd03380cbea9e1a23`,
1,642 files, content SHA-256 `54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c`).
The capsule contains the selected vector, not that checkout. Detached verification checks the selected
source, compiler and executable identities, retained module companions,
mutation observations and receipt without running delivered binaries.
Pinned Zebra comparisons cover only its supported old-format overlap.
Nothing here lifts `unsupportedNu8`.

The full reader materializes the complete elaborated environment (about
500 MiB of JSON before parsing) alongside the contract and indexes. A
4 GiB memory limit exhausted memory during review. Allow at least 8 GiB
of available memory for one reader and more for concurrent runs; this is
a provisioning recommendation, not a measured minimum. An out-of-memory
exit is an incomplete verification. Checking only the principal claims
and module headers cannot issue a full receipt.

### Experimental V7 legacy authorization

`v7_legacy_probe` takes the same original JSONL requests as
[typed coin resolution](#experimental-typed-coin-resolution). Supply the draft
branch `0x42e13092` (decimal `1122054290`) as the epoch and in each V7 header.
The cut must select the configured draft. Signing filters are ignored: every
site must support variant zero and every original V7 legacy input has a record,
even a zero-event input. The output is a `conditional-legacy` proposal and
ordered coverage, **not** a transaction verdict.

`Legacy.check` distinguishes source refusal, association, replay mismatch
and checked Script failure. Success requires exact ordered equality with **all**
prepared jobs and successful replay. A Script refusal carries only `attempts`:
the successful prefix and one final failed record. The final record gives the
original occurrence, local index and VM reason. No later input is run. A wrong
scope, missing job on success, wrong job or record after failure is an
association error. A malformed event sequence is `replay` with the mismatch
reason. The first reached error wins. A driver report inconsistent with a
completed replay is `driver`, never a Script verdict.

Source and request limits precede collection. Provider or transport failure
during collection, or exhaustion of the observation or response budget, cannot
certify a Script refusal. The probe stops on backend protocol faults; start a
fresh process and backend. A checked rejection allows a fresh request in the
same process. Retry from the original parent in either case: no failed call
returns a proposal, coverage or resumable continuation.

Resolution, metadata and digest limits precede execution. After stack layout,
all nonempty signature operands must end in `01` before key search. This
includes skipped signatures, not the extra multisig element, unused pushes
or inactive branches. Encoding checks still apply only to reached candidates.
A compound suffix/DER violation reports `hashType` first by component choice.
The byte is not hashed as a mode. P2SH uses the outer spent script in the
message. CLTV is input-local; global finality is not checked.

[Downstream use](../examples/downstream/V7Legacy.lean) separates exact
execution from primitive truth. `rejected_input` recovers the resolved row
and failing input directly from a checked rejection. `rejected_verification`
uses event-level truth to identify the Boolean and the continuation to that
failure. `OriginalJob.operands` covers successful layouts within
`VM.EvaluationSigning`, not arbitrary failing prefixes. The pure parent
equality does not prove process recovery. The native process supplies individual
hashes and secp256k1 answers (including high-S normalization). Lean computes
the messages and replays the responses. There is no full V7 native oracle.
PQ coins are committed, not executed. Shielded verification, ancestry,
funding authenticity, complete block contents and resource limits, deployment
and state installation remain outside the certificate.

From this checkout use a fresh external `$RUN`, a separate matching `$ZEBRA`
tree and the independently selected contract digest. Use the provisioned
`$INPUTS` from the historical Script gate. The prebuild below is convenient;
the authorization gate independently compiles the library, proof and audit
imports from source with the pinned compiler. It checks the public downstream
consumer and compares a fresh private environment export against `$CONTRACT`.
The library loads in contract order before the audit so that Lean assigns
shared equation lemmas to the same owners. The gate rejects stale proof
sources and missing, modified or extra live artifacts.

```sh
(cd lean && lake build v7_legacy_probe v7_legacy_outcomes +Zcash.Experimental.NU8 \
  typed_coin_probe v7_digest_probe script_vm_probe historical_worker mixed_block_commitments_probe)
cargo build --locked --offline --release -p zebra-oracle --bin sha256-batch --bin blake2b256-batch
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference --bin script-vm-observe
PROBE="$PWD/lean/.lake/build/bin/v7_legacy_probe"
NATIVE="$PWD/crates/offline-native/target/release/historical-canopy-reference"
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/gate" v7-legacy \
  --probe "$PROBE" --native "$NATIVE" --expected-contract-digest "$CONTRACT"
preserve() {
  python3 -B tools/v7_legacy_preservation.py "$@" --probe "$PROBE" --native "$NATIVE" \
    --vendor "$ZEBRA" --contract "$CONTRACT"
}
preserve checks --output "$RUN/checks"
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/coins" typed-coins \
  --probe "$PWD/lean/.lake/build/bin/typed_coin_probe" --expected-contract-digest "$CONTRACT"
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/digests" v7-digests \
  --probe "$PWD/lean/.lake/build/bin/v7_digest_probe" --expected-contract-digest "$CONTRACT"
CARGO_TARGET_DIR="$RUN/cargo/target" preserve script --output "$RUN/script-run" \
  --inputs "$INPUTS" --native-dir "$(dirname "$NATIVE")" \
  --sha-backend "$PWD/target/release/sha256-batch" --blake-backend "$PWD/target/release/blake2b256-batch"
preserve create --output "$RUN/preservation" --checks "$RUN/checks" \
  --coins "$RUN/coins" --digests "$RUN/digests" --script-run "$RUN/script-run"
python3 -B tools/v7_legacy_review.py export --root "$PWD" --output "$RUN/gate" \
  --probe "$PROBE" --native "$NATIVE" --vendor "$ZEBRA" --revision "$(git rev-parse HEAD)" \
  --preservation "$RUN/preservation" --archive "$RUN/legacy.tar.gz" --descriptor "$RUN/descriptor.json"
```

Keep the original descriptor and communicate its SHA-256 separately. From a
trusted matching reader checkout, without executing the archived binaries:

```sh
python3 -B tools/v7_legacy_review.py verify --vendor "$ZEBRA" \
  --archive "$RUN/legacy.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256"
python3 -B tests/v7_legacy_review_controls.py --vendor "$ZEBRA" \
  --archive "$RUN/legacy.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256"
```

The descriptor binds the preservation index, including its impact matrix,
standard checks, compiled historical Script capsule, typed-coin and digest
evidence and complete-validator cutoffs. Detached verification checks these
observations and the five files per proof module; it does not rerun Lean
or native code. The gate compares complete responses and primitive exchanges
with the independent reference. Mutation witnesses compare compiled and fresh
baselines with interpreted mutants after rebuilding the affected modules.
The coupled experiment deliberately weakens the operand relation and its
provenance conclusion together; its local refinement is not a proof of the
original rule.

### Experimental typed coin resolution

`Zcash.Experimental.NU8.Coins.submit` takes a retained parent and an ordered
list of bounded original transactions. It returns the unchanged parent and
either an error or a conditional proposal. The [example](../examples/downstream/TypedCoins.lean)
obtains both a gross transfer and signing messages for the same occurrence.
The earlier `Fees.submit` remains restricted: its previous outputs are
parent-only and it does not accept a transparent V7 transfer.

One map keyed by wire-order TxID and uint32 index holds legacy scripts or
PQ format, scheme and commitment. The immutable parent ID set is checked
even after a spend. Each transaction consumes legacy then PQ inputs and
only then makes its outputs available. Every encoded legacy output advances
the index and contributes value, even if its script starts with `6a` or
exceeds 10,000 bytes. PQ indices start after **all** legacy outputs.
A PQ commitment is not a script. Only format 0, scheme 1 is supported.
The configured overlay activates PQ with NU8, not at a public height. It
inherits maturity 100 and permits unshielded older-format coinbase spends;
a V7 spend of any coinbase coin must have no transparent outputs.

`version` preserves the raw lower 31 bits. Before the selected Overwinter
height an unflagged legacy raw 7 uses the effective V2 format, **not** V7.
See the [historical rule](../atlas/source/zcash-zips-source/protocol/protocol.tex#L14240-L14253).
Only legacy coins can use that exception. A raw 7 from Overwinter up to
NU8 is refused, including when untouched. At NU8 either supported payload
is possible. Plausible metadata is not evidence that a creator was mined.

`load_legacy` constructs the exact import from a consistent historical map,
money and representation bounds, non-null prior keys and selected source
formats and creation slots. `load_certified` derives those creator facts
from the genesis-derived byte-certified prefix at the same profile, tip
and height. It requires the canonical `legacyEntries`, representability
and non-null keys. Neither theorem assumes successful loading or submission.
The raw-7 executable witness checks an original interval, SHA256d, projection,
historical insertion, embedding and load; it does not certify a chain.

Signing extends the original V7 roots with the resolved amounts and
conditions. Even a shielded signer commits to this vector. A `demand`
signature operand is supplied, not a VM execution trace. A V7 transparent
delta is inputs minus outputs; the physical ledger change has the opposite
sign. V7 checks individual amounts and sums exact physical flows even
when either total exceeds MAX_MONEY. Legacy V5/V6 checked sums remain.
The live inventory is not a pool-balance certificate. The fee, removal and reserve
rules retain the [monetary limitations](nu8-source-inventory.md).

The JSONL probe uses decimal strings for cut fields, amounts, ordinals,
indices and budgets; signing-site selectors retain the digest API's JSON
integer fields. Use lowercase wire hex. Supply `entries` as key and coin
pairs, `transactions` as ordered `ordinal`, `source` (`bytes`, `start`,
`limit`) and `selection` objects (`null` selects all), and one `context`,
`balances`, `reserve`, `funding`, `epoch`, `job` and `budget`. See
[the case generator](../tools/typed_coin_cases.py) for complete examples.
A batch is limited to 16 MiB. Per request the inspector supports 4,096
parent entries, 256 transactions, 256 KiB of selected source, a budget up
to 2,000,000 and a 16 MiB proposal. Transport and resource failures are
operational, not consensus verdicts.

Run from the checkout with a fresh external `RUN` directory, a reviewed
contract digest and the Lean version in `lean/lean-toolchain`. Use Python
3.11+ and `python3 -B tools/zpoon.py vendor zebra` to provision the producer.
For export and verification `ZEBRA` must be a **separate** checkout of
`https://github.com/ZcashFoundation/zebra.git` at
`534549fe6b4c851b4785515fd03380cbea9e1a23`, or a copy of that provisioned
tree outside the producer checkout. The verifier hashes names, file bytes
and symlink targets against the [pin](../requirements/vendor-zebra.json)
(`54298fbdcc7923954d28ff78a3d29dfbd85c8b365d090d7c5285997c5490b44c`).

```sh
PROBE=lean/.lake/build/bin/typed_coin_probe
(cd lean && lake build typed_coin_probe +Zcash.Experimental.NU8)
(cd examples/downstream && lake build +TypedCoins)
python3 -B tests/typed_coin_reference_controls.py
python3 -B tools/qualification.py --root . --output "$RUN/gate" typed-coins \
  --probe "$PROBE" --expected-contract-digest "$REVIEWED_CONTRACT"
python3 -B tools/typed_coin_review.py export --root . --output "$RUN/gate" \
  --probe "$PROBE" --vendor "$ZEBRA" --revision "$(git rev-parse HEAD)" \
  --archive "$RUN/coins.tar.gz" --descriptor "$RUN/descriptor.json"
```

Retain the printed descriptor digest separately as `DESCRIPTOR_SHA256`.
Send **both** files and authenticate the digest independently. Run the
following with Python 3.11+ from a trusted checkout of the exact producing
revision, not from the archive. This consumes evidence as data; it neither
requires Lean nor executes the archived platform-specific probe:

```sh
python3 -B tools/typed_coin_review.py verify --vendor "$ZEBRA" \
  --archive "$RUN/coins.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256"
python3 -B tests/typed_coin_review_controls.py --vendor "$ZEBRA" \
  --archive "$RUN/coins.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$DESCRIPTOR_SHA256"
```

The gate compares complete results with independent byte, finite-map,
digest and accounting readers. The [retained native overlap](../fixtures/typed-coins/legacy.json)
pins a configured NU6.3 fork projection and six input observations. Those
unchanged V5/V6 source intervals, IDs, spent outputs and transfers are
comparable because neither their formats nor the previous-output bytes
depend on the replacement prefix. The V4 outputs are imported as supplied
coins. This is not a new native run, V7 oracle, authorization result or
evidence of ancestry at the experimental cut. `submit_certified` instead
requires an actual certified historical state and exact table agreement.

The `policy` lane runs the resolver before settlement, selecting both
legacy shielding flags in Lean only. It tests V5–V7 at and just below
maturity, with and without transparent outputs. The probe profile is fixed.
The compiled probe supplies mutation baselines; executable mutants run
via Lean `--run` in isolated overlays. The source-only policy experiment
expects a refinement failure, not a mutant execution. Restoring the raw-7
mistake jointly in the predicate and loader still passes local inventory
refinement but loses valid spent and retained proposals. A reference-only
regression is checked separately. For null and kind omissions only the
rejection stage changes on the diagnostic inputs. Repeated consumption and
duplicate identity also have separate balanced witnesses where a forbidden
proposal escapes. These distinctions imply no general diagnostic ordering.
External funding, authentic balances, block framing, remaining policy,
global budgets and cryptographic verification remain separate obligations.

### Experimental V7 shielded authorization

`Zcash.Experimental.NU8.Authorization.Shielded.prepare` takes the same
configured profile and original typed request as the coin resolver. It
forces all signing sites, checks the selected NU8 branch, and refuses a
non-V7 row rather than silently counting it as authorized. `finish` checks
the entire ordered reply against those jobs. A successful result covers
only shielded authorizations, not legacy Script or PQ inputs. No state is
installed. The complete validator still refuses NU8.

Use the Rust and Lean toolchains in `rust-toolchain.toml` and
`lean/lean-toolchain`, Python 3.11 or later and POSIX pipes. Provision
`cargo fetch --locked --manifest-path crates/shielded-native/Cargo.toml`
once with network access or copy an equivalent Cargo cache. Keep the
crate-local target directory. The lock selects the six `wagyu-zcash-parameters`
chunks (no external parameter directory), Sapling Groth16 keys and Orchard
circuit constructor. `campaign.json` records key and parameter identities.
The offline gate checks these dependencies against the offline-native lock.
Use the supplied Zebra source, a separately reviewed contract digest and a
fresh output directory outside this checkout:

```sh
(cd lean && lake build v7_authorization_probe +Tests.V7AuthorizationDependencies)
(cd examples/downstream && lake update)
python3 -B tools/qualification.py --root . --output "$OUT" \
  v7-shielded-authorization --probe lean/.lake/build/bin/v7_authorization_probe \
  --expected-contract-digest "$CONTRACT"
```

The gate builds a feature-only fixture factory, then the production worker
without signing support. To run just the component after the build:

```sh
(cd lean && .lake/build/bin/v7_authorization_probe \
  ../crates/shielded-native/target/release/shielded-native) \
  < "$OUT/requests.jsonl"
```

Each line uses the typed-coin input format. The response includes either
`v7-shielded-only`, the proposal and native observations, or the unchanged
parent and an error. `invalid` means an associated verifier returned false.
`representation` denotes rejected field or proof encodings. `provider`
includes failed or malformed worker exchanges and mismatched evidence.
These are not interchangeable. The executable path selects a trusted local
worker; the protocol does not authenticate a remote verifier.
The local supervisor limits requests to 32 MiB and drains stdout (64 MiB)
and stderr (1 MiB) concurrently. Overflow and the 60-second timeout end
that exchange without retaining a partial result. The next request starts
with its own supplied parent.

Sapling uses the pinned Spend and Output Groth16 keys and RedJubjub.
Orchard and Ironwood each use a post-NU6.3 aggregate proof. Each Action
uses RedPallas SpendAuth (authorization base); the binding site uses
RedPallas Binding (value-commitment randomness base). The role selects the
operation even if the key, message and signature bytes are identical.
Only Binding verification is a premise of binding opening extraction.
See the pinned protocol at lines 11350–11356, 11381–11392 and 20903–20907.
No two signatures share a message by construction policy: the local index
is two little-endian bytes and the binding context is empty. The gate
compares original bytes, public rows, keys, messages and per-call outcomes
with independent readers, and instruments the pinned Halo2 call separately.
The 65535/65536 check exercises the Lean context encoders only. Index
65535 fits LE16, but the strict count bound in `protocol.tex:14088–14090`
means the largest local index is 65534. ZIP 248's replacement pool balance
rule and ZIP 2006 require nonnegative Orchard balance from NU6.3. Negative
Orchard is therefore a policy refusal, not failed cryptography. Separate
controls change a permitted output flag and re-sign every site while
retaining the old aggregate proof. Zebra is not a V7 transaction oracle.

`claims.json` contains the elaborated statements and their premises.
The public transfer theorem uses the same signed delta as the plan.
Hidden-value equations additionally need faithful adapters and verifier
meanings, associated extracted openings and bounded lifting. Verification
uses the encoded anchor, not evidence that it is eligible in history.
Parent authenticity, global nullifier checks, coinbase recovery and
remaining admission rules are separate.

A review delivery requires **both** the pristine source and the evidence.
Use the exact clean producing Git revision. In an external `$REPORTS`
directory retain `HANDOFF.md` (Proved, Executed, Adversarially challenged,
Conditional and deferred), `statements.txt`, `pure.log`, `consumers.log`,
`checks.json` (argv and exit status by check), and the complete gate outputs
`catalog-integrity/`, `lean-integrity/`, `v7-digests/` and `typed-coins/`.
Use fresh external archive names. Authenticate the printed evidence manifest
SHA-256 independently; it also pins the source archive and its manifest.

```sh
python3 -B tools/v7_authorization_review.py export --revision "$REVISION" \
  --gate "$OUT" --reports "$REPORTS" --archive "$ARCHIVE" --source-archive "$SOURCE"
python3 -B tools/v7_authorization_review.py verify --archive "$ARCHIVE" \
  --source-archive "$SOURCE" --manifest-sha256 "$DIGEST" --extract-source "$FRESH"
python3 -B tests/v7_authorization_review_controls.py --archive "$ARCHIVE" \
  --source-archive "$SOURCE" --manifest-sha256 "$DIGEST"
```

Run the reader from trusted matching `tools/` sources, not from an unreviewed
archive. No compiler, repository metadata or Cargo cache is needed to read the
pair. Verification reconstructs the Git tree from modes and blob IDs, restores
only known Zebra links and recomputes `observations.canonical_hash` of
`typed_coin_review.sources(root, root / 'vendor/zebra')`. The source manifest
separately covers all tracked files, pinned Zebra bytes, and the generated
relative downstream manifest. No build products are inputs to this hash.
`--extract-source` publishes the checked tree to a new directory. The reader
rebuilds predictions from the fixture transcript and checked control pins;
it does not execute archived code or re-run cryptography. To execute again,
use the build and gate commands above from that tree.

Each receipt entry points to `cases/<id>.json`. Its one-based line references
select the original, expected and observed records, and its campaign digest
selects runtime and source identities. The SDK matrix indices are zero-based.
`lean-mutations/redpallas-scheme-separation/` records a model-only test:
the coupled collapse must still build the Action proofs, then fail at the
fixed consumer's role-specific goals while preserving its SpendAuth control.
The separate native `*-action-as-binding` and `*-binding-as-spendauth`
experiments change only the selected typed verifier. They require the
original proof and every other signature to pass, and preserve the other pool.

Model, comparator, receipt, operational, instrumented and mutation controls
are distinct; their sum is not a count of native cryptographic executions.

### Experimental V7 transaction digests

Import `Zcash.Experimental.NU8` and use `Zcash.Transaction.Digest.V7.concrete`
on a `Query`. The [downstream example](../examples/downstream/V7Digests.lean)
selects legacy, PQ, Sapling and both Action pools and checks a separate
shielded-only transaction. Its records and spent outputs are synthetic.
**Construction is not admission.** An occurrence is a transport tag, not
a location proved from a block. Matching an outpoint does not authenticate
the spent value or spending condition, or show availability or maturity.

The [pinned ZIP 248 equations](../atlas/source/zcash-zips-source/zips/zip-0248.rst#L1236-L1612)
use the raw four-word header, every canonical delta entry (including
unregistered delta-only keys), and the ordered, tagged effect and auth maps.
Only variant-zero effect types 0 through 4 and corresponding authorizations
except type 1 have body algorithms. An unsupported body key is returned,
not hashed as opaque bytes. The base projections still require paired
records, canonical metadata framing and the selected shielded count, proof
length and flag rules. A known projected delta needs its effect. Raw
coinbase decoding retains all deposits, counts and signal data separately
from economic `Shape`. No balancing or registry decision follows.
`branch = none` uses the encoded word, including zero. `some epoch`
additionally requires a nonzero matching word; the caller must select that
epoch independently. Neither operation activates an upgrade.

`roots` needs no coins. Signing requires both ordered lists at this
occurrence, even for binding signatures. Legacy entries supply the original
outer script, PQ entries the format, scheme and 32 commitment bytes.
Amounts must fit signed LE64, not necessarily the consensus money range.
`one` selects a source site by its bundle key, role and kind-local index;
`all` fails as a unit if any site cannot sign. The entire metadata must be
`00`. Raw auth still commits unknown, structurally permitted metadata.
`demand` additionally checks the suffix of a supplied nonempty legacy
signature (`01`); it neither discovers VM trials nor commits that suffix.

The JSON probe distinguishes **wire conversion** from **coin association**.
Its qualification inputs use integer tokens for integers, not Booleans,
strings or decimal fractions such as `9.0`. Coin occurrence is a natural,
outpoint index a uint32, and PQ format and scheme are bytes. Hashes and PQ
commitments are exactly 32 bytes. Hex is lowercase, even-length and contains
no whitespace; the empty legacy script is valid. Both coin lists must be
arrays. After conversion, ordered outpoints, occurrence and signed LE64
range are checked against the decoded transaction and query.

- `all`, `one` and `demand` convert supplied coins before evaluating the
  query. A malformed coin returns `coins` even with insufficient budget,
  an unsupported bundle or a wrong branch. A well-formed but unassociated
  coin or an out-of-range integer fails **after** source and branch checks.
- `transparent-index` decodes the source and checks the branch **before**
  conversion. `roots` ignores coins entirely, including an absent field.
- On a signing request a present but malformed `coins` argument gives a
  typed `coins` error. A missing argument, malformed top-level source hex,
  malformed demand signature hex or unknown operation with valid arguments
  aborts the input batch instead. The gate runs protocol controls in
  separate processes and checks exact input, exit status, empty stdout and
  diagnostic in `protocol-errors.json`. These are not digest observations
  or provider `transport` refusals.

The public source decoder checks the remaining length against the budget
**before** checking the envelope. For a 19-byte source with start 0 and
limit 20, budget 0 gives `budget`; adequate capacity gives `envelope`.
With the correct limit and budget 0 it still gives `budget`. These are
component errors, not consensus judgments.

The `index` probe checks LE16 representability only. `transparent-index`
first decodes the original component and checks both supplied lists. It
then repeats the first input, authorization record and matching coin of
the requested kind. Like `construct` on a single signing site, it uses
`select` and the indexed legacy or PQ context constructor. With 65,537
entries, local index 65,535 ends in `ff ff` and 65,536 returns `overflow`;
with one fewer entry the latter returns `site`. Widening either guard
exposes `00 00` truncation. These synthetic arrays test representation,
not transaction validity. Both `index` and `transparent-index` return
before the probe reads `route` or `fault`. Neither constructs a hash plan
or invokes a provider. Their challenges preserve the ordinary response and
record `not-applied` with **null batch and cardinality**, not a checked
rejection or an empty signing batch.

`construct_iff` relates the exact bounded cursor, selection, supplied coins
and capacity to the independent message trees and actual results.
`Computation.resolved` needs equality to both ordered resolver lists.
`Computation.authorization_change` fixes effect fields, located inputs,
coins and selected site metadata. A change to associated spent data changes
a child preimage, not provably its hash. The checked exchange binds V7,
job, occurrence, role, signing request, personalization, input and width.
Every child precedes its parent; final signing requests form one batch.

`Staged.TruthfulOnSuccess` requires that **every returned batch** has
the declared primitive meaning, not that any batch must be returned.
Given this premise and actual checked success, `runPlan_success_sound`
recovers budget fit and the complete direct result. `construct_checked_sound`
recovers `Computation` for the same query and output. This is one-way:
completeness needs availability for the required schedule. The checked
cases of `construct_iff` and `Ready.constructs` use the stronger sufficient
condition of truthful availability on *every* batch. The downstream
consumer rejects the empty batch while completing roots and signing on
nonempty batches; a separate provider refuses the required header and
returns `transport`. No failure-prefix execution claim follows.

`concrete_iff` uses the local Lean BLAKE2b-256 refinement instead. Raw hashes use wire
order. Neither security against collisions nor V7 authorization, funding,
block construction or state installation is established. The transparent
fee guard and complete NU8 refusal remain in force.

Use a fresh external directory, a provisioned Zebra checkout, the reviewed
contract digest and the reviewed revision. The source checkout needs both
Lake manifests; build the opt-in example before sealing.

```sh
RUN=$(mktemp -d)
PROBE=lean/.lake/build/bin/v7_digest_probe
(cd lean && lake build v7_digest_probe +Zcash.Experimental.NU8)
(cd examples/downstream && lake build +V7Digests)
python3 -B tests/v7_digest_reference_controls.py
python3 -B tools/qualification.py --root . --output "$RUN/gate" v7-digests \
  --probe "$PROBE" --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256"
python3 -B tests/v7_digest_mutation_controls.py "$RUN/gate"
python3 -B tests/v7_digest_runner_controls.py "$RUN/gate"
"$PROBE" < "$RUN/gate/requests.jsonl"
```

The [case generator](../tools/v7_digest_cases.py) is frozen by the
[controls](../fixtures/v7-digests/controls.json), including the ZIP's
empty PQ spent literal. The [Python reference](../tools/v7_digest_reference.py)
reuses the independent envelope, transparent and shielded readers, not Lean
builders or the probe. It compares all messages, personalizations, hashes,
site identities, contexts, reconstructed bytes and typed errors. No native
V7 implementation comparison is claimed. The pure probe directly applies
the Lean hash; staged challenges perturb actual checked replies; concrete
uses the unmodified in-process exchange. The runner also records scoped
V5/V6 preservation, declaration and import checks, isolated behavioral
mutations, the source-only refinement failure and the coupled change that
passes refinement but disagrees with the unchanged reference.

The independent reader derives each challenged batch from the unmodified
request. The receipt records the target, cardinality and classification:
`not-applied` for preflight refusal, no signing batch or an empty batch;
`unchanged` for singleton reversal; `rejected` only for an effective
perturbation with the intended error. Neither an identity permutation nor
a missing target counts as a rejection. Mutation evidence uses ordered,
type-preserving JSON comparisons for both the witness and the unaffected
control, including trace identities, commands and exit codes. Duplicate
keys and non-finite numbers are rejected. The runner and transfer controls
repair artifact identities before testing semantic rejection.

For private transfer, supply `ZEBRA` **outside** the source root. Keep the
archive intact and send the printed descriptor SHA-256 separately. From a
separately obtained reviewed checkout, supply that value as `PIN` and an
independent copy of the pinned Zebra contents. Verification reads the
retained observations; it does not execute the archived probe or readers.
`verify` recomputes the external file count and content hash against
[`requirements/vendor-zebra.json`](../requirements/vendor-zebra.json).
Use the selected revision, not the current upstream branch. For fresh
execution on another platform, use the reviewed checkout with its
[toolchain pins](../toolchains.lock.toml), provision the same source at
`vendor/zebra`, and run the builds above in a clean tree. The retained
probe belongs to its recorded build target, not the recipient's platform.

```sh
python3 -B tools/v7_digest_review.py export --root . --output "$RUN/gate" \
  --probe "$PROBE" --vendor "$ZEBRA" --revision "$REVISION" \
  --archive "$RUN/digests.tar.gz" --descriptor "$RUN/descriptor.json"
python3 -B tools/v7_digest_review.py verify --vendor "$ZEBRA" \
  --archive "$RUN/digests.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$PIN"
python3 -B tests/v7_digest_review_controls.py --vendor "$ZEBRA" \
  --archive "$RUN/digests.tar.gz" --descriptor "$RUN/descriptor.json" \
  --descriptor-sha256 "$PIN"
```

### Experimental V7 transparent and PQ payloads

`Zcash.Transaction.V7.Transparent.project` (import `Zcash.Experimental.NU8`)
inspects an exact raw envelope, not an activated transaction. Its `Checked`
result distinguishes absence, an opaque variant and a projected `(0,0)`.
The [downstream example](../examples/downstream/V7Transparent.lean) composes
it with the shielded and coinbase readers on the same original cursor.

[ZIP 248](../atlas/source/zcash-zips-source/zips/zip-0248.rst#L1731-L1916)
requires all four canonical counts: legacy inputs, legacy outputs, PQ inputs,
PQ outputs. An effect must contain at least one item. Both the LE32 lock
time and the authorization entry are present exactly when there are inputs.
A record contains two variable byte strings, not a fixed signature. Nonempty
metadata starts with a variant; only nonzero variants can have associated
data. `sites` pairs records by kind and local input index. `outputs` counts
every serialized legacy output before the PQ outputs; `wordIndex` refuses
overflow. `Owner.physical` retains signed declaration or absence, not funding.
The writer re-encodes fields; the remainder retains every delta and each
unmodified effect or authorization record at its original map index.

[ZIP 273](../atlas/source/zcash-zips-source/zips/zip-0273.md#L226-L303)
defines the selected 42-byte output: signed LE64, format, scheme and 32
commitment bytes. There is no output script. The structural codec retains
negative values and undefined pairs. `localChecks` separately tests output
money ranges, PQ pair `(0,1)`, non-null PQ inputs, no inputs of either kind
for a type-1 effect, and variant-zero metadata by kind. `agrees` checks only
a supplied kind and outpoint. Neither helper establishes availability,
unspentness, uniqueness or authorization. Legacy `SIGHASH_ALL` is a rule on
nonempty operands actually passed to signature opcodes, not on the last
script byte. Digest construction, Script execution, PQ push and body rules,
commitment checking and Bonsai verification remain outside the codec.
`Fees.Transparent7` still excludes transparent effects, auth and nonzero delta.

Use the shielded run above without rebuilding or changing its checkout:

```sh
python3 -B tools/qualification.py --root . --output "$RUN/transparent" \
  v7-transparent --shielded-output "$RUN/shielded" \
  --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256"
lean/.lake/build/bin/v7_transparent_probe < "$RUN/transparent/transparent-requests.jsonl"
```

The probe uses the same JSON lines and outer allowances as the shielded
probe. `items` is one shared cap across all four lists. Before each loop
the reader checks available bytes at minima 40, 9, 40 and 42, respectively;
the two authorization lists use the already charged input counts and a
three-byte record minimum. Byte and item refusals are operational, not
Script limits or consensus rejections. The [case inventory](../fixtures/v7-transparent-requests.json)
binds ordered requests. An independent Python body reader and serializer
compare all fields and reconstructed bytes. The source-only experiment
evaluates the metadata predicate on the original and weakened domains.
The coupled experiment relaxes that predicate in both reader and grammar,
still proves `decode_iff`, and must disagree with the fixed expectation.
A separate proof-free execution cannot earn proof credit. No upstream
production parser comparison or genuine PQ execution is claimed.

### Experimental ZIP 219

Import `Zcash.Experimental.NU8` and open `Zcash.Experimental.NU8.Zip219`.
`run profile cut parentBalance cursors` checks an ordered manifest of exact
V5/V6/V7 intervals, not a block. Each row keeps the original buffer, interval
and ordinal. The caller supplies the parent, not a proof of an accepted NU8
prefix. `resolve` requires the existing valid deployment, u32 scheduled
heights, signed-money capacity and an in-range successor. An invalid profile
or mismatched candidate is an error. Explicit `none` is unscheduled.
[ZIP 280](../atlas/source/zcash-zips-source/zips/zip-0280.md#L102-L104)
leaves Mainnet undetermined; its Testnet number is not an implicit schedule.

The [draft consensus rules](../atlas/source/zcash-zips-source/zips/zip-0219.md#L132-L176)
apply at the configured height, including that height. Neither a branch word
nor a coinbase height claim selects the epoch. `decidePolicy` checks supplied
facts; `run_iff` relates the byte consumer to `Component`, not to full
acceptance. Active transactions need **both** a nonnegative logical Sapling
balance `b` and, for coinbase, zero Sapling Output descriptions, even at
`b = 0`. Negative takes diagnostic priority. Ordinary change, transfers and
mixed inputs are allowed by this component: the [wallet prohibition](../atlas/source/zcash-zips-source/zips/zip-0219.md#L209-L214)
is deliberately stricter. Pre-activation `inactive` adds no restriction.
The inherited coinbase Spend prohibition remains separate.

V5/V6 read the conditional signed field, description counts and single
null-prevout input. Indexed block occurrences can supply the exact interval
via `block_v5_source` / `block_v6_source`. V7 uses ZIP 248's exact canonical
maps and paired Sapling `(2,0)` payloads within the remaining-byte allowance.
Omitted delta means logical zero, not missing outputs. An unknown type-2
variant is unsupported, even delta-only. Full-width effecting type 1
identifies coinbase irrespective of variant or delta. Other bodies remain
opaque; malformed source, capability, policy and amount errors are distinct.
No branch agreement, registry, payment recipient, coinbase-body, digest,
proof, signature, fee, funding, whole-block or state-installation claim follows.

`run_coverage` covers failures and duplicate values too. The checked public
transition runs only when every row passes; `amount = none` means not run.
It checks the parent, signed operands and every resulting prefix.
`run_nonIncrease` gives `B' = B - b`, `0 ≤ B' ≤ B` and final
`B₀ - Σ b` on that same active, amount-admitted sequence. A withdrawal
can pass policy and overdraw. This result neither needs nor establishes
hidden-value security. It does not construct an NU8 `Policy`; see the
[separate cutoff](#configured-nu8-cutoff).

Build `zip219_probe` in `lean/` and run `.lake/build/bin/zip219_probe` there.
One JSON object per line, 16 MiB per transport batch. Numbers are decimal
strings, bytes lowercase hex, limits exclusive. The fixed base is
`profiles/configured-regtest-nu7.json`; `activation` overrides only its
NU8 coordinate for research (`null` for unscheduled). For example:

```json
{"activation":"500","parent":"499","candidate":"500","balance":"1","transactions":[{"bytes":"0700008020a387875b16a5370000000000010109015500","start":"0","limit":"23"}]}
```

This opaque type-1 effect yields `active`, coinbase, no physical Sapling
value, zero outputs, `allowed`, zero public delta and post-balance `1`.
See the [downstream example](../examples/downstream/Zip219.lean) and
`operation:transaction:experimental-zip219` for exact provisions and claims.

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/zip219" zip219 \
  --expected-contract-digest "$REVIEWED_CONTRACT" --corpus "$INPUTS/corpora/nu7"
```

Use a fresh output directory and the original pinned configured NU7 corpus.
The opt-in gate binds the compiler, contract, sources, probe, exact requests
and independent expected observations, including an original Zebra V5
interval. Its synthetic zero-balance coinbase Output is structural, not a
claim about an authenticated note's value. It rechecks pure, staged, raw and
native cutoff observations, with H0–105 checkpoint admission, native semantic
commits H106–481 and refusal at configured H482. It passes the same original
H108 V5 coinbase interval to the component at H108 and a hypothetical H482
cut. The latter is a field-only comparison, not a replay of its authorization
at H482. Both use a supplied zero starting balance, not a claim about the
H481 ledger. The native adapter is **not** a ZIP 219 oracle.
The same complete H108 block, containing only its original V5 coinbase, is
also supplied to the raw probe with a separate synthetic parent and a cutoff
at H600. Immediately below the cut it reaches the first SHA request. At and
after the cut pure and staged preparation refuse NU8 before hashing; the
staged publication path retains the parent. This tests early dispatch, not
whether the old block could extend that supplied parent.
`zip219-evidence.json` retains the comparisons, mutation
witnesses and preservation controls; `zip219-integrity.json` records elaborated
premises, definition bodies, kernel dependencies and axioms. A coupled
weakened predicate and checker must still agree locally and fail the frozen
expectation. Missing evidence, failed compilation and timeouts cannot count
as behavioral kills. This does not replace the projected-worker gate below.

Each credited mutation includes its ordered case IDs, generated unit, run
context digest and successful invocation with all three streams. The
`amount-head-only` control leaves `allowed, negative` intact but incorrectly
produces `[99, 100]` on `batch-late-negative`; the correct amount is absent.

For a portable review, export from the original checkout before removing
its build products. Give each contract decision directory in order (each
contains `contract.diff` and `contract-update.log`), ending with the selected
digest. Save the printed manifest SHA-256 separately. Preserve the archive
privately: original transcripts include machine-local paths.

```sh
MANIFEST_SHA256=$(python3 -I -B tools/zip219_review.py export "$RUN/zip219" review.tar.gz \
  --contracts "$DECISION" --corpus "$INPUTS/corpora/nu7" \
  --shielded "$RUN/shielded" --transparent "$RUN/transparent" --fees "$RUN/fees")
python3 -B tests/zip219_review_controls.py review.tar.gz "$MANIFEST_SHA256"
```

Use Python 3.11+ and the independently selected `tools/` directory from
the issuing revision, **not** a script selected by the archive. Supply the
pinned Zebra tree separately (e.g. `tools/zpoon.py vendor zebra`). No
compiler, Cargo cache, original checkout or original corpus is needed.

```sh
python3 -I -B "$READER/zip219_review.py" unpack review.tar.gz "$NEW_DIR" \
  --manifest-sha256 "$MANIFEST_SHA256"
python3 -I -B "$READER/zip219_review.py" verify --issued-root "$NEW_DIR" \
  --vendor "$ZEBRA" --manifest-sha256 "$MANIFEST_SHA256" --require-all
```

The selection is ZIP 219 with its raw and native cutoff observations,
plus the combined envelope/shielded, transparent and fee gates. The v6 archive requires
both native sessions: initialization, original block requests and replies,
ordered snapshot pages, each refusal and the ensuing readback, and clean
closure. The fee reader uses this checked continuation. Candidate files
alone establish no acceptance. The v4 V7 audit carries the import graphs,
declaration metadata and kernel reports checked by the same policy at
acquisition and review. Older summaries do not qualify for these claims.
Both transparent and fee review require the shared envelope/shielded build.
Omitting any optional gate yields a **partial** result; omit `--require-all` only to review such a
selection. `zip219-review.json` binds ordered artifact roles to original
receipts, case and mutation inventories, original command contexts and
relative content identities. The reader checks the actual Zebra content,
the original H0–481 prefix, the normative inputs and the full source inventory
including the generated downstream Lake manifest. Recorded absolute paths
are provenance only. Checker modules must match the independent distribution
byte for byte. The result checks retained observations, not execution history
attestation, fresh compilation, database replay, the projected-worker gate,
or NU8 acceptance. Original binaries and toolchains are identified but not
shipped; a new run requires rebuilding and provisioning native dependencies.

### Reconciled Script and experimental delivery

This selection contains exactly two **current** capsules: `script-vm.tar.gz`
from the [Script gate](script-execution.md) and `components.tar.gz` from
the complete component export above. Use one reconciled checkout. Resolve
the downstream manifest (`cd examples/downstream && lake env lean --version`)
**before** either acquisition. Keep the generated `lake-manifest.json`
in both source inventories. Select the same revision, measured source closure
and reviewed contract for both. The revision is an external selection, not
inferred from a filename or attested by a receipt.

Use the independently selected `tools/` directory, Python 3.11+ and the actual
pinned Zebra tree (`python3 -B tools/zpoon.py vendor zebra`). The two manifest
pins below are the digests printed by the individual exporters. Keep the
distribution private; it includes original paths and executable bytes.

```sh
deliver() {
  python3 -I -B "$READER/script_delivery.py" "$ARCHIVE" --vendor "$ZEBRA" \
    --revision "$REVISION" --source-sha256 "$SOURCE" --contract-digest "$REVIEWED" "$@"
}
deliver export "$CAPSULES" --script-manifest-sha256 "$SCRIPT" \
  --components-manifest-sha256 "$COMPONENTS" > distribution.json
shasum -a 256 distribution.json
```

Send the descriptor digest and source selection independently. After transfer,
use the same function with the received archive and the trusted reader:

```sh
deliver verify distribution.json --descriptor-sha256 "$DESCRIPTOR" > verified.json
```

The internal `delivery.json` inventories the two compressed files, excluding
itself. The detached descriptor binds its hash, the final archive size and hash,
and that exact inventory. Both operations unpack to fresh directories and run
the Script reader and the component reader with `--require-all`, not a binary
from either campaign. This checks retained observations, including the original
source, raw responses and mutation results. It does not re-execute validation.
Prior distributions (including the larger transparent handoff below) are
references only: neither their members nor a separate Linux or full bounded
pass belong to this selection. To challenge the final archive, run
`python3 -B tests/script_delivery_controls.py "$ARCHIVE" distribution.json "$ZEBRA" -v`.

### Transferring an original Script delivery with caller controls

Use a clean independent `git archive` export of the original revision for
`ORIGINAL`. Use the reviewed follow-up checkout's `tools/` directory for
`READER`. Use the original checkout's `script_delivery.py` and distribution
controls when checking the original evidence alone.
Do not run either reader from the received files. The original, unchanged
`review/distribution.json` selects `review/reconciled.tar.gz`. The outer
transfer also contains the original `source/` checkout, including its recorded
downstream manifest, `source-inventory.json`, the follow-up assurance files
under `changes/` and fresh caller evidence under `callers/`. The delta is
measured separately; it never replaces files in the original checkout.

With the original gate output and the same live providers, build the Lean
dependencies and acquire just the additional caller evidence. Never select
a program from an evidence archive. `REVIEW` is the directory containing the
two original distribution files, `DESCRIPTOR` their independent descriptor
digest and `FOLLOWUP` the assurance revision.

```sh
(cd lean && lake build +Zcash.Runtime.Historical.MixedBlockProbe)
python3 -B tools/script_vm_mutations.py "$OUT" "$CALLERS" \\
  --sha "$SHA" --blake "$BLAKE" --native "$NATIVE/historical-canopy-reference"
transfer() {
  python3 -I -B "$READER/script_transfer.py" "$TRANSFER" \\
    --original "$ORIGINAL" --vendor "$ZEBRA" "$@"
}
transfer export --review "$REVIEW" --callers "$CALLERS" --revision "$FOLLOWUP" \\
  --original-descriptor-sha256 "$DESCRIPTOR" > transfer-descriptor.json
shasum -a 256 transfer-descriptor.json
```

Send the **entire** transfer and detached descriptor privately. Send the
descriptor digest separately. After any copying or repacking, use the actual
received files, independent checkouts, verified Zebra, and a fresh destination:

```sh
transfer verify transfer-descriptor.json "$RECEIVED" --descriptor-sha256 "$TRANSFER_PIN"
python3 -B tests/script_transfer_controls.py "$TRANSFER" transfer-descriptor.json "$ZEBRA" "$TRANSFER_PIN" -v
```

Export issues a descriptor only after extracting the final object and running
the checks. Verification repeats that process, including both original readers.
A filtered source export or a collection of receipts is not this delivery.

### Final private transparent delivery

The outer transport includes the entire original handoff under `previous/`
(including its compressed probe and original Linux archive) and a separately
qualified `components/` directory. Put the new `review.tar.gz`, `manifest.sha256`,
detached `verified.json`, `controls.log`, and the two **raw** tested binaries
`v7_transparent_probe` and `fees_nsm_probe` there. Keep acquisition paths and
machine receipts private. Zebra is still external; other component build
products are identified for rebuilding, not promised as archive members.

Use an independent reader and Python 3.14+ for Zstandard. Select the historical
handoff hash independently of the new export. Save the export pins separately;
apply `verify` to the actual transferred archive, not its staging directory:

```sh
python3 -I -B "$READER/transparent_delivery.py" "$ARCHIVE" --previous-sha256 "$ORIGINAL" \
  export "$STAGE" --revision "$REVISION" > export-pins.json
python3 -I -B "$READER/transparent_delivery.py" "$RECEIVED" --previous-sha256 "$ORIGINAL" \
  verify --archive-sha256 "$ARCHIVE_SHA256" --handoff-sha256 "$HANDOFF_SHA256" > delivery-check.json
```

The check binds membership, both original probe identities, current probe
bytes, and the component report to the selected export. It does not rerun
binaries, inspect external prerequisites, or replace the detached semantic
review above. The original Linux run belongs only to its recorded revision.

### Reviewing the retained Linux selection

Use Python with `tarfile` Zstandard support (3.14+), the independently
selected reader, and the original handoff and supplement hashes from the
release index. Keep this bundle private: original receipts identify their
acquisition paths. The original component archive supplies source bytes,
not a replacement for the Linux observations or the newer component archive.

```sh
linux_review() {
  python3 -I -B "$READER/linux_review.py" --delivery "$DELIVERY" \
    --handoff-sha256 "$HANDOFF_SHA256" --supplement-sha256 "$SUPPLEMENT_SHA256" "$@"
}
linux_review unpack "$FRESH_DIR"
linux_review verify "$FRESH_DIR" --vendor "$ZEBRA" --parameters "$PARAMETERS"
```

Use the original five-lane delivery and an independently trusted reader, not
Python from the extraction. This command fixes the original qualification
source policy (v1) for the selection **and** its nested Sapling read. It
requires the original pre-discovery test transcripts and exact role inventory.
The standalone `tools/sapling_capsule.py verify` command checks current v2
sources and requires both discovery and execution. Neither reader retries a
mismatch in another domain. The full integration controls need the same
private delivery, independent hashes, real Zebra checkout and parameter files:

```sh
python3 -I -B tests/linux_review_controls.py --delivery "$DELIVERY" \
  --handoff-sha256 "$HANDOFF_SHA256" --supplement-sha256 "$SUPPLEMENT_SHA256" \
  --vendor "$ZEBRA" --parameters "$PARAMETERS" -v
```

The selection covers configured NU6.3 and NU7 histories, Ironwood recovery,
Sapling statement inputs, and the NU8 capability boundary. The reader
checks the supplied parameter files and Zebra tree against the original
identities and reconsumes the retained observations without running archived
programs. The older Linux native cutoff summary does not contain individual
intermediate acceptance replies. The projected worker sessions are separate;
neither establishes NU8 block acceptance.

### Experimental NU8 selection

Import `Zcash.Experimental.NU8.Selection` explicitly. The source relation
`Greatest` compares **all known, policy-eligible, fully checked** occurrences.
It counts each branch's certified historical work once and adds the work of
its original NU8 headers in unbounded naturals. The main selector breaks
ties by the leaf's first local notice. There is no ordering claim about
events before observation began. Network completeness, public ancestry,
liveness, permanent storage and crash recovery are out of scope.

**Run.** Build `nu8_selection` under `lean/`. From the repository root, use
the `nu8_acceptance` arguments below followed by a historical cut height
strictly below activation. Supply advances only through that cut. The
worker replays genesis and those advances, never a work score, supplied
inventory or activation snapshot. Each compact, sorted JSON line includes
`op`, `observe` and `owner` (the latest `[session,generation,revision]`).
The byte limit is 32 MiB **including LF**. An optional leading
`--frame-bytes N` lowers it (1 through 33554432). The worker bounds storage
before decoding UTF-8 or parsing JSON. It reports `blocked` on the first
excess byte and drains to LF without storing the tail. EOF during discard
closes the loop; a shorter, unterminated body gets one refusal. A framing
error issues no job and preserves the saved plan. Waiting for input or a
reader of stdout has no deadline.

- `policy` takes `limits`: `anchor` (missing `null`, explicit `"research"`
  or `{height,block}`), absolute minimum common height `retainedFrom`, and
  `maxUndo` (removed edges or `null`). No anchor is assumed at startup.
  A policy that excludes the incumbent does not authorize a replacement.
  Settled heights are absolute, including genesis and the certified prefix
  through the cut. This hash filter never substitutes for the original
  occurrence sequence used to compare branches.
- `receive` takes a `parent` ordinal (zero is the cut) and `notice`
  with `sourceHex` and `receivedAt`. The retained parent and complete bytes
  identify an occurrence. A duplicate keeps its rank. A known unchecked
  parent leaves its child pending. `announce` never installs a contender.
- `check` takes `rank`, `block` and an attempt `budget`. Use a historical
  branch frame including immutable primitive observations before activation;
  use the original bytes and check time afterwards. Retry `timeDeferred`
  with the same bytes and a later check time. `Branch.Input.receivedAt`
  records that attempt, not the first notice. Times do not determine the
  common ancestor. Unsupported, blocked, stale and rejected are distinct.
- `plan` saves one ticket and reports `detail.required`, `capacity` and
  `withinCapacity` for the greatest history, **not** a promise of execution.
  `Ticket.required` counts replacements, not undo. `replacement_cost` and
  `within_capacity_iff` equate this count and its test with the length of
  `replacement` after `cut` for a freshly issued ticket.
- Without an operator limit, each plan reserves its own `required` edge
  count. `capacity` sets an explicit `edges` ceiling, including zero.
  This limit is outside policy, the registry and ticket ownership. If the current plan
  exceeds it, `publish` reports `blocked` with the same detail, no checks,
  unchanged state and a reusable ticket. Raise `edges` to at least `required`
  and publish that ticket with a sufficient `budget`; there is no fallback
  to a weaker prefix. A stale owner cannot use this shortcut.
- `publish` takes `ticket.owner` as `ticket` plus a per-attempt `budget`.
  This separate natural limit can exceed 1024. A deliberately smaller
  budget can still interrupt an entered replay and retire its scopes.
  The worker rechecks the decision and the replacement
  suffix, including historical edges before the actual activation parent.
  Success requires the full intended state and original sequence. Failure
  leaves the published path unchanged and retires attempted scopes.
  `detach` with an ancestor `rank` instead publishes that checked ancestor;
  it does not erase heavier retained descendants.
- `inspect` reads a checked `rank`. `observe: true` includes the active
  typed inventory, historical maps and values, header window, trees, MMR,
  balances, FDLDF, issue journal and checked roster. `audit` with
  `checkpoint` reads the branch's historical seed report; its success is
  not a condition of eligibility or publication.

**Provider ownership.** Run the selector from the repository root with
POSIX Python 3.11 or later. Its prefix replay, historical branches and
modern checker opt in to `tools/nu8_selection_tree.py`; other historical
and acceptance workers retain their prior transport. Each Sapling or
Action stream has its own supervisor and provider process group. The
60,000 ms monotonic deadline covers dispatch writes and reply reads for
one compression, including incomplete frames (16 KiB including LF), not
startup, the whole block or arbitrary OS failure. On error the supervisor
kills the group, waits for its leader (2 s cleanup limit) and closes pipes.
A refusal (exit 2), timeout or malformed/foreign reply is operational,
not a consensus negative. If a provider exits between exchanges, the next
write can fail after its supervisor has already reported retirement. The
selector accepts only a zero supervisor exit and one exact LF-terminated
control on that owned stream, with no trailing bytes. It polls for exit for
at most 2.5 s, then reads at most 12 bytes from the closed pipe. It returns
a blocked operation, discards the stream and job, and does not retry the
write. A later operation needs a fresh owner and job. A broken pipe or zero
exit alone is insufficient. Missing, damaged or surplus terminal evidence,
unsuccessful cleanup and unconfirmed exit are fail-stop. This assumes a
functioning OS and the supervisor as sole writer of the control pipe, not
containment of processes escaping their group or crash durability.

- Tickets bind session, generation and revision. Script/PQ scopes bind
  session and job; shielded requests bind the job and are checked against
  the exact batch in a fresh process. Equihash echoes the job and header
  in a fresh exchange. The foreign-header control changes job, not session
  at the same job.
- Tree job numbers are stream-owner counters, not global session IDs.
  Echoes bind job, round, original bytes' digest, parent, candidate, pool,
  position and primitive input. Fresh process confinement separates owners;
  failures retire streams without resetting the counters. Historical
  immutable receipts are checked again against newly prepared jobs, not
  treated as outstanding live replies.
- Only `nu8_selection_controls --tree-faults` switches the Sapling peer at
  three fixed test generations (1,000 ms deadline). The peer leaves a
  partial reply open at H507, echoes the wrong job at H600, or refuses at
  funded H602. Its stderr dispatch and the actor's `treeFault` record bind
  the first compression and retirement. These are distinct from earlier
  budget stops, authorization negatives and supply assumptions.
- `nu8_selection_controls --tree-idle` runs the real Sapling provider through
  the funded H602 check. Only after that check returns does the test launcher
  end the idle provider and wait for the supervisor to exit. Publication must
  refuse without changing the full H601 image. Replanning in the same actor
  must reject the old ticket and publish the same H602 occurrence and rank.
  `--tree-lifecycle` exercises the shared Lean consumer with component peers
  on both channels; those exchanges are not native validation evidence.

`checked_publication` requires a certified authorized origin, the deployed
checkers' primitive meanings and historical authorization residuals for
**every eligible path and the fresh replay**. `Provenance.readback` follows
the selected occurrences through activation, typed creators, shielded
lookups and economics. `Managed.non_decreasing` concerns selection, not
manual detach. Supply consequences additionally require a justified seed
audit. These laws assume neither hash injectivity nor universal soundness of
old proof systems.

**Review.** From a trusted checkout of the reviewed source, authenticate
the adjacent descriptor separately, then run:

```sh
python3 -B tools/nu8_selection_capsule.py --challenge "$ARCHIVE.tar.xz"
```

Producer gates include `python3 -B tools/nu8_selection_review.py --evidence
"$E" controls` and `seal`. The 1,025-edge ranking is supplied data, not a
native chain. Real replays use 0/1 and 94/95 edge limits. The Lean boundary
witnesses separate payloads, creators, map keys and values, FDLDF, reserve
storage and occurrence sequences at `Matches` and connect refusal to
`finish`. Supplied states are not a reachability claim. Ignoring FDLDF
breaks the isolated witness after rebuilding its dependency; this is a
proof control, not a changed native-history run or a full mutant build.

The detached reader does not launch archived programs. It checks the
source, compiler and provider identities, kernel and mutation records,
original duplex streams, candidate roster, work, operation scopes and
complete state comparisons. See `commands.json` and the session receipts
in the evidence tree for producer commands. The finite reference is a
supplied-data model, not native execution. The bounded-stop control maps
historical observations onto a future-only schedule change; the native
decoder does not itself accept `nu8Stop`. The main funded runs instead
use one scheduled profile from genesis. They check direct payments before
activation, then deferred and FDLDF credits, not a second direct payout.
Native binaries and the external Zebra checkout are not in the archive.

### Experimental NU8 acceptance

Use the explicit `Zcash.Experimental.NU8.Acceptance` import and the
[downstream example](../examples/downstream/NU8Acceptance.lean). Neither
`Zcash` nor `Zcash.Experimental.NU8` exports this checker. The historical
cutoff below still applies to the older worker.

**Deployment.** Use the [selected decision](../decisions/modern-conformance.json).
`nu8_acceptance --deployment PROFILE HEIGHT` reports historical, modern,
malformed or unsupported. The choice is by candidate height and typed consensus,
not identifier or profile digest. Profile bytes, SHA-256, network compatibility
and checked genesis must still match; a change requires fresh evidence.
The [funded history](../fixtures/nu8-acceptance/configured-regtest-nu8-history.json)
and expired-stream H600 lane are regression cases, not applicability rules.
On branch `0x42e13092` the proposal's height,
branch and receipt time do not select policy. The first header still commits
to its NU7 parent history. Only the child MMR begins a new V3 epoch; the
pools, note frontiers, anchors, nullifiers, old balances and NSM reserve do
not restart. The parser cut retains its historical revision identifier.
The economics schedule and comparison use the separate contemporary ZIP
revision in the decision. There is no public activation, peer selection or
greatest-work rule here. A later upgrade or exhausted representation budget is not evidence of an invalid signature.

**Capability limits.** `Deployment.select_iff` characterizes the interval.
An absent activation is unscheduled, not an instruction to guess public
metadata. An explicit `consensus.nu8Stop` is exclusive; absent means no known
successor. Independently, stop before 500,000,000 (height/time interpretation).
Unknown upgrades cannot be enabled via this interface.

| Family | Required or excluded |
| --- | --- |
| Deployment | Inherited `validDeployment` and ZIP 219: strictly ordered prerequisites through NU7, explicit NU7 parameters, later NU8, u32 heights, nonempty identity and 64-character scope digest. No coincident or skipped upgrades. |
| Header | Equihash (48,5) or (200,9) with canonical solution lengths, positive representable targets, inherited spacing and adjustment bounds. A full 102-header NU7 averaging window plus 11 earlier median headers and represented parent MMR are mandatory even on exception paths. Short or fabricated history is not substituted. |
| Rewards | Inherited even slow start, positive halving intervals in the required ratio, valid funding periods, recipients, rates, disbursements, maturity and NU7 parameters. Seed once at NU7; reissuance no earlier than NU7. Redirect only the selected active stream; ends are exclusive. No new lockbox disbursement policy. Signed monetary bound below 2^63; intermediate and final ledger ranges remain checked. |
| Formats | V5/V6/V7 under the same selected NU8 policy, including old-only blocks. No V1–V4, new PQ variants, unimplemented circuits, or automatic fallback to an older branch. |
| Construction | Whole original buffer, u64 job and check time, count and digest budgets at most 2,000,000. Source framing, per-message limits, padded Merkle capacity, Script traces, exact charges, note-tree capacity and bounded history encoding are additional obligations. Sequence, expiry, timestamp and signed fee/range checks still apply independently of resource availability. |

`Deployment.WireRepresentable` separates the import limits from scheduling
and economic validity. All consensus integer fields use u32 or signed i64,
except the display-hash PoW limit (256 bits). This includes both optional
PoW/MTP thresholds and the Sprout checkpoint height and amount. Vectors are
bounded at 2,000,000 items, byte strings at 268,435,456 bytes and raw genesis
hex must be even-length lowercase. No out-of-range value becomes absent.
`Wire.decodeConsensus_iff` relates the maintained decoder to field-by-field
JSON values, including the order of every vector. `Wire.admissible_decode_iff`
removes the integer side condition for a supported deployment. Shape, hashes,
byte grammar, frame availability and profile-to-genesis binding still matter.

`--economics PROFILE HEIGHT RESERVE` projects zero-fee issuance and both
deposits for an explicit parent reserve. This is a parameter probe, not a
block verdict, proof of seed backing or imported ancestry. The independent
[integer reader](../tools/nu8_deployment_rewards.py) covers stream endpoints,
reissuance and one/zero-zat halvings. The [deployment driver](../tools/nu8_deployment_driver.py)
checks every child against an independent reconstruction from the historical
observation, deployment and original bytes. This reader covers no-fee
transparent blocks only, including a V5 coinbase with a V7 legacy spend.
For successful attempts it also checks the header request and verdict,
resolved coin occurrences, ordered Script events (including the H502 P2PKH
signing message and result), empty demand, recovery, charges, history and
empty-append tree schedules. Tree answers come from a pinned subset of two
separate primitive inventories; this checks the transcript, not the native
compression functions or changes to shielded pools. `controls-reviewed`
reconsumes immutable producer transcripts with a distinct reader. `controls`
exercises current runs. `nu8_deployment_successors.py compare --root D`
qualifies both A500–H502 sessions independently before comparing them.
The [mixed reader](../tools/nu8_deployment_regressions.py) reconstructs the
separate H600 states, including unpublished attempts and cold replays.
Neither an observed historical cut nor a supplied-state control proves ancestry.

**State and trust.** `scope` takes one complete predecessor, generation,
original buffer and received time. The old UTXO table is derived from the
typed entries. `validate` and `validateM` issue private-constructor `Ready`
values. `validate_sound` and `validateM_sound` establish `Source`: exact
original occurrences, the header and work, spent vectors, old common and
new per-site signing messages, scripts, PQ checks and charges, shielded
proofs/signatures, recovery, funding, typed residual inventory, pool writes,
ledger and history. `Recorded` is the pure catalog projection, not a second
definition of acceptance. The staged theorem interprets the same monadic
checker with `Id`; it is not a proof of the OS, compiler or JSONL transport.
The SHA interpretation, successful Equihash verdict, reached VM/Bonsai and
shielded operations, parameter/build correspondence, Action binding-key fold
and point encoding, recovery primitives and note-tree compression meanings
remain explicit. Local BLAKE and assembly do not use a whole-append oracle.
`Admitted` specifies complete framing, occurrence commitments, ordered
resolution, valid authorization traces, recovery, economic constraints and
independent state equations. `PreparedSource.complete` derives both actual
preparations. `scoped_complete` constructs a common ticket and its exact
`Prescription.after` from fidelity, initial root agreements, check-time
eligibility and realizing channels. `ScopedProgress.unique` compares children
for the same staged backend. `admitted_progress` constructs a faithful ideal
backend from the granular witnesses, not a process-availability guarantee.
`activation_history` threads actual successes and fidelity over finite original
suffixes with a fixed build and primitive meanings. It neither proves every
source witness exists nor identifies acceptance with an arbitrary validator.

`SourceHistory.Facts.admitted` starts with original bytes, framing, value and
resolution facts, digest and effect bounds and a representable canonical
history extension. `SourceReplies.Source` supplies ordered script traces,
per-call shielded truth, binding-key and encoding facts and recovery steps.
It does not supply a transport plan, answers, `Ready` or a successful check.
These facts construct owned responses and the admitted plan. Canonical tree
and MMR construction needs faithful prior representations, initial roots,
capacity and encoding bounds. `Admitted.prescription_unique` gives equality
of the complete child even across distinct plans, answers and provider builds
under the same meanings, parent, scope, roots and eligibility.
`SourceHistory.activation_and_spend` takes an `Origin` and two source
derivations: a quiet activation and a successor spending an old OP_TRUE
output. It derives the second parent’s fidelity, a nonempty truthful script
transcript and a two-block validated suffix.

The [supplied-state example](../lean/Tests/NU8Witness/Witness.lean) constructs
both derivations for fixed original blocks: NU8 activation at H499 and a
V5 OP_TRUE spend of seven zats at H500, generations zero and one. The
represented H498 parent has a one-leaf NU7 cache and a retained noncoinbase
output. The first accepted child, including its reset cache, is the second
parent. `supplied` derives both admissions, pure and staged progress, the
nonempty old-script transcript, validated suffix and final representation.
It assumes eight SHA-256 equalities (two block fingerprints, two double
header hashes and a double transaction-pair hash), two Equihash (200, 9)
verdicts, Sapling and Action empty-root agreements, and `PQ.Refines` for
the fixed build and meanings. No PQ verification is demanded. The audit
checks the SHA and Equihash calls separately on the exported constants;
those checks are not kernel proofs of primitive correctness.

`fromOrigin` specializes the history theorem **if** an authorized historical
path embeds as this predecessor. No path to the model cut is supplied or
claimed. Neither example proves availability or publication in one process.
[Source challenges](../tools/nu8_source_witness_mutations.py) strengthen the
original time bound with `False` or generation zero, without changing
constructor arity. These are separate from structural premise-drift controls.

`Retained.switchM` validates replacements privately. A rejected or unavailable
later block preserves the entire published path, including any branch that
was provisionally detached. Generation advances retire outstanding work;
reissuance validates again. `accept_history` needs an executed, authorized
historical path through A−1 with the selected initial roots, not an
arbitrary imported snapshot. `Chain.live`, `Chain.pq_creator`,
`Chain.pool_lookup` and `Chain.money` describe the retained suffix and
`Source.conservation` preserves the predecessor's signed gap. A stronger
supply conclusion still needs the separate historical seed audit.

**Worker.** Run from the repository root with the locked tools. The
`nu8_acceptance` arguments, in order, are the base profile, historical
initialize and advance files, SHA and BLAKE workers, historical native
worker, production Bonsai executable, its SHA-256, its Cargo.lock SHA-256
and the production shielded worker. The replay consumes the checked genesis
and the original blocks with receipts through A−1, never a post-activation
snapshot. Only the exact unscheduled `configured-regtest-nu7.json` regression
takes the leading `--legacy-h600` switch. That override applies before genesis;
the separate `supplied-funded` test control changes the predecessor profile
and cannot discharge `Origin`.
Use the session and generation in the latest reply. Send sorted compact
JSON, one line per command. `switch` takes `session`, `generation`, `detach`
(newest-first prefix of `issued`) and `blocks` (oldest first, each with
`sourceHex` and `receivedAt`). `prepare` and `resume` take one `block` in
place of those arrays. `resume` rechecks the owner and source before
collecting fresh evidence. Only `ok` on a completed switch/resumption
publishes. Inspect `progress`, `attempts`, `phase` and `observed`; `stale`,
`provider`, `operational`, `unsupported` and `rejected` are distinct.
`timeDeferred` means the deterministic header checks passed, including
median time, active MTP upper limit, canonical required difficulty, supported
target, header hash and work. Only local eligibility failed at that cut;
Equihash, authorization and child construction are **not** established.
Recheck the same bytes on the same parent with a later checking time, fresh
generation and fresh evidence, retaining the original network reception rank.
`nu8_deployment_headers.py verify --root D` distinguishes permanent compound
faults, genuine deferral and an isolated eligible-rejection worker.

Header context, solution length, target and work precede dispatch. Both
Equihash and mixed shielded exchanges bound the deadline (60 s), stdout
(64 MiB) and stderr (1 MiB) and terminate failed process groups. Mixed
requests are limited to 32 MiB. A limit, timeout or unavailable executable
is operational; an unsupported representation is unsupported; malformed,
contradictory or incomplete replies are provider failures. Foreign mixed
shielded requests are stale. A well-associated false verification receipt is
rejection at authorization, distinct from an early input refusal.
If multiple faults coexist,
cheap header failure now precedes provider failure; transparent rejection
precedes any shielded/recovery dispatch. The final authorization join
replays the pure transparent check, not the native work. Test-only callers
reduce the bounds and inject local transport faults; these are not proof
or signature experiments.

The mixed shielded provider returns exactly `request,derived,calls` or
`request,failure`. The latter contains `kind,code,site,index,detail`.
The complete request must match; `detail` is diagnostic text only.
`unsupported/capability`, `operational/unavailable` and `provider/malformed`
have null site and index. Unknown, contradictory or legacy replies are not
invalidity. For `invalid`, a bundle field has null index; a collection field
has the exact zero-based occurrence. The following are the only early
negative assertions trusted of the native adapter:

| Code | Source assertion |
| --- | --- |
| `field-encoding` | Noncanonical anchor, Sapling `outputs.cmu`, or Action `actions.nf`/`actions.cmx`. |
| `point-encoding` | Invalid Sapling `spends.cv`/`spends.rk` or `outputs.cv`/`outputs.epk`, or Action `actions.cv`/`actions.rk`/`actions.epk`. |
| `small-order` | Small-order Sapling point at one of the four Sapling point sites above. |
| `identity` | Identity Action `actions.rk` or `actions.epk`. |
| `proof-encoding` | Undecodable 192-byte Sapling `spends.proof` or `outputs.proof`. |
| `proof-length` / `flags` | Wrong Action bundle `proof` length for the count, or `flags` illegal for the selected version. |

Association checks location and representation, not the truth of a native
verdict. Injected failures exercise classification and retirement only;
`native-invalid.json` is a separate real producer observation. Configuration,
malformed transport and unavailable parameters cannot establish invalidity.
Recovery keeps its own source-bound contract.

**Qualification.** Use a fresh external `E` with `Prefix-complete`,
`LivePrefix`, `LiveFixtures`, `MixedFixtures` and `ShieldedFixtures` from
the review inputs. `REV` is the full clean commit and `BUILD` is a new
external directory. Populate the pinned Zebra dependency and locked Cargo
cache first. `build` exports the commit, builds from fresh directories and
audits the private modules in that same build. Use the seven absolute
program paths it prints in the next command, never
the proof/signature factories. The detached reader needs Python 3.11+,
the listed sources and evidence, not native executables.

```sh
python3 -B tools/nu8_acceptance_identity.py build --root . --evidence "$E" --workspace "$BUILD" --revision "$REV"
python3 -B tools/nu8_acceptance_campaign.py run --evidence "$E" --revision "$REV" \
  --worker "$WORKER" --controls "$CONTROLS" \
  --sha "$SHA" --blake "$BLAKE" --native "$HISTORICAL_NATIVE" \
  --pq "$BONSAI_NATIVE" --shielded "$SHIELDED_NATIVE"
python3 -B tools/nu8_acceptance_campaign.py verify --evidence "$E"
python3 -B tools/nu8_acceptance_identity.py controls --evidence "$E" --revision "$REV"
python3 -B tools/nu8_acceptance_capsule.py verify --archive "$ARCHIVE" \
  --descriptor "$ARCHIVE.json" --log "$LOG"
```

**Reader-only qualification.** For the existing `80c9f2c368037cd3999b52d635c22226acedaa89`
campaign, use a separate writable copy of the original evidence, its original
`.tar.xz` and the matching `historical-canopy-reference`. Instead of `build`
and `run`, issue the following once from the clean reader revision. Then use
the same detached `verify` and `controls` commands above. Reviewers of the
new capsule need only the detached commands, not the original archive or binary.

```sh
python3 -B tools/nu8_acceptance_identity.py bind-reader --evidence "$E" --revision "$REV" \
  --producer-archive "$ORIGINAL_ARCHIVE" --native "$HISTORICAL_NATIVE"
```

`Proofs/Producer` contains the original build-source inventory from the
pinned archive. It must still pass the original build, audit, program and
campaign checks. `Proofs/Reader.json` binds that producer and its exact
receipts to the separate consumer revision, listing both sides of every
allowed Python change. All other inventoried inputs must agree. Neither the
old build nor any old worker observation is attributed to the reader.
`Proofs/TreeSupplement.json` covers only missing compression inputs, queried
on the hash-checked original provider. The collector uses requests, never
the candidate replies. It does not rerun a block, proof or historical replay.
The detached reader checks the schedule and consumes the recorded answers;
it does not establish provider authenticity or cryptographic correctness.

| Native observation | Required detached consumer | Remaining boundary |
| --- | --- | --- |
| Equihash header, job, parameters, verdict | Original header and `nu8_header_provider.verify`, exact stage and generation | Recorded worker, configured context |
| V7 digest inputs, sites and results; resolved coins | `v7_digest_reference` over block spans and spent vectors replayed from the checked parent, including same-block outputs | Independent source and digest readers |
| V5/V6 and V7 shielded scopes, bundles, proof bytes and instances, messages, keys, signatures, derived binding key, ordered verdicts | `nu8_acceptance_bundles.legacy_plan`, `v7_authorization_reference.inventory` and exact request/response joins | Native proof and signature truth, including prescribed false sites |
| Old Script, legacy ECDSA and PQ script, commitment, sites, operands, events, results and charges | Empty unlock / `OP_TRUE` for the old input; `v7_legacy_reference` and `v7_pq_reference` interpreters for the selected V7 programs | Reference agreement on these inputs, not general Script conformance |
| V6/V7 Ironwood request, action, twelve calls, SDK plaintext, recipient, value, index and version | `ironwood_recovery_reference.check_action` for every output, including zero; separate exact `invalid-note` response | DiversifyHash and Sinsemilla NoteCommit; native early refusal |
| Sapling and shared Orchard/Ironwood rounds, echoes and results | `Trees.append` from checked parent frontiers and original commitments, then `verify_runtime_trace` through eager empties, unchanged parents, appends and final roots | Recorded Pedersen and Sinsemilla compression answers |
| History root, counts and resulting retained state | Original-byte MMR and independent complete-state projection, including cold replay and rollback | Historical origin and primitive meanings above |

The ordinary verifier challenges the checked observations in memory after
integrity checks. Wrong operands, even in a valid prerequisite of a failing
block, must fail at the named semantic join. A missing independent answer is
missing evidence, not an invalid tree or an invitation to use the worker's
reply. These challenges do not demonstrate production false acceptance.

`nu8_prefix_replay.py` reconstructs the historical input from the pinned
script authority (H1–483 with Sapling recovery supplement) and the configured
original corpus plus historical native adapter (H484–599). The ten original
suffix cases and targeted remint metadata are in
[the frozen corpus](../fixtures/nu8-acceptance/suffix.json). H600 is V6-only;
H601 includes V5/V6/V7, a same-block spend, a PQ creation, fees and voluntary
removal. H602 spends that PQ output and recovers V7 Ironwood coinbase notes
of 5 and 0 zats. [H603](../fixtures/nu8-acceptance/suffix-spends.json) spends
genuine Sapling and Orchard test notes from H426 and H483. Its witness
provenance and generation commands are recorded with the original. All
fixture seeds are public deterministic test material, never wallet keys.
Remining or regenerating proofs does not reproduce an original run identity.

**Funded lineage.** `nu8_funded_prefix.py` fixes a distinct deployment
before checking genesis. Streams 2 and 3 run from H296 through H635;
the first 33 direct recipients remain unchanged, then the last P2PKH
recipient repeats for seven periods. This is not the supplied profile's
P2SH schedule. Before H600 the direct payment is a real coinbase output.
Genesis and H1–107 reuse the original observations: identical original
requests and active rules, with only the profile hash mapped in the job.
`LivePrefix/applicability.jsonl` preserves both sides. H108–505 use the
funding corpus (including H486 reissuance); `nu8_funded_prefix_mine.py`
extends it with checked H506–599. `nu8_funded_prefix_verify.py` reprocesses
the later native jobs and cold-replays the result. The detached reader
checks the mapping, source continuity, job owners and observations; it
does not rerun these providers.

For `Origin`, the path witness is the historical execution from the
configured genesis, not the final H599 observation. Its active 120-leaf
NU7 MMR, predecessor window and configured cut are retained. The source
and initial-root agreements still require the historical primitive and
tree meanings. `accept_history` then consumes `Active` for the retained
sequence of issued scopes, using each successful `Source` at the very
same installed pool and ledger cut. `Chain.money` telescopes the actual
balances, including both lockboxes, not the sum of reserve and issued
money. Detaching activation restores the historical object. Neither
replaying receipts nor equality of two observations proves those premises
unconditionally.

**Required cases.** The [funded originals](../fixtures/nu8-acceptance/live-suffix.json)
add 12,500,002 deferred and 8,333,334 FDLDF zats per block, starting
from 8,400,000,222 and zero respectively. Reserve starts at 23,670
and reaches 23,607 at H603; a competing H600 includes fees and starts
at 23,655 rather than 23,651. Both branches spend a real H426 coin.
No second seed is credited.

| Deployment and height | Distinct obligation | Nearby refusal |
| --- | --- | --- |
| Funded H600, H603 | V7 explicit deposit map and history | Expired-lane wrong deposit, reset, invalid Equihash |
| Funded H601, competing H600 | V5 implicit claim, V7 legacy spend and PQ creation | H601 one-zat short claim |
| Funded H602 | V6 implicit claim, Ironwood output proof, binding and recovery (0, 5); V7 PQ fee 13 and voluntary removal 2 | Bad V6 binding; independently signed invalid note |
| Expired H601–602 | V7 Ironwood output and recovery (5, 0), same-block V7-to-V5 spend, later PQ spend | Old Script, anchor, nullifier, fee and deposit failures |
| Expired H603 | V5 common-message and [V7 per-site](../fixtures/nu8-acceptance/alt-spends.json) Sapling and Orchard spends against the same parent | V5 binding; V7 Sapling and Orchard signature failures |

The matrix is by adapter, not every possible product of fields.
V5 has Sapling/Orchard, not the V6 Ironwood wire; V6 and V7 coinbase
Ironwood recovery have distinct readers (`Economics.recoveryJob`). Only
V7 carries the deposit map (`Fees.Entitled`); the old claim instead checks
signed intermediates and both implicit credits (`Fees.LegacyTerms`).
Present zero-value actions still require proofs, signatures, binding and
ordered recovery. Empty bundles are not substitutes. See
`nu8_acceptance_stages.py` for required milestones, original jobs and
negative verdicts, and `nu8_acceptance_campaign.py` for retained operations,
cold replay and omission controls.

`nu8_acceptance_semantic.py` compiles an isolated change to both the
shared-budget predicate and its checker. Their correspondence still holds;
the fixed 350-vs-330 expectation distinguishes the result. Its history
probe supplies an H601 tree to H600 **only** as a separating stage input.
It changes the constructed leaf without a comparator and separately moves
reset ahead of the parent commitment check. The controls worker also
challenges actual PQ accounting, paired omission of a zero recovery, and
omission of a V5 verification job with its evidence. These shortened
consumers never issue tickets. Damaged replies, wrong optional comparisons,
projection mutations and identity failures are separate integrity checks.

The primary streams expired by H412. The separate `supplied-funded` control
changes the predecessor profile, not the historical evidence. At H600 it
checks credits of 12,500,002 deferred and 8,333,334 FDLDF zats, then restores
that **supplied** predecessor. Do not attribute those credits to primary
ancestry or confuse them with the independent funded lineage. Only the
controls executable exposes that basis or damages primitive
observations. Its late comparisons use alternative MMR roots recomputed with
the wrong pool cut or a premature reset. Receipt-association failures are not
cryptographic false results. The reader also compares each published state,
including every map value and retained header, with independent projections.
Note-tree calculations reconsume recorded compression and native whole-tree
comparisons. Modern component observations against the earlier H600–602 run
are corroboration, not modern-node admission, H603 conformance or a fresh
execution of that earlier binary.

### Experimental NU8 full transitions

Use a separately trusted **transition reader**. Authenticate the SHA-256 of
`reader.tar.xz` and its `treeSha256` via the trusted handoff or a reviewed
checkout, **not** from the evidence or its embedded adapter. Only then
extract the reader into a fresh directory. Check its exact file inventory
against `reader.json` and `manifest.json` (regular files, sizes and hashes).
`treeSha256` hashes the `members` map as sorted compact JSON and must match
`readerTree` in the matching external `transition.json`. Keep both sidecars
with their respective archives. Neither a second archive nor a matching
self-reported digest authenticates code. The reader base is
`526eaf014d99cc525524e49fd332eac098ed553f` plus the query-coverage changes;
never overlay this tree on the maintained worker. Do not execute evidence code.
From the trusted tree, with Python 3.11+ standard library:

```sh
python3 -B tools/nu8_transition_review.py verify /path/transition.tar.xz /path/transition.json
tar -xOf /path/transition.tar.xz matrix.json |
  jq -r '.observations[] | [.scenario,.candidateRevision,.domain,.status,.failure] | @tsv'
```

Detached verification relocates regular files, checks exact membership,
source and process bindings, and regenerates the comparisons and semantic
controls. It does not execute recorded programs or authenticate their
issuance. Success means the conclusions were reproduced, not that every
obligation passed. See `matrix.json` (`historyContract`, `obligations`,
`observations`, `historicalRegression`), `challenges.json` and
`evidence/{Campaign,Proofs/Zebra}` for actual exchanges.

**Origin.** The principal comparison is `configured_checkpoint_origin`.
The frozen contract requires independent construction through declared
verification routes, not full semantic revalidation of the checkpoint
segment. Both sides start with the same configured genesis and original
prefix. ZPOON replays the historical commands and retained primitive
receipts; the original expired profile receives its explicit pre-genesis
NU8 overlay. The selected Zebra v8.0.1 production router checkpoints
H0–105 from locally supplied hashes with PoW enabled. It performs real
checkpoint checks, not full transaction/contextual verification. The
mandatory cut precedes Canopy H106. H106 onward uses full `Request::Commit`,
not proposal, prepared-block or preverified-state admission. The stronger
`fully_verified_configured_history` is **blocked**, not inferred from a
matching suffix. `supplied` and `fault` are unpaired controls; a substituted
funded H599 profile cannot establish historical funding.

**Applicability.** The maintained qualification revision is
`338ad48f05b64fd8a4dcd9947481f7c3303144f5`. The reader reconsumes the
recorded audited worker and control sessions and their paired production
router sessions. No new builds, audits, admissions or mining are implied.
No transfer from other builds or
subsequent integration revisions. `Proofs/Build.json` binds the source,
features, locks, commands, Lean private artifacts and kernel audit. Under
`Proofs/Regression` the original H600 block at 1795818966 was permanently
rejected by `75404318` while Zebra deferred. At 1795818967 the identical
bytes were accepted by both. The maintained worker defers and then accepts;
neither historical session earns current credit. Component evidence under
`prior/` only corroborates overlapping originals.

| Sessions | Scope |
|---|---|
| `expired`, `cold`, `untraced`, `anchor`, `modern-spends` | Mixed V6/V7/V5/V7, genuine legacy and PQ scripts, earlier-in-block dependency, three shielded pools, old and per-site signatures, recovery, refusal and continuation. Cold reconstruction and trace-disabled negative/continuation use the same instrumented executable. |
| `isolates`, `a500` | Reordered dependency; invalid PQ signature; distinct, correctly signed same-kind spent coin; same-block and prior-chain Sapling duplicates; genuine V5 proofs moved to a parent lacking their anchors. Check actual error and prerequisite successes, then valid continuation. |
| `limit`, `coinbase`, `competing`, `a642` | 20,000 versus 20,001 sigops, seven-zatoshi coinbase removal, competing activation, variable difficulty, median and future times. |
| `funded`, `funded-cold`, `funded-competitor`, `fork` | Genesis-selected funding, V7 → V5 → V6 → V7, FDLDF/deferred credits, implicit claim, invalid binding and invalid note, branch divergence at H506 and restoration. |
| `supplied`, `fault` | Validated supplied-state, late operational failure, stale owner and valid continuation; no reference conformance credit. |

The old foreign-anchor, reused-input and repeated-nullifier fixtures
reach proof, input-kind and recovery failures, respectively. Replaying
the identical spent transaction can hit candidate output overwrite;
a re-signed distinct spender separates that case. No credit for the later
rule from an earlier failure. Unknown and erased error causes fail closed;
timeout aborts the session rather than becoming a consensus negative.

**Observation.** Exact raw, time and occurrence associations precede
comparison. A warm operation needs an earlier successful verification
and insertion for the same transaction, input/pool and production key.
The transparent key commits to both prior-output vectors. A checker alone
is not a Bonsai call: compare the callback message, public-key and
signature digests, signing context and verdict. The no-signature control
runs at the interpreter only. Delayed callbacks keep their original
request token. Shielded messages are observed at dispatch with the
bundle outcome; proof internals and recovery plaintext remain opaque.
`Proofs/Reference/closure.json` contains the exact overlay and compiler
closure. Production clocks use original observation times; trace-off
does not remove clock or state hooks.

The installed-state comparison includes the entire best-chain prefix,
chronological headers, pool balances, frontiers and history. Compare
independent per-header work to stored partial work **above** the observed
finalized tip. For the configured H505 fork, compare the longer H601
branch and shorter heavier H600, including invalidate/reconsider. The
external `nu8_selection` session at `3777438489099c7cff796eaa675ab3023712ad2c`
is reconsumed, not rerun or attributed to the maintained worker. Its
publications do not establish agreement on optional node preference.

Before reading reference replies, reconstruct the required finite query set
from the configured genesis, prefix and decoded suffix blocks. Bind every
historical Sprout/Sapling append receipt to its block and preceding frontier;
replay Orchard/Ironwood appends from empty. Resolve suffixes by parent hash,
applying each pool's commitments in transaction order, including rejected
branches. The matrix's `queries` records each original, parent, frontier
digest, commitments and resulting roots. Shared roots require one answer
per pool/key, not one per branch. Unknown parents or missing primitive
answers fail qualification; a reported empty unresolved list is insufficient.

Every paired state must answer exactly the derived outpoints (including
already-spent prefix outputs and all prospective creations and spends),
nullifiers, named anchors and computed roots. Check typed presence and
absence through rejection, continuation, detach and restoration. Genesis
outputs are absent; physically indexed unspendable scripts are distinct
from spendable coins. No private-map enumeration outside this footprint
is claimed. `challenges.json` records the rejection causes and resealed
session identities for the joint omissions and substitutions.
Creator version is derived, not stored. Gross fees are aggregated before
flooring 60%; NSM is excluded from issued supply. Shared SDKs, circuits,
test factories, retained provider receipts, compilers, instrumentation,
process recording and native truth remain assumptions. No public ancestry
or universal implementation equivalence is claimed.

**Fresh issuance.** Keep the clean maintained worktree in `$W/maintained`.
Stage the retained original profiles, prefix and deployment commands,
generation records, selector and historical receipts, and frozen regression
in `$W/worker` as in the manifest. `nu8_transition_isolates.py`,
`nu8_transition_anchor.py` and `nu8_transition_spent_pq.py` derive the
additional candidates with the fixture miner and Bonsai factory; keep
their `Proofs/{Isolates,Anchor,SpentPq}` receipts. Reuse the issued
nonces for exact replay. `$GEN` holds original fixture build provenance,
`$OLD` the historical component distribution. Use separate fresh build
directories. From the reader checkout:

```sh
(cd "$W/maintained" && python3 -B tools/nu8_acceptance_identity.py build \
  --workspace "$W/worker-build" --revision 338ad48f05b64fd8a4dcd9947481f7c3303144f5 \
  --evidence "$W/worker" > "$W/programs.json")
python3 -B tools/nu8_transition_build.py build "$REF" --zebra "$ZEBRA" --zips "$ZIPS"
python3 -B tools/nu8_transition_build.py test "$REF" "$W/worker/Proofs/Tests"
run() { op=$1; shift; python3 -B tools/nu8_transition.py "$op" --evidence "$W/worker" "$@"; }
for group in expired funded; do
  run prepare --group "$group" --originals "$GEN/originals"
  run candidate --group "$group" --producer "$W/maintained" --programs "$W/programs.json"
  run reference --group "$group" --reference "$REF"
done
run collect --programs "$W/programs.json" --producer "$W/maintained"
# For reconsumption start here with the immutable worker records. Collect only
# missing tree primitives once, from the independently selected local provider.
python3 -B tools/nu8_transition_review.py query-inputs --evidence "$W/worker" \
  --provider "$(jq -r .native "$W/programs.json")"
python3 -B tools/nu8_transition_review.py reader reader.tar.xz
python3 -B tools/nu8_transition_review.py issue --workspace "$W" --prior "$OLD" --generation "$GEN" transition.tar.xz
```

### Generated NU8 histories and semantic reduction

Use the maintained transition `worker` and its sibling `maintained` tree
above, not a supplied H599 snapshot. `--providers` names a private Cargo
build workspace (`target-1` through `target-4`); the issuer builds all five
current providers locked and offline, with the shielded verifier in release
mode and unchanged provider timeouts. The older `Proofs/Build.json` binds
only the retained core and primitive receipts. The modern build is the
locked, instrumented `modern-transition` directory above, **not** historical
Zebra. The following example uses fresh absolute output paths outside the
checkout, local fixture material only, and the standalone solver's Cargo.lock
beside its manifest. Keep that lock and the actual generated directory. The
seed fixes choices, not the winning solver thread or signature bytes.

```sh
nu8() { python3 -B tools/zpoon.py nu8-conformance "$@"; }
cargo build --manifest-path tools/nu8_suffix_miner/Cargo.toml --release --offline --target-dir "$GEN"
cargo build --manifest-path crates/bonsai-native/Cargo.toml --release --locked --offline \
  --features fixture-factory --target-dir "$GEN"
nu8 generate --inputs "$W/worker" --seed 20261224 --workers 2 \
  --miner "$GEN/release/nu8-suffix-miner" --factory "$GEN/release/bonsai-native" --output "$OUT/products"
python3 -B tools/nu8_acceptance_audit.py --output "$OUT/audits/Audits/Full"
(cd lean && lake build nu8_selection +Zcash.Experimental.NU8.Selection)
python3 -B tools/nu8_selection_audit.py --output "$OUT/audits/Selection"
fresh() { op=$1; shift; nu8 "$op" --inputs "$W/worker" \
  --reference "$REF" --providers "$PROVIDERS" --audits "$OUT/audits" "$@"; }
fresh run --generated "$OUT/products" --jobs 3 --output "$OUT/run"
# Alternatively exercise one observer deliberately, in its own mixed session:
fresh run --generated "$OUT/products" --challenge continuation --output "$OUT/continuation"
fresh run --generated "$OUT/products" --challenge authorization --output "$OUT/authorization"
# FAILED names a failed run or a challenge above; PIN authenticates its manifest.
fresh reduce --failure "$FAILED" --digest "$PIN" --budget 2 --output "$OUT/reduced"
# DIGEST is the new manifest hash printed by the reducer, not PIN.
nu8 replay --inputs "$W/worker" --evidence "$OUT/reduced" --digest "$DIGEST" \
  --archive "$OUT/reduced.tar.xz"
```

The reducer verifies the entire failed run and recomputes its plan, not just
a seed or a loose descriptor. `--budget 0` executes only fresh reproduction,
one new session per implementation. The reduced capsule includes the original
manifest and report under `initial/`, not the original run's raw streams.
Keep that run separately by `inputManifest`. Each experiment in the reduced
capsule has its own streams.
On another machine extract the retained-only archive into an empty directory
and point `replay` at it, without `--archive`. Authenticate the outer digest
and descriptor separately. Use the same trusted reader source, compiler
records and external input identities listed in `producer.json`. No archived
path is a command to execute. The archive contains raw requests, original
bytes, responses, audit/build records, plan, report and measurements, not
programs, upstream checkouts or the previous transition delivery. Use
`replay --output NEW` to reissue a report for one of the pinned reviewed
deliveries. The copy keeps the prior report/manifest pairs in `reviewed/`
(v1), `reviewed-v2/` and `reviewed-ordinary/` where applicable.
Every other member must still match its original receipt. `readback` names
the original producer, prior reader and current reader separately. This
does not re-execute a worker or change the provenance of the streams.

**Domain.** This is a leaf grammar, not arbitrary-chain fuzzing. H0–599
is replayed through the configured historical actor with retained primitive
receipts; the expired profile selects H600 before genesis. The other profile
has active funding from genesis. The paired production route checkpoints
H0–105 with PoW and uses full Commit thereafter. No public ancestry, fresh
verification of every historical primitive, or enumeration of private maps
is claimed. Suffixes have 1–4 transactions per block and at most eight
acceptance commands. Distinct equal-work H600 siblings race in both arrival
orders. The selector checks first reception, not completion order, including
deferral, duplicate reception, foreign bytes, detach and repeated-tip tickets.
The reference commits both children separately; it has no matching selector
or operational fault API.

Each `nu8-leaf-v1` choice uses SHA-256 of the revision, a zero byte, the
unsigned 64-bit big-endian seed and the named ASCII field, reduced modulo
its range. The split is 1–7 zats (8–14 on sibling two), tag 1–15, padding
1–3 NOPs, header delay 1–30 s and recheck delay 1–7 s. No split output is
spent. Only the V7 H602 spend consumes the H601 PQ coin (shared index 1,
local index 0); fee 13 and removal 2 stay fixed. A public fixture key signs
the newly derived digest, then a different message, with identical transaction
effects. Both originals are committed and mined separately. H603 changes
only the V6 reward and time on the original chain; shielded proofs, anchors
and witnesses are reused only with identical consuming fields and parents.
The live H600 variant changes time, not the funded source transaction. No
new note proof is needed or credited. The independent projections check the
ordered spent/created inventory, pool effects and history, reserve recurrence,
recovery, both lockboxes, consumed sites, queries fixed from original bytes,
and cache provenance. The native/local option changes Bonsai only. These
workers use the actual SHA/BLAKE providers; the opt-in historical concrete
BLAKE actor below is a separate component, not a switch on these workers.

The retained curated core supplies other activation heights, a heavier
shorter fork, anchor and signature separators, near-limit controls and
supplied/operational cases. The maturity, wrong-kind, duplicate-spend,
exclusive funding endpoint and successor component expectations are not
new authorized histories. Existing discrepancies retain their selected
dispositions. Read `report.json` by lane, origin and stage. Event counts
are not cost bounds; timing includes orchestration and reader work. No
generator failure or discarded case gives coverage.

**Observation ownership.** `events` contains native command results with
`publicationGeneration` and primitive calls with `attemptGeneration`. Join
calls by `session`, `attemptGeneration`, `rawSha256`, `stage`, `site` and
zero-based callback `ordinal` within the site. Transparent sites are
`[family, transaction occurrence, local input]`, shielded sites are
`[pool, transaction occurrence, role, index]`. Ordinal is not the script
opcode ordinal. A stale command or detach need not have an attempt. Do not
join calls on the resulting generation or infer validator cost from timings.

**Failures.** A failed comparison exits nonzero and preserves a classified
report. Only semantic disagreement on the H602 continuation's typed inventory
or the failed PQ callback's message in `mixed` is reducible. Missing evidence,
harness errors and operational failures do not establish either predicate.
An unsafe interruption stops that session; `availability` distinguishes
partial streams, absent frames and unexecuted sides. Inspect raw captures
even if a build or integrity failure prevents sealing. A successful detached
readback confirms the report, not a successful experiment.

For ordinary failures see `failure.observations.adjudication`: `affected`
identifies the reporting side(s), `failed` names the differing field, and
`healthyRequest` and `healthySites` identify the checked positive transition.
A typed-inventory discrepancy can affect native, local, both candidate
modes, or Zebra alone. A joint candidate/Zebra discrepancy is unsupported,
even if the stale inventories agree. The reader retains the evidence and
reports `unsupported joint candidate/reference inventory discrepancy` without
witness or reduction credit. It does not vote among reporters.
For supported disputes the reader checks the other state coordinates, uses the child
inventory projected from the original transactions and checked predecessor
for installed queries, and checks reapplication independently. A wrong PQ
message does not exempt the callback's owner, key, signature, result or cache
context. Neither discrepancy excuses a missing healthy verification site or
a foreign request. Multiple unrelated errors do not earn reduction credit.

After decoding, refusals and successes must report the same source-derived
identity fields: the configured NU8 branch at the child height, block hash
and parent, and every ordered transaction's original bytes by length and
digest, version, branch, transaction and authorization IDs and signed removal
balance. The last is V7's NSM delta (zero if absent), zero for V5/V6.
This check precedes refusal-site adjudication, including with tracing off.
It does not require successful spending or balanced economics. A codec
refusal has no decoded identity.

`--challenge` tests just one predicate on a copy: substitute the pre-rejection
inventory at healthy continuation, or associate the failed callback with the
other signed message. Credit requires clean full comparisons on the unmodified
streams. `challenge-detected` is not a validator defect. Without that flag the
same classifier observes actual discrepancies without injecting anything.

The budget counts attempted proposals after mandatory reproduction. First
prune unrelated commands and detach/reapply; only then try the pre-issued
one-output, zero-delay pair with new signatures, commitments and work.
Acceptance requires the same property, affected sides, occurrence and
prerequisite, and a strict lexicographic decrease in commands, transaction
occurrences, original bytes and summed header seconds. Freshness follows
the required signing messages, signatures and originals; a consistently
wrong reported message need not change. The fixed prefix, H600–601, failed H602 and
healthy H602 are required. No global minimum is claimed. A lost distinction
or stage change rejects the proposal; timeout or incomplete evidence blocks
it. Both stop this dependent sequence. `report.json` checkpoints `last`
before the next attempt, accounts for unattempted proposals and distinguishes
unstable reproduction (no new witness) from successful shrinkage.

### Generated NU8 branches, deployments and private replacement

`nu8-branches-v1` extends `nu8-conformance` on the experimental line. The
default generator remains `nu8-leaf-v1`. The recipe fixes a six-lane
matrix, not a random pass threshold. Choose a seed **before** validation
(the bounded campaign uses `20261225`); a different seed and fresh output
directories give an additional experiment, not a replacement for a missing
lane. Keep `generation.json`, all factory replies and the mined bytes.
The seed is not a replay token.

| Obligation | Retained coverage | New original or execution; required observation |
|---|---|---|
| Shielded | Leaf reuses proofs; curated recovery and refusal controls | H426 Sapling and H483 Orchard notes spent at H603, internal Orchard change, permitted Ironwood output, per-site V7 messages; wrong binding and installed retry |
| Dependencies | Up to four transactions, generated PQ pair | V6/V7/V5/V6/V5/V7, H601 across H602, same-block split and merge, legacy indices 0–1 and PQ 2–3; refuse the second PQ site |
| Schedule | Curated alternate deployments, not generated rewards on them | H500 and H642 replay their own configured genesis; shifted shares, exclusive end H502, wrong target and missing reserve reissuance, mixed continuations |
| Publication | Two arrival orders at H600 | H506 historical divergence, H601 versus heavier H600; H603 shielded versus typed state, 7,201-second deferral, tie, detach, private revalidation, stale tickets and retry |
| Limits | Curated negatives and late operational failure | 20,000 versus 20,001 sigops with both PQ sites and legacy checks; separately block private replay at one step and complete it at two |
| Modes | Serial leaf; separate parallel corpus | Six serial/Commit pairs, isolated widths 1/2/8 on notes and chain, width 2 on limits, local Bonsai width 2 on notes and chain and serial on chain, serial/width 2 publication |

**Build and run.** Use the absolute `W`, `REF`, `OUT`, `PROVIDERS`, `GEN`,
`nu8` and `fresh` from the generated-history example, including the same
audits, historical vendor, pinned Cargo caches, miner and Bonsai factory.
Keep the historical prover dependencies in a dedicated release directory;
`RAND_010` must name its `rand` **0.10.3** rlib (check the matching `.d`
source path), not another release in that directory. The two fixture
factories use only the public test material. The acceptance provider is
built without `fixture-factory`.

```sh
cargo build --manifest-path crates/offline-native/Cargo.toml --release --locked --offline \
  --no-default-features --bin historical-canopy-reference --target-dir "$OUT/prover"
DEPS="$OUT/prover/release/deps"
RAND_010=$(grep -l '/rand-0\.10\.3/src/' "$DEPS"/rand-*.d)
RAND_010="$DEPS/lib$(basename "$RAND_010" .d).rlib"
sh tools/nu8_suffix_spends_build.sh "$DEPS" "$RAND_010" "$GEN/release"
cargo build --manifest-path crates/shielded-native/Cargo.toml --release --locked --offline \
  --features fixture-factory --target-dir "$GEN"
nu8 generate --broader --inputs "$W/worker" --seed 20261225 --workers 3 --parallel 2 \
  --miner "$GEN/release/nu8-suffix-miner" --factory "$GEN/release/bonsai-native" \
  --shielded-factory "$GEN/release/nu8-suffix-spends-factory" \
  --ironwood-factory "$GEN/release/shielded-native" --output "$OUT/signed"
# Smallest controlled example: clean serial acceptance + Commit, fault, retry.
fresh run --generated "$OUT/signed" --challenge shielded --output "$OUT/shielded"
PIN=$(shasum -a 256 "$OUT/shielded/manifest.json" | cut -d' ' -f1)
fresh reduce --failure "$OUT/shielded" --digest "$PIN" --budget 1 --output "$OUT/shielded-reduced"
# Repeat this pair with publication in place of shielded for private replacement.
# Only this separate run exercises the full matrix:
fresh run --generated "$OUT/signed" --jobs 3 --output "$OUT/core"
```

The four note siblings consume five fresh proof objects (three Sapling,
one Orchard and one Ironwood). The fee and shielded effects stay fixed.
Collapsing the transparent split changes all eight signing messages:
the smaller payment is constructed, signed at every site and mined up
front. Each negative swaps only the Orchard binding, retaining the TxID
but not the authorization root or proof of work. Counts include prescribed
dummy sites; no Sapling coinbase, new Orchard deposit or fresh coinbase
recovery is claimed. The mixed siblings share the unchanged signed
transactions; static sigops padding changes the coinbase, not the inputs.

`--challenge shielded` and `--challenge publication` each forward actual
native verification and reverse a single otherwise successful Orchard
binding verdict **before** the candidate collector. They require a clean
production positive, intact incumbent and successful retry. The former
shrinks the signed payment; the latter drops unrelated announcements,
not any block, ancestor, failed private step or retry. A budget of one
counts one proposal **after** fresh reproduction. Neither experiment
proves a defect or global minimality.

**Reader only.** Extract the trusted source, histories (sibling `worker`
and `maintained`) and selected run directories into empty locations.
Authenticate the archive and manifest digests from the independent index.
From the matching source root, with Python 3.11+ and no producer binaries:

```sh
python3 -B tools/zpoon.py nu8-conformance replay --inputs "$W/worker" \
  --evidence "$RUN" --digest "$MANIFEST_SHA256"
```

The reader reconstructs dependencies, messages, profiles, reached checks,
state and continuation from retained records. It does not re-prove, mine
or rerun native verification. Producer identity is distinct from reader
identity. Candidate genesis replay uses retained historical primitives;
production checkpoints H0–105 with proof of work and uses full Commit
afterwards. Query coverage is finite. The preactivation alternative
re-mines identical bodies on another clock: history and work diverge
before activation, coins and balances differ at the published tips.
Production checks branches, not fork choice, tickets or provider faults.
SDK, proving, verifier and primitive implementations are shared boundaries.
There is no full-history local Pallas or aggregate-only publication mode.
`timing.jsonl` and the task schedules measure these runs and speculation,
not a consensus rule, throughput result or universal latency bound.

**Broader regression gate.** With the reviewed bundle extracted into
`$BUNDLE` (`histories/worker`, `histories/maintained`, `core`, `shielded`,
`publication` and both `-reduced` siblings), use a shielded run issued by
the matching current source as `$SMOKE`. No executable from a capsule is
used. From the current source root, on a host supporting Python `fork`:

```sh
env -u PYTHONPATH python3 -B tests/nu8_broader_gate.py \
  --bundle-root "$BUNDLE" --challenge "$SMOKE"
```

This runs the branch, mixed, shielded, fork and five deployment controls
(`NU8_DEPLOYMENT_INPUTS` is `histories/worker`), then the recorded-capture
driver regressions. Missing fixtures and skips fail the gate. The original
five manifest pins admit only detached comparison against the prior source;
they do not authorize a fresh reduction under different producer sources.

Independent acceptance modes and Commit are captured before comparison.
A failed capture is never resumed. A failed baseline leaves paired checks
unavailable, not passed. A sealed `failed` result can be read back; an
ordinary discrepancy has no controlled reduction predicate. Producer drift
or corrupt generation instead stops issuance without a qualification seal.
A changed, well-bound target is nonmatching; malformed or unassociated
evidence blocks reduction. Neither replaces the last reproduced witness.
`replay` success means the recorded result was reconstructed, not that the
experiment passed.

### Experimental NU8 parallel authorization and SpendAuth

Use the configured NU8 profiles and `products` directory from **Generated
NU8 histories** above. Use absolute paths to the five source-matched runtime
roles, not the fixture factory. Build outside the source tree where indicated.
The acceptance and selection workers are still serial by default. Put
`--parallel N` **before** the ordinary worker options (`N` from 1 to 8).
Width one still isolates workers; it is not the reference implementation.

```bash
(cd lean && lake build nu8_acceptance nu8_acceptance_controls nu8_selection \
  nu8_transport_worker nu8_parallel_faults nu8_parallel_scripts \
  Zcash.Runtime.NU8ParallelCost Tests.NU8ParallelClosure Tests.NU8ParallelPlan Tests.NU8SpendBatch \
  Zcash.Meta.CompilerLowering)
bin=$PWD/lean/.lake/build/bin
providers=(--sha "$SHA" --blake "$BLAKE" --native "$NATIVE" --pq "$PQ" --shielded "$SHIELDED")
originals=(--inputs "$W/worker" --products "$OUT/products")
python3 -B tools/nu8_parallel_audit.py --output "$OUT/audit"
python3 -B tools/nu8_parallel_history.py run "${originals[@]}" --out "$OUT/exact" \
  --worker "$bin/nu8_acceptance" --controls "$bin/nu8_acceptance_controls" "${providers[@]}"
python3 -B tools/nu8_parallel_selection.py run --inputs "$W/worker" --out "$OUT/selection" \
  --selection "$bin/nu8_selection" --workers 4 "${providers[@]}"
python3 -B tools/nu8_transport_integration.py --evidence "$W/worker" --out "$OUT/transport" \
  --parallel 2 --worker "$bin/nu8_acceptance" --test-worker "$bin/nu8_transport_worker" "${providers[@]}"
"$bin/nu8_parallel_faults" --model
python3 -B tests/test_nu8_parallel_faults.py "$W/worker" "$SHA" "$BLAKE" "$NATIVE" "$PQ" "$SHIELDED" "$OUT/faults"
python3 -B tools/nu8_parallel_scripts.py vectors --legacy-requests "$LEGACY_REQUESTS" \
  --legacy-native "$NATIVE" --pq-native "$PQ" --out "$OUT/scripts"
```

For the no-native public client, take a block and its actual installed
predecessor, not an after-image or an arbitrary transaction list:

```sh
PYTHONPATH=tools python3 -B - "$OUT/exact/older-native-serial" <<'PY'
from pathlib import Path
from sys import argv
from nu8_parallel_model import plan
from review_transport import load
r = Path(argv[1])
p = plan(load(r/'2.request.json')['blocks'][0], load(r/'1.json')['observed'])
print(p['status'], p['binding']['sourceSha256'], {f: len(xs) for f,xs in p['jobs'].items()})
PY
```

`plan` is conditional demand, not preflight or a validation result. The
paired reader also runs `project` on the checked trace. Compare
`models.models.individualIllustration` with
`futureLowerActionProofCoefficientOnly` in `comparison.json` **per attempt**:
both price the same original jobs. Work, critical path and bounded waves
are illustrative units, not clocks. A changed format or circuit requires
new supported-source claims and regenerated inputs.

The plan in Lean retains the entire owner and dependent job. Coin and
nullifier resolution, effects, roots and publication keep their existing
order. Within a family, each VM executes its own continuations; each bundle
has a separate exchange. Recovery waits for successful bundle decoding,
not authorization. The owner joins in source order, drains the last wave,
and stops further dispatch at the logical cut. No pending queue or in-attempt
retry. The prepared source, admitted request buffers and per-site metadata
remain live; allow up to a wave of isolated workers and response buffers
in addition to the logical retention cap. An abandoned external session
must be reaped by its supervisor. Deadlines, request/response caps and
worker counts are operational, not deployment limits.

The serial shielded process must finish before the collector checks the
whole response inventory, framing and request echoes, then decodes evidence.
Authorization is a separate check. An isolated bad echo or malformed line
does not end dispatch: the combined process can still fail. A process
refusal or aggregate byte overflow can close the cut. In contrast, a VM
negative closes that input prefix even if a speculative provider fails.

The one-shot and historical script supervisors retire their private process
groups before releasing the leader PID, including after a valid response.
This requires same-credential descendants that stay in the group. It does
not contain session escape or forcible destruction of the supervisor.
Use `python3 -I -S -B tests/nu8-acceptance/Transport.py -v` on the target host.

`NU8ParallelIO.reconstruction` derives the reached stores and public result
from entered IO calls. `NU8ParallelIO.accepted` additionally needs the
original fidelity and provider truth assumptions. The comparison fixes
owner, source, realizations, operational quotas and coin reporting. It
assumes authentic task handles, per-input VM outcomes and counter readings,
line-independent raw shielded process behavior and a fixed recovery exchange.
It does not assume equality of collected families. Caught failures are
values. A client that cannot return an IO result needs separate availability
and supervision; the theorem does not prove OS progress, native cryptography
or equality of contention-dependent timeouts.

`NU8ParallelCost.physical` accounts for the joined wave, including retired
and suspended tasks. A lost prefix reserves its full input allowance;
reported events need not equal issued requests. The output bound counts
shielded response bytes, not total memory. `private_prefix` follows the
selected ticket and successful rewind through the failing edge. Run
`(cd lean && lake env lean Tests/NU8ParallelClosure.lean)` for the public
types, consumer and axiom lists.

Use separate extracted directories for the original selection (`$PRIOR`)
and the closure capsule (`$FIXED`). Run from the **separately authenticated
reader source**. Do not overwrite the issued sources in either extraction.
Select the closure manifest hash independently. Readback does not launch a
native process or rerun the kernel audit.

```sh
python3 -B tools/nu8_parallel_closure.py "$FIXED" \
  --prior "$PRIOR" --manifest-sha256 "$CLOSURE_MANIFEST"
NU8_PARALLEL_REVIEW_BUNDLE="$PRIOR" NU8_PARALLEL_CLOSURE_BUNDLE="$FIXED" \
  python3 -B tests/test_nu8_parallel_closure.py -v
NU8_PARALLEL_REVIEW_BUNDLE="$PRIOR" python3 -B tests/test_nu8_parallel_fault_review.py -v
python3 -B tools/nu8_parallel_precedence.py check --prior "$PRIOR" --out "$FIXED/evidence/precedence"
```

The precedence reader checks reached events against the original block and
predecessor, including zero-call inputs and the PQ and recovery paths. A
matching published state does not establish that the work was done. Issued
tasks must also match the source sites, byte and operation counts, barriers
and drained waves. The interrupted VM probe counts events **before** the
unanswered invocation, not a successful receipt. The closure controls select
new seals for contradictory records on ordinary copies. They require a
semantic refusal at the `accounting`, `lifecycle` or `inventory` stage, not
an archive or source mismatch.

For fresh runs, `nu8_parallel_precedence.py run` takes the same `--prior`,
a new `--out`, `--identity` pointing to an original unprojected execution
identity with reachable release providers, `--worker "$bin/nu8_acceptance"`
and `--vm-worker "$bin/nu8_parallel_faults"`. For the distinguishing control,
build `nu8_acceptance` in a separate copy of the original source and use
`nu8_parallel_counterexample.py --source "$COPY" --prior "$PRIOR" --identity "$IDENTITY" --out "$OUT/reviewed"`.
Never build in a sealed selection.

Selection records encoding, send, replay/read and per-command wait/decode times;
a publish round trip includes private revalidation. Task intervals show
overlap, not simultaneous CPU use. No network throughput follows.

Only after the individual comparisons pass, run the separate primitive client:

```bash
cargo build --manifest-path tools/nu8_spend_batch/Cargo.toml --release --locked --offline --target-dir "$GEN"
python3 -B tools/nu8_parallel_batch.py run "${originals[@]}" --paired "$OUT/exact" \
  --out "$OUT/spend" --binary "$GEN/release/nu8-spend-batch" --individual "$SHIELDED"
python3 -B tools/nu8_parallel_batch.py check "${originals[@]}" --paired "$OUT/exact" --out "$OUT/spend"
python3 -B tools/nu8_parallel_selection.py check --inputs "$W/worker" --out "$OUT/selection"
```

This consumer selects one V7 Ironwood `PostNu6_3` job at a time. It
compares original `actionSignature` arguments and independently checked
wrong-message **primitive** controls, not mined invalid blocks. The reader
joins the full original request and ordered members to the checked history;
a digest or an untrusted JSON echo alone cannot establish that association.
Proof and binding remain individual. The locked `halo2_proofs` 0.4.1 outer
batch takes nested instances per proof and a common parameter/key pair at
finalization. Neither that separate randomized statement nor a single-bundle
proof bridge justifies batching here.

`audit` runs the real `reddsa` 0.6.1 RedPallas aggregate **and** every
individual check. Individual results decide; disagreements are diagnostics.
`conditional` can omit individual calls only on a positive aggregate.
`SpendBatch.Execution.accepted_v7_member` requires authentic native
evaluation, correct encodings, key/domain, message and equation correspondence,
and no erroneous aggregate acceptance for every certified chunk. Its result
is conditional, not a per-member execution receipt. Frozen inputs precede
fresh OS randomness. The pinned sampler consumes two 64-bit words per
encoding-valid member; the adapter refuses zero or repeated draws within
the group. It trusts OS freshness across groups; the recording exposes
neither random coins nor a numeric security guarantee. The integer
cancellation examples in `Tests.NU8SpendBatch` are bookkeeping models,
not cryptographic forgeries. A failed chunk requires one ordered individual
pass, or an operational refusal if quota is insufficient. At most one
aggregate inclusion and one individual visit per member, never cross-group
fallback. No randomized result enters block publication.

### Experimental NU8 economics

`Zcash.Experimental.NU8.Economics.prepare` and `staged` take the parent,
original block and operational context from `Acceptance.Scope`. Supply
the scoped recovery replies to `finish`. Use `checked` or `checked_staged`
for the independent `Transition`, and `finish_sound` for its indexed
original-field, coordinate and conservation results. No caller selects a
funding map, coinbase subsidy or after-ledger. The output is not a block
authorization or a state publication.

The target is `decisions/modern-conformance.json`. The historical parser
revision remains a separate cut identifier. The configured comparison
overrides only NU8 at height 600; the original streams have expired there.
The identified research profiles in `fixtures/nu8-economics/` distinguish
H3 redirection, a still-direct earlier stream, activation at the exclusive
end and a small-subsidy schedule. These are supplied cuts. `history` is
different: the funded profile is selected before genesis. Its last seven
appended direct recipients repeat P2PKH recipient 32, not the supplied
funded cut's P2SH recipient. None is a public deployment.
A committee removal counts only as an actual ZIP 233 transaction. No new
seed, automatic debit, fallback address or FDLDF withdrawal is enabled.

`Source.accounting` separates issued money (including both lockboxes) from
reserve. `History.conservation` preserves the initial signed supply gap;
`History.supply` additionally consumes a historical seed certificate.
V7 gross turnover is not an extra rejection condition. Earlier qualification
results that classified it as unsupported describe the old domain only.
The SHA interpretation, soundness
of successful staged SHA replies, and Ironwood operation meanings other
than the two locally replayed BLAKE2b-256 calls remain explicit. Native
invalid-note rejection also relies on the selected SDK's failure behavior.
Policy, signature, proof, ancestry and installation checks remain separate.

#### Economic closure matrix

| Evidence | Claim and boundary |
|---|---|
| Proved | [Arithmetic decision](nu8-source-inventory.md#modern-monetary-stages-configured-nu8-only). `Fees.blockDeltas_iff` and `poolLoop_iff` establish signed changes from zero and one checked installation. `Coins.economicSettle_iff`, `Economics.assessment_iff` and `settlement_iff` connect source rows to settlement. `Source.coordinates` includes `EconomicPoolSteps` and both issued ranges. `Source.accounting` derives the signed recurrence. `axioms.log` records full types, axioms and private/runtime dependencies, including preparation, supported completeness, `checked`, `checked_staged` and the history laws. |
| Standalone execution | Reproduced 113 reviewed outcomes before repair. The new 129 comparisons use original buffers, pure and staged execution and real recovery where applicable. The M+2 discriminator uses the same block with an untouched backing coin; M−1 and reserve 19,985 are installed **economic results**, not proof of ancestry. The signed ±M cancellation cases exercise monetary staging without assuming note backing or authorization. |
| Component and schedule | Repeated and distinct obligations compete for actual ordinal-zero outputs in `Tests.NU8EconomicsPayouts`. The active research group has only one direct stream (ID 2; ID 3 is deferred), so multiplicity is not a full-block claim. Activation at 636 has no extension; heights 636 and 637 preserve an existing 7. At 8000, scheduled subsidy is zero and reissuance supplies 8 or 12: payments round to (0,0) or (1,0) for V5/V6/V7. An explicit wire zero is rejected. |
| Retained and replayed | `joined/` preserves the old controller observations, including the distinct supplied funded parent, reconciled H603/cold/detach run, historical audit and 38-file overlay on the reviewed source. The original controller did not run on the repaired tree. The new probe rechecks all ten old economic requests and compares entire replies. Reuse requires the exact original identities, not merely a match in totals. |
| Fresh production controller | `live/` contains two funded sessions, all switch inputs, outputs and PQ traces. H601: V5 coinbase, gross fee 7, payout 83,333,352. H602: separately signed V6 coinbase, gross fee 13, removal 2, transparent 83,333,350 and Ironwood [0,5]. Both add 12,500,002 deferred and 8,333,334 FDLDF. The one-unit V5 deficit fails preparation; the binding fault fails authorization; the independently signed invalid note fails recovery. Check nonpublication, retries, cold replay, detach, competition and restoration. Standalone adapted V6 ciphertext is **not** this authorization witness. |
| Combined proof | `live/integration/KernelAudit.lean` and its log trace the production caller through staged checking, authorization and `child`. `child_writes` proves `Writes.ledger`; `Execution.sound`, `validateM_sound`, `Source.conservation`, `Chain.money` and `accept_history` connect installation to history under their stated premises. The exact combined source is `source/current` overridden by `evidence/live/overlay`, restricted to the source map in `live/identity.json`, not a claim about a clean controller commit. |
| Adversarial | The original five mutants remain three targeted proof kills and two executable kills. In `paired/`, changed Fees and Coins predicates agree with the wrong executable. `settleBy_iff`, `settle_iff` and the unchanged extracted `settlementRows_iff`, `economicSettle_iff` compile; no downstream transfer proof is claimed. Both routes lose 8,333,334 issued units on the frozen funded block and preserve the expired control. |
| Conditional | No kernel, native or cryptographic rerun by the detached reader. It checks retained bytes, source identities and associations. Build provenance, primitive truth, historical representation and external dependencies remain conditions. No public ancestry, fork selection, supply-seed gate or general source-to-executable proof. |

From a trusted checkout, detached verification needs Python's standard
library and Git (for checking the source delta in a temporary directory).
Use the sidecar and the four reader modules `nu8_economics_{review,reconsume,repair,live_check}.py`
plus both `nu8_economics_{joined,live}_inventory.json` files from that checkout.
No archive-supplied program should be run.

```sh
python3 -B -S tools/nu8_economics_review.py --verify "$ARCHIVE"
python3 -B -S tools/nu8_economics_review.py --challenge "$ARCHIVE"
python3 -B -S tools/nu8_economics_reconsume.py --reviewed-controls "$ORIGINAL"
```

For a new local run use the pinned toolchains, registry inputs and vendor
checkout. `NU8_ZIPS` and `NU8_ZEBRA` name the two Git checkouts at
`decisions/modern-conformance.json`. The fixture factory uses only public
test inputs. `ORIGINAL` is the reviewed `df53e149` capsule; `BASELINE`
contains its pre-change `baseline.json` and reproduced `observations/`.
Preserve those observations and the two frozen funded/expired V7 cases
under `artifacts/nu8-economics/cases/` before running the paired challenge.
The new output directory is `artifacts/nu8-economics-repair`.

```sh
python3 -B tools/nu8_economics_qualification.py
python3 -B tools/nu8_economics_import.py "$ORIGINAL" "$BASELINE"
python3 -B tools/nu8_economics_reconsume.py --reviewed-controls "$ORIGINAL" > "$OUT/reviewed-challenges.json"
PYTHONPATH=tools python3 -B -c 'from pathlib import Path; import nu8_economics_coupled as m; m.run(Path.cwd(), Path("artifacts/nu8-economics-repair/paired"))'
```

For the combined run, use the audited external controller checkout, its
funded mining records (`FundedPrefix` and `FundedPrefixSuccessors`) and
the campaign's `LivePrefix`, `LiveFixtures`, `MixedFixtures` and
`ShieldedFixtures`. Original suffix bytes also occur in the switch requests.
Build `Zcash.Experimental.NU8.Acceptance`, `Zcash.Runtime.NU8AcceptanceProbe`
and `nu8_acceptance` there. Run the retained audit from that checkout's
`lean/` with `lake env lean "$OUT/live/integration/KernelAudit.lean"`.
Record fresh source/companion identities with the controller audit's
`inventory(FULL_MODULES)`. Do not reuse hashes for rebuilt artifacts.

```sh
python3 -B tools/nu8_v6_coinbase.py --height 602 --payout 83333355 --factory "$FACTORY" --output "$RUN"
cp "$RUN/receipts.json" "$OUT/live/factory-rerun.json"
python3 -B tools/nu8_economics_live.py run --controller "$CONTROLLER" --qualified "$QUALIFIED" --prefix "$MINED" \\
  --worker "$WORKER" --sha "$SHA" --blake "$BLAKE" --native "$HISTORICAL" --pq "$BONSAI" --shielded "$PRODUCTION"
python3 -B tools/nu8_economics_live.py compare
```

`freeze` checks the fresh joins and writes a **new** live inventory only
when no inventory exists. Sessions, companion hashes and program identities
belong to one run. Compare new results independently; never replace the
trusted inventories to make a review pass. After reviewing and committing
the selected sources and inventories use `nu8_economics_qualification.py
--seal`, then `nu8_economics_review.py --pack "$ARCHIVE"`. Executables,
compiled companions and large mining campaigns are excluded.

### Experimental V7 fees and voluntary removals

`fees-nsm` is an opt-in accounting check on an ordered manifest, not an
upgrade, full block parser or installation path. Use the same checkout,
reviewed contract and fresh successful `zip219` and `v7-shielded` runs as above:

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/fees" fees-nsm \
  --expected-contract-digest "$REVIEWED_CONTRACT" --zip219-output "$RUN/zip219" \
  --shielded-output "$RUN/shielded"
```

`fees-transparent-boundary` joins the shared transparent probe to the fee
batch at the same original `bytes`, `start` and `limit`. Legacy output, PQ
output, PQ input and mixed inputs must project with the specified records,
then fail at exactly `transparent`. The next fee response in that invocation
must match the entire healthy conditional result. These are cross-checks of
the fee corpus, not extra transactions. The detached reader recovers both
streams, the original build receipt and the ordered observations. An isolated
mutation treats projection as accounting support; the four typed witnesses
must then produce the independently computed (incorrectly admitted) results.

From `lean/`, the compiled probe accepts JSON lines (16 MiB per invocation):

```sh
.lake/build/bin/fees_nsm_probe < "$RUN/fees/fees-requests.jsonl"
```

The build pins the embedded `profiles/configured-regtest-nu7.json` literal
using Python's standard-library SHA-256. At launch the probe requires an
exact byte match at `../profiles/configured-regtest-nu7.json` and decodes
only the embedded copy. Drift stops the process before any request, not
at a monetary rejection stage. Stderr identifies the base SHA-256 and the
two permitted bound-mode overrides; stdout contains only response lines.
The qualification gate independently checks the file hash and exercises
a changed reissuance height, restoration and a stale label in both cuts.
These are runtime checks, not consequences of the Lean theorems over a
supplied consensus.

At `mode=declared` supply one `source` with lowercase hex `bytes` and decimal `start` and
`limit`. This checks V7 map fields only. `legacy` consumes a V5/V6 source,
height and ordered `previous` outputs. `bound` consumes `context`, seven
issued `balances` (transparent, Sprout, Sapling, Orchard, Ironwood, deferred,
FDLDF), separate `reserve`, a `funding` expectation and `transactions`.
Each occurrence has `ordinal`, `source` and `previous`. Previous outputs use
the original wire-order `txid`, `index`, `value`, hex `script` and `created`
height strictly before the candidate. This parent-only domain does not
resolve same-block spends. Numeric transport is canonical decimal strings.

The configured-regtest-NU7 research overlay carries its **base** SHA-256
(`context.profile`), source revision, explicit `activation`, `maxSubsidy`,
supplied parent identifier, parent height and successor height. The expected
funding cut repeats that identity and names `fees-and-fields-only`, derived
subsidy and the complete
ordered lockbox map. A scaled maximum subsidy is a model parameter, never
a network setting. See [amount authorities](nu8-source-inventory.md) and
the [public consumer](../examples/downstream/FeesNsm.lean).

A `conditional-accounting` result includes the original request, each
physical release/deposit pair and prefix, signed map entries with byte spans,
gross and voluntary amounts, subsidy and reserve stages and outstanding
obligations. Coinbase pays no fee; its positive collection is in the
original delta map. Errors carry the failed stage only. Transparent V7
effects, unknown mechanism scope and stale expectations cannot produce a
proposal. `fees-evidence.json` distinguishes the original historical
observations, independent models, synthetic V7 inputs, target-stage
mutations and integrity controls. No result authenticates a supplied parent,
wallet, recovery, funding recipient, authorization or history.

### Configured NU8 cutoff

`verify --suite bounded` requires `nu8-capability-boundary`. Its projected
worker runs the original configured NU7 prefix through H481 under three
separately identified profiles: H482 scheduled, omitted, and explicit null.
The next step in the scheduled worker refuses a repeat of the original H481
block, including its H481 coinbase height. The runner **does** project the
bytes first; it must dispatch no jobs after that projection, retain identical
snapshot components, and have no work to finalize.

The pinned native adapter independently verifies the continuation from its
pre-Canopy checkpoint and refuses at H482 before candidate verification.
Malformed hex, malformed block bytes, and the original H481 candidate all
exercise the native boundary without entering the accepted corpus. The
compiled raw mixed probe uses a separate supplied state at H600: the same
malformed bytes are truncated below that cutoff and refused as `nu8` at and
after it, with no SHA/BLAKE exchanges. H601 is not an accepted-history claim.

To run only this gate with the provisioned historical inputs on Linux,
rebuild both zcashd adapters from the current `adapter_common.hpp` against
their pinned SDKs, then run:

```sh
ROOT="$PWD"
cargo build --offline --locked --release -p xtask -p zebra-oracle \
  --bin xtask --bin blake2b256-batch
cargo build --offline --locked --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference
(cd lean && lake build historical_worker historical_nu8_raw_probe)
TOOLCHAINS=$(PYTHONPATH=tools python3 -B -c 'import json, zpoon; print(json.dumps(zpoon.toolchain_identities(native=True)))')
python3 -B tools/qualification.py --root "$ROOT" --output "$RUN/nu8" nu8-capability-boundary \
  --runner "$ROOT/target/release/xtask" --worker "$ROOT/lean/.lake/build/bin/historical_worker" \
  --raw-probe "$ROOT/lean/.lake/build/bin/historical_nu8_raw_probe" \
  --canopy-adapter "$ROOT/crates/offline-native/target/release/historical-canopy-reference" \
  --history-blake2b "$ROOT/target/release/blake2b256-batch" \
  --inputs "$INPUTS" --source-archives "$INPUTS/sources" --toolchains "$TOOLCHAINS"
```

The receipt requires exact case IDs, not matching totals. Neither the
configured cutoff nor the separately compiled draft registries set a public
schedule, claim peer-handshake support, or enable NU8 consensus.

### Mixed V1–V6 block commitments

The bounded `mixed-v1-v6-block-commitments` gate derives the complete historical
record, original intervals, and both ordered trees from each exact payload.
Pre-V5 transactions use SHA-256d and contribute `ff` only to the authorization
tree. Flagged V5 and V6 contribute their separate ZIP 244 and ZIP 229 identity
and authorization digests; only V6 transaction requests carry version 6.
The unchanged authorization tree pads with zero leaves. The transaction tree
keeps the historical final-real-pair and duplicate-ID observations distinct
from modern admission.
At fixed framing coordinates, an agreeing bounded source replacement
preserves the full DTO, both leaf lists, and both roots even when the
surrounding bytes differ.

The compiled validation path prepares the derived DTO and checks its
transaction root against the original header. For the combined commitment it
uses the retained parent history, then checks the corresponding native
receipt and constructs and installs history through the checked MMR route.
The configured NU5, NU6.3 and NU7 acceptance witnesses consume genuine
receipts; NU6.3 covers nonempty V6 pool work. Structural mixtures,
supplied-parent and header-only checks do not count as completed acceptance.
See the [downstream example](../examples/downstream/MixedBlockCommitments.lean).
Successful raw or truthful staged completion also exposes the exact ordinary
`prepareBlock` result and independent block-admission evidence for the
source-derived block and its prepared aggregates. The downstream statements
recover the local future-time bound at the caller's `receivedAt` without
assuming a second successful preparation.

The V6 boundary checks separately exercise a well-framed V6 before activation,
a later V6 with an older encoded branch (recomputing the header roots solely
for the Lean component), and retired V4 after NU7. The original typed-reader
refusal and the Lean contextual refusal cover different boundaries.
The V5 Orchard inflow and nonempty-coinbase refusals use serialized V5 inputs
on the active NU6.3 parent and independently repaired roots. These header-only
admission controls consume no successful native receipts. Unchanged H422
remains the genuine nonempty V5 Orchard positive; unchanged H424 at a too-early
`receivedAt` separately reaches the local future-time guard.

The live continuation check uses one restored state in one compiled process:
the poisoned combined receipt is rejected without installing a successor, the
unchanged candidate then succeeds with its genuine receipts, and the next
original block uses that installed state. Resetting to the original parent
before the third request makes it fail at parent binding. Supplied-parent
controls distinguish the restored state from the effective argument to
preparation.
In the ordinary mixed gate, native History shape failure stops before
hashing; a well-shaped false native root reaches comparison after both
constructed phases. Parent foreign echo and next-phase malformed/EOF cases
retire the bad persistent stream and accept the unchanged H424 and H425 on
one replacement stream. The compiled installation and stream-retirement
bypasses use those same witnesses, independently of the header-bypass test.

The mixed staged probe caps the block at 2,000,000 bytes, backing input at
2,100,000 bytes, and the authorization tree at 262,144 padded leaves. The
primitive interfaces cap a message at 16 MiB and a serialized batch at 64 MiB.
Those are resource boundaries, not consensus rules. The gate separately
compares the full original-byte transcript and the pinned Zebra complete DTO
and final roots on its typed shared domain. Original-byte refusal witnesses
identify the valid prefix and the failing occurrence before primitive work.
Every required SHA and BLAKE fault needs its own bound launch and targeted
reply; an exact-width wrong digest with an exact echo fails independent
comparison, not reply association. Each live poison challenges the consumer
on the compiled observations and is counted separately from unittest
regressions. The pure SHA256d mutation is observed on
the original V6 interval, with the single-SHA fault kept distinct. The coupled
leaf fault rebuilds the mixed pure and staged refinement closure in isolation;
both routes agree on the wrong leaves and an independently frozen expectation
rejects them. The original correct-leaf statement is a separate integrity check.

The Action gate independently requires the ten existing single-signature
negatives to reach authorization refusal in the unmodified prepared native
adapter. Each negative is projected from its own bytes, and the job binds that
projection. The proof, binding signature, and unaffected spend signatures are
checked separately on the same inputs. Require an accepted counterpart,
acceptance of the unaffected pool on the mixed source, and a healthy retry in
the same native process. The generated transactions use a retained header and
coinbase for framing only; this component lane does not prepare or finalize
blocks in the checked worker. Direct Zebra `Item` results and evidence-row
omission controls cannot substitute for prepared results. This baseline does not
test native verifier omission.

The prepared gate retains the native request, response, and diagnostic
streams, the frame index (including `close`), and the invocation manifest
under its qualification output. After deleting the private fixture directory,
the gate reopens those artifacts, replays the original exchanges against the
independently bound inputs, and checks the same receipt and retry conditions.
Missing or substituted streams cannot be replaced by a summary. A later
failure keeps the captures already made but does not qualify the run.

The gate also executes the registered native omission experiment on the frozen
per-slot fixtures with two narrow operators: `first` omits Action
spend-signature slot 0 in `BatchValidator::add_bundle`, and `final` omits each
multi-Action bundle's final spend signature. Frozen valid counterparts,
single-signature negatives, independently invalid aggregate-proof/V6-anchor
negatives, and independently invalid binding-signature negatives go to the
shipping provider and to each disposable mutant over the prepared protocol. The
test oracle for invalid inputs stays `Reject`: rows are classified from the
executed rule and observed verdict as omitted-check incorrect acceptance,
retained-check rejection, proof rejection, binding rejection, or valid positive
acceptance; the unaffected pool must be accepted with retained authorization
under every mixed-pool case alongside healthy same-session retries. The
operator's omitted slot is recorded separately from each input's corrupted
ordinal. Matrix enforcement requires non-zero proof, binding, positive, and
multi-Action final-slot classes for every operator; controls preserve the full
ordered inventory, detect a checker that ignores the targeted binding, and
refuse relabeled baselines, renamed rejections, missing classes, and swapped
programs. The applied patch (verified to reconstruct the consumed copy from the
pinned baseline), pre- and post-build consumed-copy identities, complete
private-lock graph comparison, cargo overlay, build logs, and failure-safe
session streams with distinct executed-program identities and observed
accounting are retained and replayed from disk after private and
transient-executable cleanup. Stubbed and rehearsed lifecycle checks are
classified separately as unit tests, never as native evidence. The shipping
dependency and release paths stay untouched.

The mixed receipt's top-level `executions` counts semantic-family hits, not
distinct commands. `executionAccounting` separately records logical case
rows, direct probe/native/test/mutation commands, and submitted versus observed
requests in the mixed continuation sessions. The History fault-provider
ledger counts starts and replacements separately from probe commands; it
does not estimate uninstrumented child-process invocations. One observation
can support several families without implying another provider launch.

Checked history is conditional on interpreted primitives and
parent ancestry, not on an opaque history-append result; unrelated Script,
proof and signature verification retain their native premises.

### Opt-in concrete BLAKE adoption

`concrete-blake` is a separate component gate, not a change to the default
bounded suite. See [the invocation and call map](native-checks.md#local-personalized-blake2b-256-in-the-checked-actor).
`ConcreteBlake.validateExact_source` binds pure success to the byte model.
`validateExactM_step` and `Step.mixed` bridge successful preparation and
completion on the stated counted, bounded plan to the installed mixed
observation. `Step.source`, `Step.checked` and `Step.saplingTree` expose
ordinary preparation, checked history, checked message and tree consequences.
They do not require a BLAKE interpretation or truth premise from the caller.
`staged_success_pure` compares successes, not external failure behavior.

Qualification stages the selected Lean inputs in a new directory, builds
both probes and the audit targets with Lake's download cache disabled,
and uses only that build's imports for the audits and semantic export.
`build.json` identifies the inputs, toolchain, commands, module files,
Lake traces and linked executables. `fresh-integrity.json` ties the raw
export to this build. The reader recomputes the owned semantic digests,
types, compiler metadata, axioms and import graph for the selected closure
against the existing contract. It does not update the contract. The two
records are prerequisites of the recorded launches, including on relocation.
The capsule retains the staged inputs and artifacts. A previously issued
v1 observation is not a build receipt.

The stale-source controls change the adapter input and history dispatch
while keeping the accepted build fixed. These test freshness rejection,
not the behavior of compiled mutants. The build record relies on the
builder and pinned tools. It is not proof of process execution or compiler
correctness, and it does not attest how the supplied native providers were built.

The historical Script manifest authenticates original blocks, timestamps,
genesis and native inputs for the selected configured Regtest prefix and
siblings. No previously recorded acceptance is used. Each actor maintains
its own state. The independent Python readers reconstruct ordered hash
layers, signing trials, previous-output use, history and tree handoffs.
The comparisons share protocol constants, fixtures, and non-BLAKE
providers. `hashlib` is a reference for these observations, not a proof of
independence from every linked library. Pure replay reuses observed SHA and
tree interpretations, never a BLAKE table. Full snapshots include the
stored NSM value and dormant pools as well as the paged maps.
A third actor runs ordinary local validation without `--blake-audit`.
It receives the native lane's original jobs, interleaved with read-only
snapshot requests. The reader compares the complete selected parents and
publications, every job outcome and the non-BLAKE Script wire. This lane
does not run the extra pure Script check or emit Script diagnostics.

The interposer counts the one-shot BLAKE path, observes both MMR phases
and records actual Script requests and results. Its local lane refuses
external BLAKE requests but forwards hash opcodes, ECDSA and tree work.
Captured native requests challenge those traps separately. Replay faults
exercise the real checked consumer before publication, not just a JSON
comparison. The separate NU8 probe uses a supplied boundary state and
counted refusing exchanges. Audited `stepNanos` includes mandatory replay,
the additional pure Script check, trace construction, process and interposer
costs. Whole-block `concreteExact` replay and snapshot emission are outside
that interval. Workload counts describe semantic request schedules, not
physical hash evaluations. These timings are not a throughput comparison.
The semantic and axiom checks cover the elaborated Lean
definitions, not the compiler, platform or extraction. Earlier vector and
counter evidence is reused only for matching primitive identities and is
not counted as a new route witness.

### History-derived transparent coins

The [public example](../examples/downstream/UtxoProvenance.lean) starts at
the prescribed genesis and derives each original-byte certificate from the
same successful V1–V6 mixed transition that installs the checked-MMR state.
A lookup returns a coin exactly when its original creation is live at that
cut, with the original value, script, height, coinbase status, and version.
An epoch reset does not reset transparent state. Output numbering includes
skipped scripts, and a failed candidate does not install its effects.

The V5 and V6 prepared signing corollaries derive the same ordered
previous-output vector used by the digest. The certified parent comes from
mixed execution, not from assumptions about a caller's table. This does not
authenticate imported snapshots or public-chain ancestry, establish final
candidate acceptance, or predict external Script requests.

`history-utxo-provenance-component` compares complete Lean tables and ordered
contexts with an independent event model and challenges them with source,
execution, coupled, and evidence controls. The structural byte and signing
fixtures do not claim consensus acceptance.

`history-utxo-provenance` runs in the bounded suite after the current NU5,
funded Sprout, NU6.2 and NU6.3 native stages. It replays original bytes
through computed projection and checked installation from configured
genesis, using the native receipts for the same occurrences. It requires the
NU5 same-block spend and forward-spend repair, the pre-Heartwood coin
spent at configured maturity, the V5 wrong-branch rejection and repair,
and V6 spends of both V5 and V6 outputs. The selected contract seals the
history cuts, representation fingerprints, and four signing-use identities.
The gate checks the required signing calls before launch and the actual
responses after execution; receipts list the planned and observed IDs.
An equal count of different uses cannot satisfy the gate. The signing
requests are explicit; the gate does not infer that Script emitted them.

The mixed probe's `map-key-v1` snapshot uses `hash`/`index` for the actual
lookup key and `pointHash`/`pointIndex` for the stored coin's point. The
comparison requires both to match the original outpoint on every complete
page. A post-installation fault control relocates or swaps retained coins
without changing stored records; neither malformed map can pass. The
shared worker/native snapshot protocol is unchanged. Native comparisons
are production lookups for the tracked keys, not a Zebra enumeration;
origin version comes from observer tracking and is checked against the
raw creator. Retained native captures cannot satisfy the current-native gate.

Separate V5 and V6 structural candidates use genuine installed parents and
two distinct inputs, one from an earlier candidate transaction. They reach
the public prepared signing endpoints for input 1 in ALL and ANYONECANPAY
modes, and for Sapling binding with the complete vector. Changing the
nonselected entry distinguishes ALL and binding from ANYONECANPAY. A rebuilt
wrong-index probe must return the independently predicted alternate
digests without changing preparation. These candidates are not finalized
or claimed to have valid authorizations.

The bounded active-epoch mutation must still install NU5 H30 with the same
checked MMR and unrelated state, but lose live UTXOs. The gate requires the
candidate inventory comparison to reject that alteration. An earlier
rejection, build error, or missing observation is not a behavioral kill.

### Orchard and Ironwood note trees

The [pinned protocol](../atlas/source/zcash-zips-source/protocol/protocol.tex#L4388-L4435)
defines a depth-32 append-only tree. Count may reach $2^{32}$; the last
position is $2^{32}-1$. The root is at layer zero, and unfilled leaves are
node `2`. Both pools use the same
[Orchard MerkleCRH](../atlas/source/zcash-zips-source/protocol/protocol.tex#L9636-L9655):
Sinsemilla under `z.cash:Orchard-MerkleCRH` over little-endian bit fields
of widths 10, 255, and 255, in the order `31 − layer`, left child, right
child. An exceptional result becomes node `0`, not a transport failure.
Original `cmx` is a 32-byte little-endian value below the Pallas base modulus.
[ZIP 258](../atlas/source/zcash-zips-source/zips/zip-0258.md#L151-L204)
assigns Ironwood its own treestate and history leaf fields.

The mixed raw route reads every V5 Orchard, V6 Orchard, and V6 Ironwood
commitment in transaction and Action order, including disabled outputs
and repeated bytes. It checks each policy-selected parent's canonical cache
and derived count before capacity admission. A consistent full tree with a
new leaf fails admission; an inconsistent stored count is a local-state error.
Later, it recomputes the parent root, constructs the corresponding new tree,
and checks agreement with the redundant native result before installation. The MMR
leaf uses those same completion roots; the header check still uses
retained parent history. A history epoch reset does not reset a note tree.
The [downstream example](../examples/downstream/NoteTrees.lean) connects
the verified Action's `cmx` to the installed node at that exact site. Both
paths use the same canonical Pallas field decoder. Verification meaning
for the owning receipt can be supplied under the residual native contract;
neither the joint readback nor the tree construction requires whole-append
truth or Action witness extraction.

The cache format is the locked SDK's `write_frontier_v1`, not a
transaction-wire rule or Zebra's RPC tree serialization. A malformed local
cache or a native comparison disagreement is not a consensus verdict.
Successfully checking local bytes, count and root does not supply the
parent sequence needed by `finish_preserves_noteTree`. Staged refinement
requires truthful per-node Sinsemilla replies beyond checked association.
The ideal scheduler completes a prepared note plan within its proved
position and round bounds. Successful construction and exact comparison
additionally require a representing parent, initial-root agreement, and
agreement of the redundant result with the represented mathematical tree.
This does not establish process availability or full-block completeness.
The legacy projected compatibility route retains its original projection
and native-meaning premises. These results do not prove Action statements,
canonical membership from an Action circuit path, or note ancestry.

Installed-tree evidence separately checks each pool's ordered compression
calls against exact original leaves and the decoded parent frontier; equal
primitive inputs do not erase separate calls.

Run [`note-tree-component`](native-checks.md#orchard-protocol-note-tree-component)
for bounded comparisons: exhaustive small-depth partitions, protocol
primitive messages, SDK and selected production Zebra tree observations,
local-state and full-capacity boundaries, exact codec cases, and original
V5/V6 occurrences with both pools, disabled outputs, and repeated
commitments. It also checks reply faults with healthy restart, isolated
carry, capacity and source mutations, and evidence omission, substitution
and opaque-premise controls. Count, position, root and frontier bytes are
compared together. Near-capacity supplied
frontiers and model-only exceptions are not live-chain events. Shared
native primitive code is not an independent Sinsemilla implementation.
This component does not exercise authorized block admission; genuine
mixed-block co-qualification is separate and cannot be inferred from it.

The mixed-block gate uses fresh configured receipts and original block
bytes to bind each verified Action's `cmx` to the corresponding installed
leaf. It reconstructs the parent and next frontiers from bounded
compression traces, then compares exact snapshots and the MMR. At NU6.3
activation it substitutes a wrong Ironwood root; after activation it
substitutes a different canonical frontier of the same count. Both must
fail before candidate MMR construction, leave the same accepted state in
the actor, and be followed by a healthy retry whose state is used by the
next genuine block.

### Sapling state from accepted history

[Run `sapling-state-provenance`](native-checks.md#sapling-state-from-accepted-history)
separately from the bounded suite. The lane starts at checked genesis,
not a restored cache. It uses configured-regtest-nu7 through H429 (before
NU7 activation). The authenticated Script campaign supplies original
requests and receipts only. Current Lean checks the plan again; the Python
reader independently recomputes modern Sapling jobs, public inputs, signing
messages, proof/signature association, binding keys and public deltas. It
does not rerun or prove the original cryptographic batch verdict.

The protocol chains transaction treestates and final block treestates
(`protocol.tex:4186–4212`). Spend anchors refer to earlier final trees
(4321–4325), while nullifier uniqueness includes earlier uses in the same
transaction (4440–4451). The V4 anchor belongs to each Spend; V5/V6 have
one shared field only with Spends (14440–14467; ZIP 225 and ZIP 229).
Coinbase has no Sapling Spends and can contribute Outputs from Heartwood.
The installed validator index contains the prescribed genesis root and
**every** completed root, not just roots from active blocks. Dormant cuts
register the same empty root repeatedly. This operational index is not
a proof of the existence of a spendable note or a unique historical path.

- `SaplingHistory.inventory` uses independent source genesis, projection
  and transition certificates. Both lookup directions include the stored
  value. `sourceStreams`, `historicalSpendReadback` and
  `historicalOutputReadback` preserve original fields and ordinals.
- `FixedSaplingHistory.acceptedCut` derives the tree, including cache
  format and frontier geometry, from one Pedersen interpretation,
  `InitialRootAgreement` and actual mixed successes. `recordedTree`
  covers each registration index, even with repeated root values.
  `anchorTree` gives a prefix witness, not a root inverse.
- `FixedSaplingStep.verifiedSpend` and `verifiedOutput` join actual
  V5/V6 batch uses and public accounting to those occurrences. The former
  uses the retained parent anchors but the latest insertion cut. The
  latter identifies the canonical field element at the full Output
  prefix offset, independent of Spend count and MMR epochs. Neither
  theorem imports verifier meaning, extraction or hidden-balance premises.
  V4 coverage is state and source readback, not a new verification plan.

The reader evaluates complete interval trees using one consistent finite
table of observed node answers. It checks every staged state and selected
pure exact-byte replays. Each full parent and installed snapshot must match
the audited Sapling root, frontier, leaf count, public balance and ordered
key inventories. The compact maps separately establish stored values.
Pages follow worker component order, starting at ordinal zero per component,
with 256 entries except the last. Empty Sapling components require a zero
count and **no** page. The multi-transaction, multi-Spend insertion cut is
a synthetic model check, not an additional authorized transaction.
H420 changes the MMR epoch with a populated
Sapling tree. At H425 a changed redundant frontier must fail at the receipt
comparison, preserve the complete publication, then permit replacement
and H426. H429 includes a genuine V6 Spend and two Outputs. A source
mutation or changed snapshot rejected by this reader is an audit failure,
not an actor consensus decision. No public ancestry, imported-state
authentication, circuit path binding, hidden-note security, durability
or general reorganization handling follows.

### Sapling note tree

The mixed validator checks the retained Sapling cache and constructs its
successor from the original V4, V5 and V6 `cmu` occurrences. It compares
the complete native tree result and installs the computed one. The direct
Sapling/Blossom header rule and the applicable history leaf use that
installed root. Before Sapling the cache stays inactive; resetting a
history epoch does not reset Sapling. The older receipt-only worker still
has its own native append contract.

`validateExact_saplingTree` requires successful exact mixed validation
and a retained parent representing the earlier leaf sequence under the
same Pedersen interpretation. It does not require the native append to be
correct. The staged result additionally needs original planning and
resource bounds and truthful primitive replies. The empty base needs
agreement with the genesis root and writer bytes. Neither a well-formed
cache nor root equality authenticates its ancestry. These results do not
restrict the Spend circuit's noncanonical path representations.

The first-party Rust CData reader permits redundant absent parent slots
on nonempty frontiers; writing normalizes them. The checked cache requires
shortest writer form, so an empty append retains the exact bytes. This
is a supplied-state requirement, not a new block rule. Both pinned zcashd
`IncrementalMerkleTree::wfcheck` implementations reject a final absent
parent. Conversely the SDK's `CommitmentTree::from_frontier` can materialize
all 31 parent slots. No interchangeability of these reader domains, or
canonical field validation by a C++ `uint256` reader, is assumed.

[Run the Sapling control](native-checks.md#sapling-note-tree-component)
to compare bounded numeric toy trees, independent interval and CData
expectations, the pinned SDK and Lean. The `sapling-tree-symbolic` family
name is retained for inventory continuity; its toy merge is not injective.
The depth-32 comparisons share native Pedersen and exercise the SDK, not
an additional Zebra tree comparison. Each bottom-up call binds `Zcash_PH`,
a six-bit level and two ordered 255-bit children; the top four bits of the
packed 65th byte are padding. Four high-bit, layer and child-order vectors
have separately fixed outputs. Reproduce their derivation offline with
`python3 -B tools/sapling_tree_vectors.py`. Exact association alone cannot
detect an echoed but false field result.

Refusal evidence checks the primitive prefix and the retry's complete
schedule, accounting for preflight failures that allocate no job. The
portable run also challenges the reader on disposable copies of its own
observations. The mutation report distinguishes behavioral, combined and
elaborated integrity controls. It records compiler invocations with logical
working directories and import paths, plus the source, stdin, generated
modules and selected imports. A dependency guard is not a block rejection.

The configured prefix checks activation, nonempty original outputs, an
epoch reset, and a wrong-frontier refusal followed by the genuine retry
on the retained state. V5/V6 positives also replay the pure finisher on
the actual staged preparation using finite primitive observations. The
altered zero-balance and copied-transaction examples exercise extraction
only; maximum-count fixtures are supplied frontiers, not chain replays.

### Checked cross-pool composition

The [Lean example](../examples/downstream/CrossPoolComposition.lean) checks a
supplied Orchard-to-Ironwood transfer and derives its fee through the public
composition theorem. It reads five transaction-pool contributions:
transparent, Sprout, Sapling, Orchard, and Ironwood.
A positive delta adds to that chain pool. Ordinary contributions
sum to minus the fee only after checked input, output, and shielded stages
succeed. Coinbase supplies the initial contribution; deferred changes the
issued total once, and the NSM reserve is not issued value. The checked
prefix and installed bounds retain their respective historical scopes.

The mixed V1–V6 bounded gate requires original field and occurrence
comparisons, not just totals or acceptance verdicts. Supplied reduced limits
exercise stage, prefix, and installed-bound distinctions. The arithmetic
checked-add boundary does not count as a fee derivation. The configured NU6
pool-fold gate checks the same ordered transactions at the exact fee cap and
one unit over it with a supplied prior fee. The deferred component fixes
previous balance 9, contribution 1, and disbursement 10: checked net
installation reaches zero, while a separate pre-debit would reach −1.

The genuine configured lane binds a NU5 same-block spend and the NU6.3 and
NU7 Orchard/Ironwood paths to their own receipts and installed state. State
comparison checks each retained Sprout anchor's frontier and leaf count,
dormant namespaces, and the separate deferred and reserve amounts. The
nonempty Sprout component distinguishes same-transaction intermediate anchors
from cross-transaction reuse. Empty modern activation can change a flag and
insert an anchor; zero public balance does not erase serialized actions.
The example's accepted-route frame preserves the active-empty Orchard tree,
nullifiers and balance without ruling out its anchor insertion.

Use matching historical snapshot producers: each Sprout anchor now carries
`root`, `frontier`, and `leafCount`. Earlier captures do not establish that
payload. The modern dormant comparison checks the absent pages and metadata
against the configured activation and accepted-state invariant; it does not
infer bounds for arbitrary unobserved states.

A behavioral kill must execute the intended stage, match the exact expected
changes throughout a complete report, and retain a named unaffected positive.
Malformed reports and blocked executions are not kills. The pool receipt
poison retries on the retained genuine parent. The supplied installed-total
control preserves its supplied parent on refusal, then explicitly resets to
the genuine parent before the healthy route.

Pure and truthful staged success derive these effects from actual
preparation and checked MMR installation. The same recorded execution cut
retains the UTXO and monetary-history guarantees, including stored seed
credit and permitted earlier losses. Neither the accounting proof nor
the bounded evidence establishes public ancestry, native pool-tree or
authorization correctness, or the seed-to-underclaim premise.

### Sapling V5 and V6 proof inputs

The `sapling-statement-inputs` control consumes a fresh
`configured-regtest-nu63` observation, not a stored authorization count.
It checks the unchanged V4 operation (H301), shielded coinbases (H108,
H412), Output-only authorization (H425, H426), and a V6 Spend (H429). The
other H429 is a generated V5 sibling: a recovered H425 note plus distinct
same-block and parent transparent inputs. It is not a public-chain vector.
Both histories start from genesis with the checked mixed actor. The
`saplingTrace` channel records the common shielded signing requests separately
from the commitment, MMR and note-tree traces. Restoring H428 after poisoned
adapter observations or a known-but-wrong anchor must permit the healthy
continuation. Reanchoring V6 changes the Spend input, not its signing
message; a failed randomized batch does not identify a failed item.

The handoff reads the original block and control bytes, indexed worker and
native exchanges, H428 snapshot components, checked-history attempts and
observations, and exact process results. Both child reports and the outer
receipt must agree with this replay. `consumerControls` records refusals of
incomplete or contradictory evidence, not transaction rejections. Family
hits count overlapping checks; they are not a count of valid proofs.

The NU6.3 native-unit selection requires the two `sapling_adapter` inventory
and binding tests on synthetic two-Spend/two-Output V5 and V6 bundles.
Their fake proofs do not establish native proof acceptance. The separate
`sapling_boundary` executable checks fixed Jubjub vectors and a supported
V5 occurrence with pure and staged signing, including typed transport and
schedule errors. Neither mixed-torsion admission nor a component receipt
implies transaction validity.

Export the selected evidence with
`python3 -B tools/sapling_capsule.py export --run RUN --output NEW_DIR`.
Keep the printed manifest SHA-256 separately. From the same source closure,
run `python3 -B tools/sapling_capsule.py verify --capsule DIR --expected-manifest-sha256 SHA256`.
The verifier reads only the relative evidence roles and current source. It
does not launch archived commands, re-execute proofs, or certify the origin
of a manifest received without an independent digest.

`SpendRelation` and `OutputRelation` follow the respective protocol
statements, not wallet normal forms. The Output notes at protocol.tex:8278
use Old subscripts; the declared New variables and Output circuit at
20748–20755 determine their 252-bit domains. Recipient bytes in this
statement need not encode a point. Only a zero-valued Spend waives the
path equation; neither the Spend proof nor the public anchor check is waived.
Circuit intermediates are not canonical history paths. Single-clause
separators use interpreted operations; independent byte expectations check
Jubjub arithmetic, explicit field words, key sums and signing preimages
against the verifier boundary.

`MixedStepObservation.saplingInputs` recovers the actually compared batch.
`saplingAccounting` and `saplingUse` attach it to the same history-derived
context, public term and installed block. `AcceptedUse.statements` also
requires `GroupLaws Coordinates.group`, `AdapterMeaning`, randomized
`BatchSound`, and the proof and signature meanings in `VerifierMeaning`.
These results remain independent of extraction and commitment security.

### Conditional Sapling balance

`MixedStepObservation.saplingBalance` selects a present V5/V6 bundle at its
original ordinal in either a pure or a truthful staged step. It uses the
same `saplingAccounting` occurrence, receipt and prepared context. The
ordinary result retains the checked prefix, fee and suffix; coinbase starts
its own fold with empty previous outputs. `saplingInstalledDelta` covers
the entire ordered block only under `ModernSapling`: every Sapling-bearing
transaction must be V5 or V6. Absent entries are distinct from present
zero nets. The latter still require the complete batch and extraction.

`Statements.ordered` is mathematical existence, **not** knowledge.
`BalanceModel.Protocol` fixes the interpretation of the protocol bases,
domains, group laws and per-role verifier meanings. `BalanceModel.Events`
requires adapter truth, soundness of this randomized batch, successful
`FiniteExtraction` for its exact proofs and binding signature, association
of the two returns, and `NoEquivocation` only for that returned pair.
No probability, concrete cryptographic correctness, uniqueness of hidden
witnesses, historical note membership or public ancestry follows.

The `saplingbalance` argument uses integers before scalar reduction:
subtract Output values and randomness, then subtract the wire balance
from the value sum. Statement openings put the derived key in the
subgroup. Extraction supplies only the equality after multiplying by
eight; `(r + 1) / 8` cancels eight there, not on all admitted points.
A nonzero residual modulo the subgroup order would give distinct value
openings of that key. The signed i64 range and the two original CompactSize
counts suffice for the integer lift: even `(2^64 - 1)^2 + 2^63 < r`.
This is not a new block limit or a money bound on hidden notes.

`python3 -B tests/test_sapling_balance.py` uses independent equations
with the existing Python Jubjub point operations. The mandatory Sapling
gate replays the pinned test factory's pre-proof draws for H108 and H412
coinbases, H425 and H426 Output-only transactions and both H429 siblings.
For each block it checks every opening against the corresponding original
commitment, the signed net against the wire balance and the randomness
opening against the binding key. The live worker and checked history must
both publish the parent Sapling pool minus the complete ordered block net.
Refusals retain that pool. Replay changes only the V5 final snapshot to
test an omitted or reversed debit, one extra zatoshi and a missing amount.
These are known fixture openings, not extractor observations. Repeated
equal commitments, a present zero and absence in a single inventory are
model-only controls. The boundary matrix includes
a non-small mixed-torsion collision under multiplication by eight and a
negative Output-only net. `python3 -B tools/sapling_mutations.py balance-sign
--output NEW_DIR` reverses the signed witness projection under the unchanged
consumer; only the expected behavioral failure counts.

### Sapling V5/V6 coinbase recovery

`Zcash.Validation.Historical.SaplingRecovery.accepted` takes a mixed history,
a pure or truthful staged step and truth of individual external replies on
its actual receipts. `AcceptedBundle.outputAt` selects the original 756-byte
output at an ordinal, its checked plaintext including the memo, the related
note and the completion record. `fundingAt` selects the same turn in the
ordered obligation-removal fold. A surplus output is allowed. The ledger delta
is about installed accounting, not an equality of plaintext sums and public
balances. `switch_saplingRecovery` and `retry_saplingRecovery` preserve the
source on retained records and after a failed switch.

The scope is the original head transaction with parent-selected policy, not
the first shielded transaction. ZIP 213 requires zero-OVK recovery even at
value zero; ZIP 212 selects version 2 for coinbase without the ordinary
grace interval. ZIP 225/229 retain the original encoded ephemeral key in
both hashes and the final equality. The outgoing `pk_d` instead has to be
canonical, prime-subgroup and nonidentity. This is the selected librustzcash
interpretation of `saplingdecryptovk`. The protocol records different
historical zcashd behavior before the 5.5.0 change (mainnet 2121200);
no universal historical equivalence is asserted. `Remaining` and
`Installed.nativeAt` replace only the checked modern job. Legacy V4 and the
compact worker without original ciphertexts retain their native assumptions.

Locked `sapling-crypto 0.9.0` (`src/note_encryption.rs`) selects the Sapling
domain and `zcash_note_encryption 0.5.1` (`src/lib.rs`) opens the outgoing
and note ciphertexts and validates the note. The provider re-encodes that
actual SDK note and memo and compares the entire plaintext and recipient
with its separately reconstructed calls. These are not observations inside
private SDK functions. Lean computes personalized BLAKE2b-256 for OCK and
KDF locally, checks the original arguments, cofactor 8 for agreement only,
scalar representation and both full-width expand/reduce steps. Full
BLAKE2b-512, AEAD, Jubjub, DiversifyHash and note commitment remain conditional.
The Python reader shares the repository's IETF AEAD, Jubjub/Pedersen and
transaction framing helpers. It is independent of the Rust trace producer
and Lean checker. An echoed result is not cryptographic truth: a supplied
false memo can pass association but fails the independent comparison.

Use the configured NU7 corpus, issued Script VM authority and authenticated
H425 sibling fixtures. To generate new siblings rather than reuse pinned raw
bytes, build the locked `historical-nu5-fixture` and run the first command.
For capture use Git, the pinned Lean and Rust tools, and a populated offline
Cargo cache. Select the current integration contract independently. Both
standalone and suite capture run the same baseline before the actors:

```sh
crates/offline-native/target/release/historical-nu5-fixture --sapling-recovery \
  profiles/configured-regtest-nu7.json "$CORPUS" "$FIXTURES"
python3 -B tools/qualification.py --root . --output "$RUN" sapling-coinbase-recovery \
  --authority "$SCRIPT" --corpus "$CORPUS" --sapling-recovery-fixtures "$FIXTURES" \
  --expected-contract-digest "$CONTRACT"
python3 -B tools/sapling_recovery_source.py "$RUN" "$SOURCE_ARCHIVE"
python3 -B tools/sapling_recovery_capsule.py issue "$RUN" "$ARCHIVE"
shasum -a 256 "$SOURCE_ARCHIVE" "$ARCHIVE"
```

The configured prefix supplies immutable bytes and unchanged receipts;
modern V5 coinbase jobs at H108, H280 and H412 are executed anew. H105/106
exercise V4 version selection. The generated H425 siblings isolate a genuine
wrong OVK and a V6 coinbase with three outputs. Both mixed finishers and
the local-BLAKE branch actor run again. Other supplied-receipt campaigns
may supplement only authenticated old Script frames via independent
reconstruction; those supplements do not count as new SDK observations.

The branch replay privately replaces H424 before failing at H425, once
on genuine wrong-OVK recovery and once on trace association. Check the
complete published state, live head, retired private handles and generation
after each refusal. A healthy two-edge switch must then publish H425. The
SDK comparison also drives successful recovery with changed memo and
recipient readbacks (provider errors) and a wrong key (ordinary failure).
These tests do not schedule V7 or change ZIP 219.

`baseline/build.json` binds the checkout and contract to the incremental
Lake `--rehash --no-cache` build, complete private/IR groups and link traces,
locked release Cargo artifacts and the selected programs. The private
Sapling dependency/axiom and concrete BLAKE runtime audits are elaborated
again. The public example is compiled with no downstream cache. Compare
`baseline/public.stdout.log` (principal types, axioms and history definitions)
and `baseline/export.stdout.log` (kernel type and proof dependencies of
`SaplingRecoveryExample.firstPayment`). `baseline/challenges.json` records
the reasons stale sources, substituted programs and missing receipts failed.
These are trusted builder observations, not proofs of compiler correctness,
cache integrity or execution. Python reference, transport and evidence tests
are component checks. Only the exact `nu5_primitives::sapling_recovery::sapling_recovery_checks_all_sdk_bytes`
execution counts as the native comparison; the configured original-byte
sessions above are separate end-to-end controls, not public-chain evidence.

The model witness positions (zero-based) are healthy, outgoing authentication,
width, scalar range, zero, subgroup, noncanonical point, note authentication,
width, version, truncated expansion, esk, diversifier, commitment and epk.
Skipping esk, commitment or epk must change only 11, 13 or 14 respectively
to success. Omitting the cofactor changes 0 to `outgoingPoint`, preserves
1–6, and can mask later failures. The coupled OCK patch includes the local
proof-witness repair, not a theorem-type or oracle change. Its `Spec`, `Exec`
and `Proofs` compilations, preimage/key probe and frozen witness are distinct
observations. All positions stop at outgoing authentication; none demonstrates
a later rule. Dropping the source commitment clause, trusting a summary,
bypassing the staged check or removing the staged NU8 cutoff must fail
at the corresponding proof, not at an import or a timeout. These are proof
failures, not impossibility results. Inserting a whole native recovery
premise into `fundingAt` must instead compile and trigger the transitive
private audit. Block qualification separately removes each block and PQ
proof registration from the elaborated public import graph; private audit
imports are not evidence of public visibility.

For cold review independently authenticate both files and the **manifest**
digest printed by `issue`. Inspect the separate source archive before selecting
its `checkout/` as a trusted reader. `source-manifest.json` records Git HEAD,
dirty entries, file identities and the Python tools digest. `checkout/` includes
the pinned protocol/ZIP sources, vendored Zebra and full reader imports.
`sdk/` includes the locked `sapling-crypto`, `zcash_note_encryption` and
`jubjub` sources and crate files; verify their SHA-256 against `Cargo.lock`.
Unpack into an empty directory on a filesystem supporting the checkout's
relative symlinks. From that trusted `checkout/` with Python 3.11+:

```sh
for t in tests/test_sapling_recovery*.py; do python3 -B "$t" -v || exit 1; done
python3 -B tools/sapling_recovery_capsule.py consume "$ARCHIVE" "$FRESH_DIRECTORY" "$MANIFEST_SHA256"
```

The second command recomputes the full source closure, checks build records,
case inventories, proofs, mutations and session frames without invoking Git,
Lean, Cargo or any archived program. Use a separate provisioned copy for
`(cd examples/downstream && lake build SaplingRecovery)`; the published
source digest is not a Git commit or a portable executable.

#### Synchronized NU8 review

`tools/sapling_sync_review.py` joins the Sapling, ZIP 219 (component only),
V7 block and V7 PQ receipts. Use `seal` with `--directory`, `--revision`,
`--contract`, `--sapling-manifest` and `--zip219-manifest` after the four
issuers. Supply the exact files in `FILES`, except the generated audit
archive. `seal` builds the nine audit roots and their imports in a fresh
Lake output directory with the selected compiler, sysroot and source inputs.
It records the launch, transcript, five companions per module and Lake
traces. PQ and block dependency diagnostics and the shielded guards must
match the respective gate transcripts. This is not a relink of the probes.
Include only the three locked SDK crates, the selected Script
dependencies and receipt, and the distribution's own `matrix.json` alongside
the component files. Keep the printed SHA-256 outside this directory.

The complete source is `pq/source.tar.gz` (including the selected downstream
manifest). Independently authenticate the descriptor and source and inspect
the reader before using it. In a separate, trusted checkout with the same
source closure, Zebra tree and generated manifest, run:

```sh
python3 -B tools/sapling_sync_review.py verify --directory "$DELIVERY" --expected-sha256 "$DIGEST"
```

This can use the relocated source restored by `v7_authorization_source.unpack`.
It checks the actual private module groups, not a local build cache. The
older Script receipt identifies the supplied prefix, not a fresh execution of
that campaign. The matrix distinguishes original observations and missing
archives from the four selected runs. No observer, compiler, Git repository
or Cargo cache is required for readback. The captures contain issuer paths
and are for private review.

`verify` requires the v2 build record. For an immutable v1 delivery, run its
original joined reader as above, then use the new reader separately. Keep
the original trusted source in `SOURCE`. Issue the comparison from a trusted
checkout at the **original absolute path** with identical Lean inputs and
toolchain: compiler diagnostics embed paths in server artifacts. Retain the
printed comparison digest separately. Do not put the receipt in `DELIVERY`.

```sh
python3 -B tools/sapling_sync_review.py bind-audit --source "$SOURCE" --directory "$DELIVERY" --expected-sha256 "$DIGEST" --receipt "$RECEIPT"
python3 -B tools/sapling_sync_review.py verify-audit --source "$SOURCE" --directory "$DELIVERY" --expected-sha256 "$DIGEST" --receipt "$RECEIPT" --expected-receipt-sha256 "$COMPARISON_DIGEST"
```

The second command is relocatable and checks the comparison only. It
compares every companion byte digest and all trace data except the compiler
launch, which it checks separately for the original and isolated output
directories. Trust the selected issuer, build environment and independent
pins. Readback does not rerun Lean or establish when the original build ran.

### Ironwood coinbase recovery

`Zcash.Validation.Historical.IronwoodRecovery.accepted` takes a mixed history,
the observed pure or truthful staged step, and truth of individual recovery
calls on the actual receipt vector. `AcceptedBundle.actionAt` reads a full
original V6 Action, the SDK plaintext, a related note and the very same
indexed output in the receipt and completion. Absence implies no recovery
job, reply or output. The theorem includes the mixed pool composition and
ledger delta, not an equality between the recovered sum and public balance.
`disagreement` and `refusal_retains` apply before publication. The older
compact DTO worker lacks the original ciphertexts; its `SourceNativeJob`
contract remains separate and is not a premise of this result.

The supported ZIP 213/229/258 domain is V6 Ironwood coinbase at NU6.3 and
NU7, including zero-valued Actions. `noteptconcept` selects exactly 03,
not the older generic 02 or any future lead byte. `decryptovk`'s scalar
upper bound alone would admit 32 zero bytes, and group decoding alone would
admit identity. `concreteorchardkeyagreement` and the raw diversified address
domain require a nonzero secret and a nonidentity public key. These exclusions
are specific to `esk` and `pk_d`, not a new restriction on `cv`. `orchardsend`
selects V3 randomness. The `concreteprfs` definition specifies unkeyed
BLAKE2b-256 for `Zcash_Orchardock`; nearby security prose mentions 512.
On the model message of 128 zero bytes the 256-bit result starts `c23a59a5`,
not `2916132e` (the 512-bit prefix). This distinguishes configurations,
not two valid Actions. `Zcash_ExpandSeed` really uses 512 bits.

Pinned SDK audit (paths relative to the locked crates):

- `zcash_note_encryption` 0.5.1 `src/lib.rs` (`try_output_recovery_with_ovk`,
  outgoing-plaintext recovery and note validity) authenticates both tags,
  compares the derived `esk`, and checks the commitment and derived `epk`.
- `orchard` 0.16.0 `src/note_encryption.rs` selects `IronwoodDomain::for_action`,
  the Action nullifier as rho, the V3 plaintext and the Orchard OCK and KDF.
  `src/keys.rs`, `src/address.rs` and `src/spec.rs` supply the nonzero scalar,
  nonidentity point, key agreement and raw address encodings. `src/note.rs`,
  `src/note/commitment.rs` and `zcash_spec` 0.2.1 `src/prf_expand.rs` supply
  the seed derivations, note construction and 1086-bit commitment message.
  SDK construction can reject exceptional commitments before the explicit
  seed comparison; the refinement is about successful recovery, not an SDK
  diagnostic order.
- The kind-17 wrapper keeps that production recovery and serializes its
  actual note and memo. Its additional trace is an independent reconstruction,
  **not** an observation of private intermediate SDK calls. Rust shares
  `pasta_curves` 0.6.1, Sinsemilla, BLAKE2b and ChaCha20-Poly1305 dependencies.
  Lean reconstructs all requests and compares the complete SDK plaintext and
  summary. Truth of primitive results, transport fidelity and imported history
  remain conditional. Unavailable or contradictory evidence is operational;
  it cannot install state or establish a bad header.

The bounded `ironwood-coinbase-recovery` gate requires current
`configured-regtest-nu63` and `configured-regtest-nu7` observations. It
compares the retained H420 and absent H421, builds authorized two-Action
siblings at H420 and H480, and resubmits genuine and altered receipts through
`--ironwood-history`. The independent Python reader verifies the original
slices, hashes, AEADs, Pallas arithmetic and SDK results; DiversifyHash and
Sinsemilla remain shared. Late faults substitute interpreted primitive replies
after authentic decryption; they are not claims of forged valid ciphertexts.
Malformed or misassociated replies report `provider / receipt-association`;
a well-associated native rejection remains `complete / historical-receipts`.
A substituted `0x05` seed-and-rho request is a transcript control, not a
native V2 ciphertext. The consumer reopens the raw sessions, checks process
and source identities, omissions, equal-count substitutions and continuation,
and binds publication in both state views to the original header hash and
selected profile. The activation branch and history reset must agree with
that profile. A coherently resealed wrong-tip observation must still fail.

The interpreted recovery witness fixes the 1,086 input bits to Sinsemilla
independently of the message builder. Separate representation-only probes
exercise both 255-bit cutoffs; these are not canonical field inputs.
Run `python3 -B tools/zpoon.py adversarial --domain ironwood-recovery --tier fast
--run-dir NEW_DIR` for the separate frozen model and proof challenges. Only
changed executable behavior counts as a behavioral kill; broken proofs are
reported separately. No funding-recipient, incoming recovery or NU8 rule is
introduced.

### Orchard and Ironwood Action statements

The same mixed gate checks the original Action instances and authorization
inputs in the configured NU6.3 history across all three circuit revisions.
It compares the ordered Actions, original proof and signatures, common
signing digest, and derived binding key with public accessors of the exact
bundle passed to Zebra. The pre-NU6.3 logical instance has nine fields.
The extra zero in the pinned SDK layout is an expected private padding row,
not an observed input. Pre-NU6.2 acceptance checks compatibility, not
soundness.

The mixed proof negative retains valid Orchard while changing the Ironwood
proof. The gate checks Orchard success, Ironwood rejection, unchanged parent
state, and then acceptance of the original on that same worker. Parser and
source-association refusals are separate controls.

The bounded mixed gate (`tools/zpoon.py verify --suite bounded --inputs
INPUTS`) also constructs a two-block fork from the captured configured NU6.3
parent. A present-zero V5 Orchard and a two-pool V6 each consume an earlier
output in their block followed by a parent output with a different value and
script. Independent original-byte replay resolves both outpoints. The native
verifier refuses five same-count context changes; the worker refuses the
unassociated receipt, preserves the full parent snapshot, and installs the
unchanged block on retry. An isolated native reversal after the count check
refuses the unchanged job on the independently derived reordered digest.
These are configured Regtest checks, not independent authentication of the
captured history.

Known generation supplies genuine Orchard V5, Ironwood V6, and output-only
Ironwood proofs and signatures. Individual bad spend signatures are faithfully
decoded, with the original statement, aggregate proof, and valid binding
signature. Selected original coinbase and two-pool slots are also exercised
through Zebra's verification item. Missing, repeated, dummy and disabled
slots are challenged at the evidence consumer, not by modifying the upstream
verifier to accept bad signatures.

The genuine auxiliary material is ephemeral. On those three generated
transactions the existing Lean Action relation and ordered accounting agree
with request-indexed replay. Independent code constructs full primitive
requests; the locked native library evaluates GroupHash, Sinsemilla, and
Poseidon. Missing and duplicate keys fail closed; an unused row and a
substituted exception are distinguishable from the authentic run. The replay
also rejects individual clause changes with fresh primitive results. A
nullifier-domain mutation passes the insensitive finite model but requests a
different key on an unchanged genuine witness.

The balance campaign distinguishes production arithmetic and coupled
source-accounting mismatches from interface changes and proof-premise
refusals. The disabled-spend weakening separately admits a finite nonzero
old value that the original model rejects. These are bounded mathematical,
source and execution comparisons, not proof-system extraction. Public
receipts retain source, executable, result, and transcript identities.

The Lean consumer substitutes each pool's own net into the ordinary fee
equation and installed balances. These hidden-value conclusions require the
named verifier-meaning, extraction, and transcript security premises. They
neither authenticate the historical note population nor reinterpret public
release and deposit as gross hidden flows.
