# Network upgrade qualification

Use this workflow for any network upgrade. The
[requirements catalog](../requirements/model.json) owns the rules, proof
claims, and required scenarios. The [coverage view](consensus-coverage.md)
is generated from it; neither this guide nor a passing receipt changes what
the catalog requires.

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

For a single original operation, inspect the route instead of treating a
theorem or native worker as proof of the whole validator:

```sh
OP=operation:validation:sprout-original-calls
python3 -B tools/zpoon.py query --operation "$OP" --report routes
python3 -B tools/zpoon.py query --operation "$OP" --route hybrid --report availability
python3 -B tools/zpoon.py query --report exclusions
python3 -B tools/zpoon.py query --report evidence
```

`--report directions` separates realization, both refinement directions,
scoped equivalence, state preservation and session composition. A theorem
scoped to an operation or component cannot establish a sibling route's
whole-validator correspondence. Only matching source and executable
endpoints on the same registered claim and operation count as an
equivalence. A component equivalence, such as the pre-Canopy sodium or
post-activation ZIP 215 verifier, leaves the encompassing operation's
`missing_operation_directions` open. Use `--route` to distinguish
applicable roles from material
registered only at the operation level. `--report adoption` identifies public
entrypoints and the scope in which they consume a result. Selected theorem
axioms are formal dependencies, not runtime receipts. `--report gaps` keeps
missing implementation, proof direction, fixed artifact and runtime trust,
application assumptions, excluded behavior, and unexecuted evidence
separate. No rule total is a completeness denominator. Some whole source
containers have no completed disposition, and a reviewed container may
still have unindexed portions. Gaps include missing operation links on
partial obligations. An application-only interface (for example the
offline setup checker) is not itself a normative transaction rule.

`--report availability` respects both the selected entrypoint and the
upgrade. Hybrid PHGR receipts apply in Sprout and Overwinter, not Sapling.
The sequential Sapling comparisons are not retained-worker selectors.
`--local-groth16` compares V4 and modern proofs and signatures. The
signature-only `--local-redjubjub` checks V5/V6, not V4; proofs still
depend on the combined reply. `--compare-ironwood` checks proofs but
leaves signature authority native. See each choice's `native_authority`
and `primitive_premises`: comparison alone is not replacement. A receipt
with different roles on different paths is marked `selector-dependent`.
The positional ancestry initializer consumes one native genesis header;
the dedicated local genesis opener does not.
The local and SDK paths for [Sapling V1 recovery](historical-validation.md)
require agreement on the ephemeral-key check to yield the same verdict.
The selected contract binds the per-operation route choices as well as
the registered claims, operations and theorem roles. Pass
`--expected-contract-digest` before `query` when an independent selection
is required. A changed role is not a selected direction.

### Evidence freshness

A required scenario or coverage plan is not a recorded execution.
`query --report evidence --observations REPORT` checks the existing
observation format against the selected contract, source closure, toolchain,
actual inputs, invocation, worker identities, receipt files and required
scenario families. Scenario-level status is separate from application to
any selected operation or route.
A count must match its receipt; a replay endpoint must agree with the
accepted-block ledger. A passed summary with no supported receipt
projection is `reported`, not `fresh`. Only explicitly associated families
are evidence for an operation. Other scenarios of its owning rule are
navigation, not credit for that operation.
An observation of a configured profile alone does not establish that a
particular local, hybrid or comparison worker was used. Record the exact
invocation/route and profile, input, and executable identities for any new
worker evidence. Offline reference/FFI setup results are compiled
observations, not kernel proof artifacts, and do not qualify per-block
validation.

The report separately labels records from the existing
[delivery applicability metadata](../maintenance/applicability.json).
Original executions retain their original bindings; rereading original
receipts is reconsumption, not fresh execution. An unchanged-dependency
reuse decision needs an explicit impact argument at the selected source,
configuration, route and tools for the claim being carried forward;
the report retains the delivery's argument and scope rather than
revalidating it against the current tree. Unavailable inputs and work
not run are separate. Regenerating this document or a selected contract
does not refresh old receipts. A proof-only change does not by itself
require a rerun of an otherwise unchanged native workload.

## Experimental NU8 source assessment

Read-only assessment of `experimental/nu8` at
`64cc57f2b8d9f553584d73fc4cf386e9e00624a7`, compared to the main delivery
base `facb98d9e52f93f50e61f283c5534f7f218a5b24` (common ancestor
`a36fc3b908c2c08dc737a4a6c1576077ced35bb4`). The branch was read from its
own Git objects, not from main's NU8 documentation. The Lean toolchain and
Zebra gitlink are unchanged between those revisions; the Lake build and
selected integrity contracts differ. The shared stable `Zcash` umbrella is
unchanged between those tips and does not export the NU8 modules. Main's
historical checks stop at configured NU7; its NU8 registry is metadata
and its supported historical route refuses NU8.

| Dimension | Experimental branch at this revision |
|---|---|
| Source and applicability | `Zcash.Network.NU8` keeps draft ZIP 248/280 metadata (unpublished Mainnet, proposed Testnet 4,726,000) separate from the configured overlay. `Experimental/NU8/Policy/SelectionSpec.lean` selects an explicit activation, exclusive successor bound if present, original parent/header and old history root. V5/V6/V7 are checked in the supported modern interval with V7-specific bundle and sighash policy. Sprout JoinSplits and Sapling/Orchard coinbase are not admitted there; historical blocks on the same path use the historical rules. No activation or deployment on a public chain is inferred. |
| Construction and direction | `Experimental/NU8/Acceptance/Admissibility.lean` defines `Prescription.after`, `RawTransition` and `ScopedProgress` separately; indexed source realization in `NU8SourceAction*` and `NU8SourceSapling*` feeds the original proof and signing sites. `NU8LateWorker.lean` connects supported reached refusals to the selected worker under explicit stage services. This is not a proof of every malformed or unsupported path. |
| Adoption and composition | `NU8SelectionMain.lean` invokes the selected worker with the local Action checker. `NU8SourceOpening.lean` binds raw genesis, historical input positions and key selection to startup. `selector_worker_concrete_source_session` and `selector_worker_concrete_recorded_source_session` (`NU8SelectionSessionConcrete.lean`) follow actual retained commands and reached stops; the latter retains the same live owner's reached debit history. The supplied host includes file and ordered attempt effects, not a guarantee of persistence or future availability. |
| Local, hybrid, positional, comparison | The branch's `nu8_acceptance` and `nu8_selection` are opt-in. Dedicated local checks the covered original historical and modern operations in process; dedicated hybrid retains ordered historical kind-3 PHGR only. Positional defaults and optional comparison retain their selected native authorization, header, recovery or tree operations. Component-only comparison cannot override local failure or establish a consensus negative on disagreement. |
| Residual boundary | The branch separates selected keys and deployment, compiled host and reached service conditions, and finite eligible selection from accepted public ancestry. Individual and audit modes still check every applicable SpendAuth. Only conditional V7 Ironwood SpendAuth can skip individuals on eligible positives; the charged bad-event/owner/entropy/transport premises are separate from valid-input progress. The original proof and Binding still run. Installed private-state monetary conclusions need extraction, binding, authenticated starting inventory and backing; public accounting does not observe private openings. |
| Evidence | Source inspection and Git comparison only. No branch elaboration, verification run, binary, offline checker, public activation evidence or axioms census was re-established. No main receipt was attributed to this branch. |

The branch model has 289 operation registrations (252 shared IDs with the
base, 37 branch-only and six base-only); seven shared operation records
differ. The branch has 1,819 claim registrations, of which 508 IDs are
branch-only and 26 base IDs are absent from the branch. Its stored
contract lists 1,756 claims at selected digest
`dc0f01ec343f2eb28b6364846b626f3d99f57db7596c7ab9d3564d3e01451eb9`;
63 branch registrations are not in that selection. These are stored-source
counts, not a current elaborated audit. Shared
IDs do not imply identical executable dependencies. The branch adds
mixed V7/PQ and active-value economics and their live selection proofs;
it also changes shared historical sources. It neither inherits the
main delivery's new proofs by name nor qualifies main's stable route.

## Source and execution boundaries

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

Use `python3 -B tools/zpoon.py contract consistency` for a fast comparison
of registered claims, operation owners, theorem roles and configuration
pins. It neither builds Lean nor updates the selection. It cannot certify
an edited proof body. The elaborated audit remains necessary.

In `query --report routes`, an `application_module` owns a concrete use
or a boundary contract, not an independent pure specification. Its
`rule_specifications` must still be public through `Zcash.Spec`. The audit
checks the application’s actual exported owner and the facade’s exact
ordinary, private and meta crossings into Runtime. Circuit lookup and
layout contracts describe the compiled JoinSplit gadgets, not public
transaction specifications.

Some setup and historical workers import proof-carrying code. Inspect both
the paths and the non-theorem references when changing one: e.g. the
startup proof is not a predicate run on a block, but selected scalar
packing is used by the verifier. Changes to a reviewed path, its import
flags or those references invalidate that review. New routes are not
approved by regenerating the selected contract. The two offline Sprout
foreign declarations additionally require the reviewed standalone target,
compiler metadata, source and link inputs. Neither those identities nor
the Lean fallback equations prove a linked implementation.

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

The selected Script history workers and original-byte probe were built at
`2c6b1474b3d686d07be1dddc9ff83b39854de8ce`. The joint and bare histories
stop at the first shielded authorization (H108); H101 reaches funded
HASH160 and CHECKSIG. The retained trial changes a verification after one
private step. The transaction probe covers other signing eras and both
single-owner profiles without replaying a second full chain. V1 coins
were supplied, not derived from those histories. These are separate
observations from the installed public clients and current contract audit.
No V7 Script execution is claimed.

## 3. Run the registered checks

These are the gates for registered qualification, not the [edit loop](development.md#edit-loop)
or the [affected integration checkpoint](development.md#integration-checkpoint).
Do not relabel a focused checkpoint as complete bounded qualification.

Use the [native setup and fixture recipes](native-checks.md) to provision
Linux, the pinned tools and Zebra, and `INPUTS`, the root of the corpora,
adapters, parameters, and upstream source archives. Use the profile to
select the corpus and pin its inputs. If generating a continuation, keep
the checked predecessor bytes and indexes; the producer's writable state
is not a replay input.

Set `ZPOON_EXPECTED_CONTRACT_SHA256` to the independently selected digest.
Select a single `PROFILE` for the registered integration lane or run the
complete bounded suite to qualify all required profiles. The integration
command already runs the full pure `check` preflight; don't repeat that
preflight separately for the same selected source and contract. Each command
that writes observations uses a fresh child of `RUN`.

For the pure CI gates (no native inputs):

```sh
: "${ZPOON_EXPECTED_CONTRACT_SHA256:?set the selected contract digest}"
export ZPOON_EXPECTED_CONTRACT_SHA256
RUN=$(mktemp -d)
python3 -B tools/zpoon.py consumer
python3 -B tools/zpoon.py check
python3 -B tools/zpoon.py docs --check
python3 -B tools/zpoon.py adversarial --tier fast --run-dir "$RUN/fast"
```

For provisioned qualification, select the required scope:

```sh
python3 -B tools/zpoon.py verify --suite integration --profile "$PROFILE" \
  --inputs "$INPUTS" --run-dir "$RUN/$PROFILE"
python3 -B tools/zpoon.py verify --suite bounded --inputs "$INPUTS" --run-dir "$RUN/bounded"
```

Public CI runs the pure checks and fast cases. The full bounded suite runs
on a provisioned Linux host and includes all required profiles and the
mandatory adversarial campaign. It does not include a long Mainnet replay.

The [greatest-work gate](historical-validation.md#greatest-work-selection)
uses the same `INPUTS/branch` Script authority as seed backing. For a portable
review, verify the separately authenticated distribution with a trusted reader
before reconsuming the contained observations. Upload **every** `part-*.tar.xz`
and the exact external `index.json` together. Communicate the expected
`INDEX_SHA256` separately, not by hashing the recipient's copy. Without the
index or that expectation the delivery is incomplete. `EXTRACTED` must be fresh:

```sh
python3 -B tools/work_delivery.py verify --index "$DIST/index.json" \
  --sha256 "$INDEX_SHA256" --dest "$EXTRACTED"
python3 -B tools/work_qualification.py --portable-root "$EXTRACTED/source" \
  --output "$EXTRACTED/work" --expected-contract-digest "$CONTRACT"
```

This does not run extracted code, rebuild Lean modules or validate the
availability of excluded native binaries. Use a matching independently
selected checkout for both reader commands.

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
a later rule. The other three campaigns record attributable proof-script
failures, not impossibility of proving the altered propositions.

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
