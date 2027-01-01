# Using the pure Lean library

The Lake package is `zcashLean` under `lean/`. Pin the dependency and use
`leanprover/lean4:v4.37.1` in the client's `lean-toolchain`. For example,
start with [PublicClient.lean](../examples/public/PublicClient.lean) and
this `lakefile.toml`. Replace the URL with a repository containing the commit;
a local `file:///` remote works without any hosting service. Replace the
revision below with the full commit ID from that checkout (`git rev-parse HEAD`).

```toml
name = "zpoonPublicClient"
defaultTargets = ["public_client"]

[[require]]
name = "zcashLean"
git = "file:///absolute/path/to/zpoon"
rev = "<full commit ID>"
subDir = "lean"

[[lean_exe]]
name = "public_client"
root = "PublicClient"
```

For local development replace **all three** Git fields with
`path = "/absolute/path/to/zpoon/lean"`. Run `lake update` to provision,
then `lake build public_client`, `lake env lean --run PublicClient.lean`
and `.lake/build/bin/public_client`. Commit the resolved client manifest.
No ZPOON runtime, tests, native provider, Zebra or parameters are needed.
The package pins Mathlib and its complete Lake closure, even for a client
that imports no algebra modules. Lake may clone the whole repository;
that is not permission to import its verification harness.

From the ZPOON root, `python3 -B tools/zpoon.py consumer` checks the ordinary
public target inventory in `examples/public/lakefile.toml`, builds every
target, checks each resolved import closure, and runs each interpreted and
compiled against the working copy. For a fresh, isolated installation use
Darwin's `sandbox-exec` or Linux `bwrap` (Bubblewrap with network and PID namespace
support), with the pinned native Lean toolchain and `file` on `PATH`.
The paired checkpoint targets native Darwin arm64 and Linux x86_64.
Only pinned upstream dependencies may be carried between builds. Keep each
platform's first-party objects, executables and optional pairing archives
separate. A timeout, missing library or unavailable sandbox is an operational
failure, not evidence for or against consensus validity. For example:

```sh
python3 -B tools/public_consumer.py --git-url "file://$PWD" \
  --revision "$(git rev-parse HEAD)" --target public_client --visibility
```

Omit the Git URL and revision together to check a fresh copy of the working
sources instead. The driver validates Lake's dependency selection, checks
imports, and verifies that the build and execution cannot reach the host
network or original checkout after provisioning. For repeat runs,
`--dependency-cache /path/to/lean/.lake/packages` can point at an already
provisioned, same-platform upstream cache; only the locked dependency
checkouts and their build outputs are staged, never a first-party Lake build.
Use `--workspace-dir` to put the disposable build under an existing directory
outside the checkout's parent. Keep the toolchain and linker outside that
parent as well. The quick `tools/zpoon.py consumer` command does not claim
sandbox isolation. The separate
[downstream suite](../examples/downstream) includes integration examples with
runtime backends and external vectors; these are not pure install prerequisites.

`redjubjub_client` and `redjubjub_balance` are ordinary historical examples.
The separate `equihash_client` needs original headers; it is not an omitted
test in the ordinary aggregate. Run it explicitly with
`python3 -B tools/public_consumer.py --target equihash_client --equihash-headers HEADER_200 HEADER_48`.

The opt-in linked `sapling_proof_client` checks the original Spend 0 and
Output 0 at transaction 1 in the retained V6 proof-bearing block; it also
requires rejection at the pairing equation after changing only the Output
public input. Pass the original block bytes with `--sapling-proof-block`.
`SaplingCircuit` shows how checked setup certificates for the selected key,
matrix and parameter bytes supply the setup premise of an exact Spend
circuit opening. `SaplingConstruction` checks the public witness-building
theorems without repeating the construction campaign.

To run the offline association checker as a linked external client, select
`--target sapling_setup_certificate_client` and pass `--sapling-cert-files`
with the original Spend matrix, parameters and phase-1 m17; the original
Output matrix, parameters and phase-1 m13; and finally the shared original
phase-1 m1. This runs both role checks with the same executable, in separate
processes. `--sapling-cert-timeout` sets the operational timeout per role.
Certification is separate from transaction authorization and is not a
claim about ceremony honesty or knowledge extraction.
For the optional faster evaluator, select `sapling_setup_certificate_accelerated`
instead and pass `--sapling-cert-link SHIM_OBJECT RUST_ARCHIVE` built for the
same host. The report identifies those native inputs separately. The
accelerated result depends on the native pairing calculation agreeing with
the Lean pairing equation; the linked positive and negative controls are not
a proof of that agreement.

The opt-in `nu8_local_sapling_client` links the public experimental bridges
for local Sapling and its acceptance lifecycle. `NU8BatchPublication`
elaborates the conditional publication theorem. `NU8LocalPublication` uses
the actual mode-selecting worker and reads installed local evidence and
its session from a successful publication. See [the retained selection
conditions](nu8-consumers.md#opt-in-ironwood-spendauth-batching). These
proof clients do not run the worker campaigns.

## Typed experimental validator

Import `Zcash.Validator.NU8` deliberately. The
[external client](../examples/downstream/NU8Validator.lean) opts in to
`Zcash.Validator.NU8.Proofs` for source-to-worker results. Neither promotes
experimental rules or the formal verifier to `import Zcash`.

* `openGenesis` takes the original deployment bytes, execution policy, limits
  and raw genesis. The pinned H600 overlay is explicit. Legacy and modern
  signature rules are not interchangeable. Use `.local` for receipt-free
  validation. Only hybrid PHGR can consume external proof receipts (`phgrJobs`).
  A missing anchor is not research mode.
* `current`, `receive`, `receiveAfter`, `refresh` and `validate` keep the source
  and parent attached to the live owner. `nominate` returns a ticket for the
  eligible retained winner, not a publication. `install` rechecks its suffix;
  use the returned `installed` state, `committed`, refusal and progress. Retry
  with a fresh nomination. `Publication.deliver` records output failure without
  changing the decision. `observe` reads the installed state and accounting.
* `checkpoint` moves a live session into a single-use `openCut` capability.
  Use `retained h rank` on the reopened handle to recover a checked ancestor
  or a side tip. A rank alone cannot turn an unchecked notice into a tip.
  Old tickets and submissions cannot be resurrected by a rewind or by moving
  back to equal bytes. Close the handle or unused cut. This is process-local,
  not durable storage or fork choice over unseen blocks.
* Individual validation is the default. A `BatchBudget` belongs to the live
  session. `setAuthorization` does not replenish it. Failed work, retry and
  strict audit can each cost credit. Audit of a later suffix does not certify
  earlier conditional ancestors. Separate malformed input, unsupported policy,
  quota, rejection, stale ownership and operational error from delivery status.
  An unfunded strict group returns `.quota` before reservation. An invalid
  historical Sapling signature or proof is a rejection, not a provider outage.

Use `Error.category` and `Error.code` for stable classification. Match the
payload for the exact rule and original occurrence, not diagnostic text.

| Observation | What it establishes |
|---|---|
| `malformed` | Inspect representation provenance: wire decoding, transport and a bad caller argument have different boundaries. |
| `rejected` | Distinguish a historical branch error from a modern rule with `occurrence` and `site`. The tag alone is not a proof of source invalidity. |
| `deferred`, `unsupported`, `context` | Distinguish a later clock observation, a different supported deployment and an unavailable or mismatched parent. |
| `quota`, `operational` | Resource and available counts where known, versus a failed service, association or mandatory spool. Neither is a negative proof verdict. |
| `ownership` | Stale or closed; a stale plan is not a retry capability. |
| Checked, not installed | Retain the checked contender. Only a selected publication can replace the incumbent. |
| `committed` and delivery | `notRequested`, `complete` and `incomplete` describe output separately. Observe the installed result before taking further action. |

The facade and stream selector use the same recorded `Selection.completeM`
and `Selection.publishM` calls. `NU8Worker.validate_return` and `install_return`
connect the typed decisions to those calls; `install_delivered` covers output.
For local original inputs, `Opening.openGenesis_complete` and
`Opening.receive_complete` produce the live setup and receipt facts.
`Proofs.validate_received_complete` takes these facts, the checked parent and
an original candidate with capacity at the reached operations. It yields the
actual `validate` result. `nominate_complete` and `install_complete` cover the
selected replacement. `InstalledSource.receiveRetained` continues from that
publication. `InstalledSource.debits`, `deterministicMoney` and
`conditionalMoney` keep the same returned book and owner; the last result
requires the lifetime bad-event exclusion, not just valid-input progress.

For the reached local failure relation, `Proofs.validate_late_refuses`
returns the typed refusal and the next owner. `install_late_refuses`
covers the exact private prefix of a nominated replacement, followed by
a supported negative site. `RefusedSource` and `StoppedSource` retain
occurrence, ancestry and debit facts; `staleRetry` rejects reuse of a
spent generation. `UnchangedAncestry.receiveRetained` continues from
the incumbent. These results need the stated source, selected deployment,
prior history, capacity, lock, reference and spool effects. A negative
aggregate alone is not a member rejection; conditional success requires
the original lifetime qualifications for soundness. A rejected or private
branch supplies no additional installed backing. The external
`lateRefusalThenCheck` example checks a healthy submission under a fresh
capability on the returned handle.

The continuation is conditional on the actual installed owner returned by
reception, not success from every possible world. `retryQuotaAfterOne`
continues from an interrupted private suffix under the stated lock and host
operations. The typed resolver carries the selected rule, transaction and
optional input or output index. An oversized genesis is malformed caller
input; an undecodable deployment document is malformed transport input.
See [source sessions](nu8-consumers.md#one-selection-from-genesis-through-activation)
and [operating conditions](nu8-resources.md#capacity-on-the-streamed-workers).

## Route assurance

Read each row as a conditional claim about the named route, not a claim
about every consumer of a primitive. This checkout targets historical
V1–V6 through its configured cutoff and opt-in V7 after NU8 activation.
Exact proof declarations and requirement IDs are in the
[coverage catalog](consensus-coverage.md); execution and its applicability
are tracked separately in [qualification](qualification.md).

Here **S-NU8** means the bounded synchronization observations produced at
`1487b894d8c6`: historical inputs H0–H109, a read-only Orchard inclusion
check and modern spends H599–H603. All three modern launches used
`--legacy-h600` to overlay activation on an otherwise unscheduled profile.
**N** means the local-Sinsemilla observations at `6e7c61bbb9ca`, reconsumed
by the feature reader at `3512954c7ef6`. The qualification index separates
these records from the integrated NU8 execution at `f4ccafc4de8b`.
**J-E** denotes the synchronized historical worker from `b3ea61d085b5`
replaying H0–H109, with the original H108 native inputs/receipts retained
under their earlier producer identities. The joint historical run at
`9b479746f845` adds local Pedersen, both signature families, original-header
Equihash, concrete hashes and Sinsemilla, including the independent Script
finisher. `ccc0b4936be0` repeats the H0–H109 cut with the empty Sapling
tree checked before genesis publication. Neither is a post-activation run.

| Route and entrypoint | Domain and local work | Checked conclusion and what remains | Consumer and evidence scope |
| --- | --- | --- | --- |
| [`--local-action-authorization`](ironwood.md) | Historical workers, `nu8_acceptance` and `nu8_selection`. Covered historical occurrences and mixed V5/V6/V7: local proof, Binding and individual SpendAuth; only the V7 Ironwood SpendAuth group may instead use its selected owner. Composes with `--local-sapling`. | No native authorization for covered jobs. Conditional positives require the charged owner and bad-event exclusion, not an individual verdict. Older profiles, recovery, Script and tree providers retain their own boundaries. | `IronwoodLocalPublication`, `NU8LocalPublication`, `V7Lifecycle`. Only fresh rechecks confer the new assurance. |
| [`Zcash.Experimental.NU8.Monetary`](nu8-consumers.md#installed-monetary-accounting) | Source-derived economic rows, activation, retained candidates and fresh publication. | Exact V7 turnover without an aggregate cap; legacy checked stages, bound settlement, extraction, initial cut, services and conditional batch charges remain distinct. | `NU8Acceptance`, `NU8Capacity`, `NU8MonetaryPublication` |
| [Local NU8 execution](nu8-consumers.md#one-selection-from-genesis-through-activation) | Original raw genesis, historical prefix, fresh selection and mixed activation through `nu8_acceptance` or `nu8_selection`. | `ExecutionConfig.local` has no external consensus verdicts. `.hybrid` retains just historical PHGR. Conditional batch, opening and deployment premises remain. | `LocalStatePublication`, `NU8Acceptance`, `NU8Capacity`, `NU8MonetaryPublication` |
| `Zcash.Runtime.Historical.StatePublication` | `--local-state-trees` and `--local-coinbase-recovery` on historical and retained workers. | Source-bound local append, anchor and Sapling and Ironwood recovery results; external meanings only for residual jobs. | `LocalStatePublication` |
| `Zcash.Primitives.Ironwood.Selected` | Original, fixed and post-NU6.3 Orchard proofs at the selected occurrence. | The original insecure circuit provides no knowledge result. Proof-only and comparison modes remain post-NU6.3. | `OrchardHistoricalAuthorization` |
| [`--local-ironwood`](ironwood.md) | Historical V5/V6, supported NU6.3 and later eras; same concrete verifier for the distinct Orchard and Ironwood occurrences. Keeps only native SpendAuth and Binding receipts for those bundles. Composes with `--local-sapling`; `--compare-ironwood` instead keeps the aggregate native gate. | `validateWithLocalIronwoodM_source`, `publishLocalIronwood`, `Finished.Source.ledgerDelta`, `LocalInstalled.openFinishedBundle`. Original bytes and rows, actual returned proof evidence, installed accounting and exact retained cut. Signature/provider and conditional opening, extraction and lifecycle premises remain. | `IronwoodLocalAcceptanceClient.lean` imports the opt-in legacy-format entry. Ordinary `import Zcash` does not import the formal verifier. |
| `nu8_acceptance`, `nu8_selection` with `--local-recovery` | Configured post-activation V6/V7 original coinbase Ironwood Actions. Run the V3 recovery plan once per occurrence; V5 or absence requires no work. Retain complete plaintext, including the memo, against each original Action. | `Zcash.Experimental.NU8.Acceptance.LocalRecovery` connects recovery to settlement and installed outputs. Authorization, deployment, fees, payout rules, parent history, tree and proof conditions remain; no SDK recovery worker is required. | Opt-in `python3 -B tools/public_consumer.py --target NU8LocalRecovery`. Funded V6 and overlay V7 observations are distinct configured histories, not public ancestry. |
| Same workers with `--compare-recovery` | Local recovery and the separately launched SDK must agree on the associated output and operation transcript. `--recovery-worker PATH` selects a distinct recovery provider for native or comparison mode, not a local fallback. | Disagreement is a provider refusal, not consensus invalidity. The default native-only mode is not evidence of local recovery. | Original memo disagreement and successor: `6bea54f9b5`. Ordered standalone collectors, actual SDK handoff sizes and comparison before V7 selection: `d374709dfb`. |
| `Zcash.Primitives.RedJubjub.verify`; `Jubjub.decode` | Explicit canonical encoding, cofactored role-specific equation and byte-level challenge. Raw decoding is not the contextual non-small-order check. | `verify_iff`, `challenge_eq`, `Jubjub.laws`. The literal bases are fixed; `Use.protocol` identifies them with a supplied FindGroupHash interpretation only under `ProtocolBases`. No signing, generator independence or hardness claim. | `redjubjub_client` exercises torsion-preserving signed scaling, original H429 V6 SpendAuth and Binding, and refusal on changed role or message. These are value inputs, not an installed H429 transition. |
| `Zcash.Primitives.Jubjub.GroupHash`; `Zcash.Primitives.RedJubjub.Protocol` | Exact 64 ASCII beacon bytes and eight-byte domain, canonical decode, cofactor clearing and bounded first-success counter. | `Generator.derived`, `Role.base_derived`, `Use.protocolDerived` specialize the fixed bases without an external agreement premise. No independence, random-oracle or universal success claim. | Shared fixed-base and six-segment derivations from `4ea2c8109bd2`; `sapling_grouphash_client` executes a binary search input and checks literal outputs. |
| `redjubjub_history … --local-pedersen`; `pedersen_branch` | Historical canonical depth-32 tree and V5/V6 funding `Gd` and note-commitment replay. | `Protocol.combine_eq`, `noteCommit_refines`, `ConcretePedersen.truthful`. The surrounding validator still needs the original receipt, decryption, other recovery calls and proof meanings. | `9b479746f845` reached a nonempty Sapling tree, H108 recovery and the funding gate, then H109. No local V7 tree claim. |
| `nu8_acceptance` / `nu8_selection --local-redjubjub` | Configured V5/V6 shared and V7 per-site Sapling messages, exact spent contexts, ordered SpendAuth and recomputed Binding key. | `NU8RedJubjub.collected` relates the serial and parallel receipt collector to the ordered checks. `Installed.inventory`, `validateM_installed`, `publication` and `CheckedInputs.protocolSignature` cover validation and use. Native observations, Groth16, circuit semantics, other authorization, recovery, header, tree and certified-parent conditions remain. | `d67480abe422`: mixed legacy/PQ, V6 withdrawal and two-Spend zero-balance V7. `5761577f5e6d`: combined parallel and selection with local Sinsemilla, RedPallas and Bonsai. `13301009b9aa`: relinked collector, combined serial, parallel and replacement. No post-activation Equihash or policy change. |
| [`--local-sapling`](#individual-sapling-proofs) | Historical V4–V6 `redjubjub_history` and `pedersen_branch`; no native Sapling authorization job. | `validateExactLocal_sound`, `stagedLocal_success_source`, `LocalCompletion.noSaplingReceipt`. Prepared originals and residual provider meanings remain required. | `SaplingLocalPublic` consumes original-site and conditional lifecycle results. `delivery_combined.py` and `sapling_local_controls.py` check mixed execution and retained replacement. |
| `--local-groth16` | Historical V4–V6 comparison only, matched native combined receipt required. | Original proof, role, inputs, ordinal and Binding. Not witness extraction. | `SaplingCircuit` checks the shared selected setup and historical opening API. |
| [`--spend-batch conditional` / `audit`](#quantified-ironwood-spendauth-batching) | Configured NU8 acceptance and retained selection. Only eligible V7 Ironwood SpendAuth groups. | Conditional publication outside charged bad events; audit checks each member. Proof, Binding and other sites stay separate. | `nu8_parallel_batch_publication.py` records the actual controller, work and published state. |
| `redjubjub_history SHA BLAKE --local-redjubjub …` | Historical V5/V6 original Spend and binding sites only; full prepared-job association before attribution. V4 stays on its prior route. | `finish_sound`, `finishM_sound`, `Use.statements` and `Scope.installed` derive the local signatures; native Groth16, circuit interpretation, extraction/security and commitment premises remain. | `redjubjub_balance` uses the indexed theorem. J-E locally checked a genuine V5 binding and Action sites; the wrong reported binding key retained H107 and the original H108 and H109 then installed. Prior V5/V6 Spend observations keep their original identities. |
| `mixed_block_commitments_probe … --local-equihash GENESIS_RAW`; `historical_branch_probe … --local-equihash GENESIS_RAW` | Historical `(200,9)` or `(48,5)`. Exact genesis and candidate header bytes, checked solution and counted work. Omit the option for the native-only solution route. | `checkCandidate_source`, `localEquihashInstalled`, `localEquihashGreatest`. Header receipt and target, median time, difficulty, Merkle root, sigops, availability, accepted-origin and other provider premises remain. Neither a source-check failure nor a local-time deferral implies a bad Equihash solution. | `equihash_client` checks both original header profiles. J-E checks H0–H109 with an enabled original-header gate. Historical option does not compute post-activation Equihash. |
| `nu8_acceptance` / `nu8_selection --local-sapling` | Configured historical replay and retained V4–V6 rechecks; mixed V5/V6/V7 admission. Original ordered Sapling proofs, source-derived signing messages and recomputed Binding key, including output-only and zero-balance bundles. | `SaplingLocal.v7Proofs`, `installedIO`, `installedBatchIO`, and `installedEdge` expose checked proof inputs, exact accepted rows and the returned state. Other primitive boundaries and conditional Ironwood bad-event premises remain. | `NU8LocalSaplingClient`; see the [mode and residual matrix](nu8-consumers.md#local-sapling-authorization). |
| `nu8_acceptance` / `nu8_selection --local-equihash` | Configured post-activation NU8. The counted verifier checks the complete original header and solution at the admitted `(200,9)` or `(48,5)` profile. The historical prefix is separate. | The local exchange removes the external solution meaning. `NU8EquihashPublication.attempt_installed`, `publication_certified` and `publication_source` compose it with both local trees and signature gates. Contextual target, work, difficulty and time, deployment, proof and recovery meanings, and certified histories still apply. `--compare-equihash` requires an associated agreeing native result; it cannot supply the local verdict. | The explicit `NU8EquihashRuntime` proof client selects the retained publication endpoint. Native/default and opt-in worker results keep their producer identities. The `(48,5)` component checks do not constitute a configured replacement run. |
| [Sapling lifecycle](#conditional-sapling-lifecycle) | Historical V4–V6 Spends and verified creators. Original ZIP 243 or modern common message, selected anchor occurrence. | Both mixed finishers check the inputs. Publication, extraction, opening alternatives and accounting use one retained occurrence under the stated laws. | `V4SaplingInputs`, `V4SaplingLifecycle`, `SaplingLifecycle`; configured H431 distinct anchors. In the same H432 block, V5 transaction 1 and V6 transaction 2 spend distinct H429 outputs at positions 124 and 122 respectively. The H433 activation case uses a separate deployment. |
| [Historical JoinSplits](historical-validation.md#local-sprout-construction) | Admitted effective V2, V3 and V4. Separate transaction signature, proof inputs, global append and local anchor traces. | `CheckedJoinSplit.statement`, `SproutCheckerRefines.joinSplits_after_recovery`; explicit native and circuit premises. PHGR compatibility is **not** knowledge soundness. | `SproutTree`, `SproutJoinSplit`; configured PHGR installation and retained refusal; shared V4 H431 Groth16 observations. |
| [V7 Sapling](#conditional-sapling-lifecycle) | Scheduled V7 Spend, resolved row and per-site signatures in mixed acceptance and retained selection. | `publishedEdges`, `ConcreteSpend.checkedSteps`; local RedJubjub, fixed tree history, conditional proof openings and paired binding. | `NU8SaplingInputs`, `NU8SaplingLifecycle`; configured A433 and A600, not public ancestry. |
| `Zcash.Chain.Historical.SaplingAuthorityProofs` | Synchronized historical V5/V6 indexed accepted Spend API; concrete PRFs, position mixing and authority equations. | `FixedSaplingStep.concreteSpend` and `ConcreteSpendAt.witness` connect the same original proof/signature and installed nullifier to witness equations under explicit verified-batch and verifier meanings. No new runtime private preimage or V7 adoption. | `sapling_prf_client`, `sapling_authority_client`; component and accepted-use evidence are separate. |
| [`--local-recovery-keys`](historical-validation.md#local-recovery-keys) | Historical workers only: reached Sapling V5/V6 and post-NU6.3 Ironwood V6 coinbase recipients and multiplications. | `RecoveryKeys.saplingInstalled` and `ironwoodInstalled` bind the original recovery sites. AEAD and, for Ironwood, diversify hash and commitment meaning remain. Ordinary proof, funding, completion and branch publication are still required. | `recovery_keys_client`, `recovery_keys_installed`; synchronizing the historical API does not adopt it in V7 acceptance. |
| [`--local-recovery`](historical-validation.md) | Historical checked-history and retained workers only: reached Sapling V2 in V5/V6 coinbase and Ironwood V3 in post-NU6.3 V6 coinbase. Adds local authenticated decryption for both pools and local DiversifyHash and NoteCommit for Ironwood to the existing keys, hashes and Sapling commitments. | `Zcash.Chain.Historical.RecoveryLocal` binds local recovery to original installed sites and matched funding obligations. No external deterministic recovery-operation meaning in this mode. Receipt association, authorization/proof meaning, tree and header checks, original state and predecessor fidelity still apply. | `recovery_local_installed` is a pure installed-use client. Worker execution and retained-history readback are separately identified in qualification; this historical option is not a V7 recovery mode. |
| `mixed_block_commitments_probe --checked-history`; `MixedBlockValidation.validateExact` | Historical V1–V6. Exact original spans, resolved context, header policy, state effects and checked append; native primitive exchanges. | `validateExact_success_source` and `validateExact_success_admission` attach source and time eligibility. Need truthful primitive/authorization exchanges, parent fidelity and admitted deployment. A supplied prefix is not authenticated ancestry. | `PublicClient.lean` / `public_client` is a pure boundary smoke. Through H109, S-NU8 compared the worker’s emitted `installed` summary and `modern` pool snapshot with both RedPallas modes. Full pure/staged state equality was checked within each RedPallas mode, not across modes. |
| `mixed_block_commitments_probe --concrete-blake-history` or `--concrete-sha-history` | Historical opt-ins: local BLAKE2b-256 batch and MMR, plus selected Sapling and Ironwood recovery hashes. SHA mode adds block SHA-256/SHA256d, Script SHA256, HASH256, the SHA leg of HASH160 and legacy signing hashes. | `ConcreteBlake.staged_success_pure`, `ConcreteSha.validateExactM_installed`, `finishMConcreteRecovery_success_truthful`. RIPEMD160, SHA-1, signatures, proofs, provider-internal hashing, recovery AEAD/group/commitment operations, header, tree and parent conditions remain. See [SHA dispatch](concrete-sha.md). | `Blake2bClient.lean` / `blake2b_client`, `Sha256Client.lean` / `sha256_client` ran in S-NU8. S-NU8 did not execute either worker option. |
| `redjubjub_history`, `redpallas_history`, `pedersen_branch` with `--local-script-hashes` | Historical V1, effective V2 (including raw aliases), and V3–V6: local RIPEMD160, SHA1, SHA256, HASH160, HASH256, and legacy signing SHA256d. | `Zcash.Validation.Historical.ScriptHashesProofs` gives the raw-byte equations. `ScriptCertified.hashes_input` retains reached verification meanings. `AcceptedInput.hash_operand_domain` derives the 520-byte bound and standard SHA-1 length for the indexed VM operand, not for signing preimages. | `script_hashes_client` checks the leaf equations and published vectors. Original Script outputs on main are prior observations, not fresh execution on this branch. |
| Same workers with `--local-ecdsa` | Reached ECDSA verifies the selected key, strict-DER prefix and raw 32-byte message locally, including false trials. It also uses local SHA256, HASH256 and the SHA256 half of HASH160. | `Zcash.Validation.Historical.ScriptEcdsaProofs` gives exact admission and true/false verification meanings. `ScriptCertified.ecdsa_input` retains RIPEMD160 and SHA1 meanings, including RIPEMD160 applied to the raw SHA256 intermediate in HASH160. A false trial is not Script rejection. | The original-transaction `script_vm_probe` can exercise this route with supplied coins; this does not authenticate ancestry. |
| Same workers with `--local-script` (or both standalone flags) | Both operations run before historical Script continuation; signing messages still use the original format-specific schedule. Native receipts, independently selected block SHA and BLAKE, trees, headers, recovery and shielded authorization retain their own requirements. | `Zcash.Runtime.Historical.ScriptLocalProofs` connects the actual callback to replay; `Zcash.Chain.Historical.ScriptInstalled` exposes installed and published source inputs, reached hash/verify results and the retained-veto retry. The combined path needs no foreign Script primitive meanings but still depends on prior history and unrelated provider refinement. | `script_local_installed` consumes `published_input` and the reached verification meaning; its executable checks one known V5 P2PKH vector, not a block transition. Main's configured H108/H102 histories are earlier observations under their original identities. This synchronization does not adopt either primitive for V7. |
| `nu8_acceptance` / `nu8_selection` [local Script options](nu8-consumers.md#local-legacy-script) | Configured V5/V6 signing modes and V7 legacy inputs. Owned hashes and ECDSA are evaluated before VM continuation in serial and bounded parallel collection. | `ScriptLocal.v7_input` and `old_input` bind the resolved coin and reached event; combined mode needs no external Script primitive meanings. Separate receipts, PQ, header, recovery, shielded and ancestry assumptions remain. | `NU8ScriptLocal`; mixed H602 acceptance, late refusal and retained publication with H603 continuation. Not a claim that every standalone primitive vector is a valid block. |
| `mixed_block_commitments_probe --sapling-recovery-history` | Ordinary `finishM` with recovery diagnostics and optional pure replay, not the concrete recovery-hash preflight. | Ordinary finisher premises remain. Diagnostic output does not establish recovery or provider truth. | The diagnostics mode was not executed in S-NU8. |
| `redpallas_history --redpallas-history`; `--sinsemilla-history` | Historical V5/V6 Action sites; local deterministic signatures with original common message per bundle. Sinsemilla option computes separately owned Orchard and Ironwood trees. | `Installed.protocolSignatures` derives role bases through GroupHash; `finishMConcreteSinsemilla_success` and `History.protocolCut` connect the actual request and installed history to the protocol tree and empty root. Native proof/receipt meaning, redundant root checks, Sapling and other provider truth, bounds and predecessor fidelity remain. | `RedPallasClient.lean`, `GroupHashClient.lean`, `SinsemillaClient.lean` and matching executables. S-NU8 ran both modes through H109, including 64 H108 Action comparisons in the local mode and a healthy retry after receipt/provider controls. The slice reached Orchard, not funded Ironwood. |
| `Zcash.Chain.Historical.Ironwood.contribution` | Additional single-bundle formal check, supported post-NU6.3 inputs only. | `Input.check_iff` relates the typed decision to the formal verifier. The contribution needs exact accepted source rows, selected deployment and proof/transcript, represented primitive compatibility, fixed bases, extraction and residual binding/opening conditions. | Explicit legacy `ironwood_client` permits the experimental Ironwood bridge only through its named import. S-NU8 recorded Verifier, Installed, Comparator and Modern closure audits, not the H424 Recorded audit. See [the distinct H424 fixture and lock](ironwood.md). No formal result replaces the native verdict. |
| `Witness.retain` / `view`; `Lifecycle.checked` / `AcceptedLifecycle.consume` | Historical original Orchard/Ironwood occurrences and retained cuts; indexed inclusion, interval answers, updates and conditional spend/accounting composition. | `view_at_cut`, `update_checked`, `consume`. Certified history and initial-root premises; private extraction for supported circuits, positive old value, canonical compression compatibility, exclusion of exceptional paths and padded leaves, note/key consistency and commitment/opening conditions for stronger conclusions. | `WitnessClient.lean` / `witness_client`, `LifecycleClient.lean` / `lifecycle_client`. S-NU8 had two Orchard events. Of four SDK queries, only Orchard position 0 at size 2 returned a path. Three returned absence; stale/unavailable refusals and continued readback were also checked. No funded Ironwood witness or lifecycle spend in that slice. |
| `nu8_acceptance` / `nu8_selection` (without local options) | Configured NU8. Local block SHA, exact typed resolution, fees and both lockboxes, native Script/PQ and shielded jobs, interpreted Action exchange. | `Acceptance.validateM_concreteSha_sound` and `Selection.source_greatest` require parent, deployment, authorization, header/time and tree meanings. Retryable future time is not a permanent verdict; publication compares known eligible checked histories only. | S-NU8 ran the default cryptographic backend with `nu8_acceptance --legacy-h600`, not default `nu8_selection`. Its 11 ordinary-client receipts and opt-in import inventory do not attest a `NU8Consumer` build. The integrated gate checks that aggregate separately. |
| `nu8_acceptance` / `nu8_selection --local-redpallas` | V7 original per-site messages, including Binding. Serial and parallel individual mode compare the local checks with native verdicts. For eligible batch jobs only Binding is compared locally; [the batch owner handles SpendAuth](#quantified-ironwood-spendauth-batching). | `RedPallas.validateM_installed`, `Installed.authorization` and `RedPallas.publication`; fixed role bases are used, but the generic protocol theorem still requires `FixedBaseAgreement`. Header, Action/Sapling exchanges, aggregate proof, remaining receipts and predecessor truth stay explicit. Batch aggregate alone cannot publish. | `NU8RedPallasComposition` in the opt-in aggregate. S-NU8 `nu8_acceptance` ran serial and parallel-width-two modes: three distinct original Orchard H603 sites, unchanged state on bad Orchard and Sapling signatures, healthy successor; no generic local-RedPallas selection campaign in that slice. |
| `nu8_acceptance` / `nu8_selection --local-bonsai` | Reached PQ Script sites in the configured NU8 route, sharing the selected SHA. | `Acceptance.validateM_local_sound` derives verifier refinement, not provider truth, SHA implementation, signature security or public ancestry. Native SHA remains in this route. | `V7PQ` in the aggregate. S-NU8 did not run this option; N exercised it together with local Sinsemilla, not as a standalone S-NU8 route. |
| `nu8_acceptance` / `nu8_selection --local-sinsemilla` | Opt-in historical replay and replacement through configured NU8: separate local Orchard and Ironwood compression. RedPallas is selected after activation, with the [same override for batched SpendAuth](#quantified-ironwood-spendauth-batching). Local Bonsai is a separate option; Sapling and redundant native append checks remain. | `ProtocolSinsemilla.validateM_installed`, `installed_v7` and `publication_without_action_appends` link local trees and installed use sites to publication. No Action-exchange truth, Action empty-root, or role/base-agreement premise; `HistoricalSource` and `Residual` still require an authorized original prefix and other native meanings. Exact checked publication, deployment, local time, native proof/signature comparisons and remaining providers are still required; no formal Ironwood or security claim. | Opt-in `NU8ProtocolSinsemilla` proof client and private audits. N recorded mixed serial, width-one and isolated width-four lanes, including combined Bonsai; funded cross-activation replacement changed both local roots after a late refusal and published the checked successor. See [mode and proof scope](nu8-consumers.md#protocol-derived-action-trees-and-redpallas). |
| `nu8_acceptance` / `nu8_selection` [`--local-pedersen`](nu8-consumers.md#protocol-derived-sapling-trees) | Configured mixed V5/V6/V7. Extend the parent with original ordinary Sapling outputs and use the installed root in the MMR. Add `--local-sinsemilla --local-redjubjub` for both local trees and both signature checks. | `ProtocolPedersen.validateM_installed`, `Installed.extension`, `output_at` and `history_handoff` derive the tree result from local compression and the profile check. `NU8PedersenPublication.publication_source` covers the combined production selector. Certified predecessor and eligible histories, historical source and resource conditions, proof, recovery and transparent provider meanings remain explicit. The tree option alone does not change Equihash. | Opt-in `NU8ProtocolPedersen` and [IO publication client](../examples/downstream/NU8PedersenRuntime.lean). Serial, parallel and retained comparison runs identify their own worker builds. No positive Sapling coinbase case. |
| `Zcash.Primitives.Poseidon`; `Zcash.Pools.Orchard.Nullifier` | Pure explicit inputs. Ordered canonical 32-byte field words and a full represented Pallas point; base-field reduction before scalar interpretation. | `hash_schedule` and `deriveBytes_readback` give the selected arithmetic and exact encodings, not a valid-note certificate, an injectivity claim, or PRF security. | `PoseidonClient.lean` / `poseidon_client` is a legacy-format value client. Original P arithmetic and SDK observations belong to Main `67fe160f5cae`; a current external run is separate evidence. |
| `Zcash.Chain.Historical.Ironwood.Poseidon` | Historical post-NU6.3 V5/V6, selected original Action and common bundle message. `poseidonCompatible` supplies the used primitive profile; `poseidonAlternatives` retains classified extraction failure. | `composePoseidon` associates the exact returned witness and insertion with that Action. Requires a matched producer, event exclusions for the insertion branch, certified and observed history, root agreement, authorized site, returned rows and binding residuals. Note/path exceptions remain. | Opt-in `HistoricalPoseidon` legacy proof client and `PoseidonBridge` private audit. Original P native inputs, state and healthy continuation are reconsumed under their original identities. No new historical worker result, runtime preimage checker, or post-activation V7 adoption is implied by these imports. |
| `Zcash.Experimental.NU8.Acceptance.Lifecycle` | V7 Orchard and Ironwood Actions selected from an installed transition with connected historical and modern ancestry. | `consume` yields the matched producer's failure alternative or its indexed witness, canonical original nullifier bytes, insertion and conditional anchor origin. Opening, no-repeat and balance consequences retain their security, path and accounting premises. | Opt-in `V7Lifecycle` proof client and private audit. `nu8_v7_lifecycle` observes actual native and formal decisions, not extracted private notes. |

Deterministic signature correctness is not unforgeability, and derived bases
do not establish generator independence. A successful formal check does not
manufacture an extracted witness; named upstream native-evaluation roots are
recorded separately from ordinary logical axioms. Exact historical inventories
do not authenticate the live public chain. The old `maintenance/index.json`
capsules retain their original identities (including `no_mathlib` where
recorded) and are not current qualification.

## Individual Sapling proofs

Import `Zcash.Primitives.Groth16.Verifier`. `checkSelectedSaplingProof`
uses the built-in historical key for the typed Spend or Output, the seven
or five explicit inputs and the exact 192-byte proof. The IC constant is
added once, outside that list. `decodeProof_iff` and `decodeKey_iff`
characterize exact encodings; `decodeKeyPrefix_iff` explicitly allows the
remaining parameter file. `PreparedKey.verify_iff` and
`checkSaplingProof_iff` conclude the individual reduced-pairing equation.
They do not construct witnesses. The BLS12-381 implementation uses the
[EthLib port](https://github.com/ethereum/EthLib/tree/ed875221f0708d5dd52096020423ddbc54185de3)
([CC0-1.0](../lean/Zcash/Primitives/EthLib/LICENSE-CC0)), not a pairing service.
The field tower, groups, compression and pairing include the proof dependencies
of `PairingAte`, `G2Compress` and `G2Subgroup`. Imports gain the
`Zcash.Primitives` prefix; namespaces and the Mathlib pin are unchanged.
Shared modules are reused, including `Base/Proofs/Except` without the four
unused upstream lemmas. Hash-to-curve support for cofactor certificates is
proof-only. The upstream Lake package, VCVio, consensus, BLS signatures and
Ethereum precompiles are not selected.
`Zcash.Validation.Historical.SaplingGroth16.checkLocal` selects every
Sapling authorization site from the original prepared block. V4 uses its
ZIP 243 branch, a separate anchor per Spend, and legacy nonce decoding
before NU5 versus canonical decoding from NU5. V5/V6 use the original
common signing digest and resolved context. Every nonempty bundle needs
Binding, including output-only and zero-balance bundles.

`finishLocal` and `finishLocalM` return the authorization with the actual
accepted result. The ordinary candidate is not installed first. A local
proof or signature failure cannot be overruled by a native receipt.
`LocalCompletion.noSaplingReceipt` excludes those receipts; remaining jobs,
including tree and recovery work, retain their own checks. See the
[worker modes](historical-validation.md#local-sapling-on-retained-branches).

The `--local-groth16` **comparison** path still needs a matching combined
receipt. In the V5/V6 comparison API, `finish_sound`, `finishM_sound` and
`Retained.saplingUse` bind individual equations to the underlying indices.
The receipt is not a native per-proof verdict. Neither path establishes
knowledge of a private witness.

## Sapling circuit statements

Import `Zcash.Chain.Historical.SaplingSelectedCircuit`. Supply the decoded
Spend and Output artifacts to `SaplingCircuit.checkSystems` once, not as
part of transaction validation. `Circuit.spend_sound` and
`Circuit.output_sound` recover the public vector and the concrete statement
from **any** satisfying assignment of a matching system. The same field
lookup supplies all witness projections. The Output recipient is a 256-bit
word; Merkle inputs retain their 255-bit representatives; zero value waives
the root equality, not the nullifier. The leading one is confined to the
primary vector and the constant IC term.

`AcceptedUse.selectedCircuitOrdered` uses the V5/V6 comparison finish.
`ConcreteSpendAt.selectedCircuitOpening` and
`ConcreteOutputAt.selectedCircuitOpening` specialize it at original indices.
`AcceptedV4SaplingUse.selectedCircuitOrdered` uses the separate V4 proof
check. The selected [setup relation](historical-validation.md#historical-sapling-setup-association)
fixes the Bellman QAP and ordered commitments for the actual key, parameter
file and captured matrix. `SaplingCircuit` is an ordinary downstream client.
`HistoricalSetup.certify_sound` derives public admission and the algebraic
relation on the same files. Import
`Zcash.Pools.Sapling.Circuit.HistoricalSetupReplay` for `certify_replay`:
that same successful call also links the ordered 97 public contributions
to the final delta encoded in the selected file. This is not evidence that a
participant was honest or erased secrets.
The opening API consumes those checked certificates,
not an assumed relation or a successful byte-admission log. The extractor must
still return satisfying assignments for this transcript in plan order. Neither
knowledge security nor the Rust recorder and compiler are proved by these
implications. The rule does not require the validator to obtain private
assignments or change the default native balance path.

For construction, import `Zcash.Pools.Sapling.Circuit.WitnessConstruction`.
`WitnessConstruction.check` compares the ordered system, including the
primary density rows. Given that gate and a semantic witness,
`spend_complete` and `output_complete` construct satisfying assignments
with the supplied primary vector and exact witness readback. The Spend
constructor takes a valid 32-level trace (`WitnessFill.SpendDomain`) and
preserves each chosen 255-bit representative. It does not impose a
canonical encoding or discard the trace on a zero-value Spend. The Output
domain does not decode the recipient as a curve point.

For represented public inputs, `spend_iff_assignment` and
`output_iff_assignment` characterize existence of a satisfying assignment.
`spend_domain_iff_assignment` also fixes the path trace. The downstream
`SaplingConstruction` example applies arbitrary-assignment soundness to
the builder's actual result. This is separate from transaction validation,
SDK witness generation and extraction from historical proofs.

Historical interfaces do not change the post-activation V7 Sapling
contract. V7 always has separate messages per signature site and its own
deployment checks. The default and `--local-redjubjub` retain native
Groth16. `--local-sapling` selects local proof and signature authorization
in both the mixed suffix and its historical prefix.

## Quantified Ironwood SpendAuth batching

`nu8_acceptance` and `nu8_selection` take `--spend-batch conditional CAP WIDTH QUOTA`
or `--spend-batch audit CAP WIDTH QUOTA` before the deployment arguments.
Without this option, publication continues to require individual checks.
For `batchMode`, per-session preflight and revalidation, see the
[worker contract](nu8-consumers.md#opt-in-ironwood-spendauth-batching).
`Selection.BatchPublication.sound` derives greatest work over the retained
eligible tips and installed-state certification outside `TranscriptBad`.
`adaptive_batch_publication_error_le` relates each used positive to the
issued request and row on the realized validator path.
`adaptive_batch_publication_lifetime_error_le` charges
the sum of the session caps, truncated at one. Both require source/provider
refinement, live readback and conditional coupling, not global independence.

`tools/nu8_parallel_batch_publication.py` records and reconsumes real worker
sessions. The older `SpendBatch.Quantified` pilot below does not publish.

A positive conditional result skips the eligible individual SpendAuth
calls. Its source conclusion requires absence of the relevant batch bad
events, not an assertion that the worker tested that absence. Strict audit
checks that both the remaining attempts and the individual quota cover
the entire group before spending either budget. A negative aggregate
requires ordered individual fallback for attribution. Insufficient quota,
failed entropy or transport, and stale ownership cannot publish. Proof
and Binding remain checked on the same candidate; neither Orchard nor
V5/V6 Ironwood becomes eligible. No signature format changes.

With `--local-redpallas` or `--local-sinsemilla`, an eligible packet carries
native proof and Binding receipts, **not** individual native SpendAuth
verdicts. The local comparison checks Binding. For SpendAuth, audit obtains
all individual decisions from the owner, while a positive conditional group
needs none. Ordinary individual mode and ineligible jobs keep the original
per-site comparisons. Sinsemilla tree computation is independent of this
choice.

The locked `reddsa` 0.6.1 and `pasta_curves` 0.6.1 comparison uses the original
R, verification key and message, personalized BLAKE2b-512, and the negative of
the individual residual in the signed MSM. The Action key has a separate
nonidentity guard. After parsing the group, the worker allocates 16 bytes per
encoding-valid prefix member. It screens the whole allocation before serving
pairs of little-endian 64-bit words, low first. Zero or a duplicate anywhere
in this group aborts without resampling. A malformed suffix cannot give a
positive but can consume a nonempty prefix. Failure to fill, an unexpected RNG
call or consumption count, lost transport and insufficient quota are operational,
not evidence of an invalid signature. This comparison actor is stateless across requests:
the caller must compare the complete issued owner, generation and ordered sites.

For `N = 2^128`, `h` distinct admitted earlier coefficients and `m` current
draws (`h + m ≤ 16`), there are `N^m` equiprobable raw vectors and
`(N-h-1) · … · (N-h-m)` admitted ones. The prime-order nonzero residual has
at most one completing coefficient after fixing the others. The ideal false
positive probability is at most `1/N` raw and `1/(N-h-m)` conditional on passing
the draw checks, **not** conditional on seeing a positive. Singleton invalid
and malformed equations have zero error. All-valid inputs succeed when screening
and provider operations complete. The separate ideal draw-abort bound is
`(m(h+1) + m(m-1)/2)/N`.

`Session.original_action_error_le` charges each opportunity, including retries
and restarts. Conditioning on the full past, freeze the inputs before fresh
coins. With per-node coupling deviation at most δ and native exchange/equation
mismatch at most μ, the bound is `B(2^-128 + δ + μ)`. The ideal one-group
bound is `2^-124`; an example cap of 1,024 attempts gives `2^-118`. The pilot assumes a cap. The publishing worker enforces its configured
cap (0–1,024) within a session, not across processes. No unlimited-retry guarantee,
native arithmetic proof or OS entropy inference follows from the byte count.

`Run.Accounting.prefix_cost` bounds aggregate calls by `ceil(n/width)`, ordered
individual calls by the smaller of remaining group quota and attempted members,
and logical allocation by 16 times the attempted prefix length. Filled and
fully consumed coefficients may be fewer; these are not physical OS read or
memory bounds. Group size and width are 1–16; a natural quota saturates at 16.
Serial and strict preflight a full pass. For an admitted original Ironwood
request, `Evaluation.strict_quota_refusal` proves that an underfunded audit
returns operational quota refusal before entering any chunk: no attempted
chunks, aggregate or individual checks, logical coefficient bytes, accepted
ranges, or invalid-Action attribution. `Evaluation.prefix_cost` includes
that zero-work path and preserves the existing bounds once the run enters.
`NU8QuantifiedBatch.twoMemberAuditQuotaOne` shows that even an affordable
first chunk does not start when the whole two-member audit is underfunded.
Conditional negatives get one ordered pass if funded. A later operational
stop preserves earlier diagnostic receipts without publishing a verdict for
the candidate. See `tools/nu8_parallel_batch_focus.py` for the genuine V7
comparison and separate test-only entropy controls.

### Local arithmetic and the standalone pilot budget
`SpendBatch.localEquation_iff` identifies the executable Pallas fold with
`chunkEquation`. `Opportunity.evaluateLocalWire_matches` uses the actual
allocation and the preceding admitted history. `ClosedLedger.reported`
identifies a conditional range with its retired request, ordered members and
coefficient bytes. `ClosedLedger.accept` runs the session replay and group
collector, matching the original invocation, mode, width, effective quota and
ordered conditional ranges. `ClosedLedger.original_action_error_le` consumes
the decoded ledger and this checked result. It charges the entire session cap,
not just completed calls. Its bound is `B(2^-128 + δ + μtransport)`
under original plan coverage, conditional entropy coupling and a bound on
transport mismatch. `OwnedSession.readback` matches the entire recorded ticket
row to the supplied coupling path; `collect` checks the actual individual
vectors against the original roster before the guarantee applies.
`ClosedLedger.execution_bound` links the collector to the same contiguous
`Execution.Observed` segment, entered-prefix resource limits and the original
`Session.original_action_error_le` event. It also requires full typed job
ownership: an encoded roster alone does not identify a prepared candidate.
There is no native arithmetic assumption for the local fold.

The opt-in owner `tools/nu8_parallel_batch_owner.py` takes `Session(B)` with
`0 ≤ B ≤ 1024`. It checks the active selection and reserves a slot under the
same lock, before requesting entropy or issuing a chunk. A stale selection
cannot complete an abandoned attempt. Abandonment, retry, worker failure
and returning to the same parent never refund the slot. A new process starts
a distinct session, not a continuation with restored credit. Across sessions
charge their combined caps. The ledger, transport binding and OS randomness
are implementation premises, not consequences of the Lean probability bound.

The pipe serializes complete exchanges, correlates the actor's reply with the
invocation, and retires the channel after uncertain delivery. Only the key and
roster gate runs before debit; the signature prefix belongs to the reserved
slot. The owner checkpoints observed allocations and individual outcomes.
`NU8SpendBatch.readClosedLedger` joins those observations in issue order,
including charged losses and retries. Failure of transport before entry
does not consume a ticket. Its selected roster is authenticated
separately by the original V7 source check. A changed-message control is not
an original authorization claim. JSON interpretation, live owner integrity,
compiled code and OS entropy are external boundaries.

The H601 pilot used **B = 8**, two original Actions and 192 logical coefficient
bytes. The Darwin Lean worker and Linux x86_64 `reddsa` comparison saw the
same draws. `python3 -B tools/nu8_parallel_batch_session.py check PACKET`
replays observations; it neither samples again nor publishes. From `lean/`, run
`lake --offline env lean --run Tests/NU8OwnedReadback.lean PACKET/run.json`
to compare reservations, draw history and delivered values with local arithmetic.
`NU8OwnedBatch` is the public typed Plan consumer. `Tests/NU8OriginalLedger.lean`
uses the prepared H600 parent and the original H601 group in a separate
one-slot run. It joins the transported allocation and reply to the original
roster and consumes the checked group. This readback is not a proof of plan
coverage, entropy quality or validity of a published block.
## Historical JoinSplit signatures

`Zcash.Primitives.Sha512` exposes `digest`, `digest_eq_spec`, `digest_size` and
`digestLE_toNat`. Its EthLib port (CC0, revision
`9b9654b59f3711584dca6b5e6d3b6605726b364b`) covers whole-message padding,
chaining and serialization. Below 2^125 bytes the 128-bit length is exact;
outside that domain the total extension records it modulo 2^128. The digest is
64 standard-order bytes. Ed25519 reads those bytes as one little-endian integer
after hashing the **original** R, key and signing message, not normalized points.

`Zcash.Pools.Sprout.Statement.Ed25519.Verify` separates three decisions. All
require S below the subgroup order. `verifyProtocol_eq_true_iff` uses full-group
natural multiplication and the full challenge. Before Canopy the normative
relation has eleven raw R exclusions and an exact equation. From Canopy, ZIP 215
allows the specified noncanonical encodings and checks the cofactored equation.
`verifyLegacy_eq_true_iff` instead models the deployed non-COMPAT sodium check:
nonzero raw key, twelve raw R exclusions, reduced challenge and byte equality
with canonical recomputed R. The extra exclusion is `2p+1`. The proven order
of the standard base does not justify reducing scalars on arbitrary points.
Legacy-to-protocol transfer requires challenge-action agreement. These are
proofs about the Lean relations, not proofs of the C or Rust implementations.

`Zcash.Chain.Historical.SproutLocalJoinSplit` exports `finishLocalSignatures_at`
for the original transaction key, signature and signing digest at an installed
site. `finishLocalSignaturesM_authorization` requires truthful staged hash and
tree calls. `switchSproutLocalSignatures_authorization` handles retained edges
from locally checked history. None requires native signature truth for a new
local success. `finishLocalSignatures_statement` still requires the separate
proof provider, indexed extraction and circuit correspondence. See the
[worker modes](historical-validation.md#local-joinsplit-authorization) and
`Sha512` and `SproutJoinSplit` downstream clients. These are historical
checks only: configured NU8 retires these formats. No V7 JoinSplit
authorization or post-activation Sprout installation is added.

## Local Sprout Groth16

Import `Zcash.Chain.Historical.SproutLifecycle`. `SproutProofAt.originalGroth16`
links the checked equation to the original proof span, scheduled transaction
and exact row. `SproutProofAt.assignFromLocalGroth16` uses that local
proof and the transaction's local signature. It still needs extraction and
correspondence for the selected statement; it does not mint a native
verdict. The [SproutLifecycle client](../examples/downstream/SproutLifecycle.lean)
uses the resulting assignment for the selected old slot. See the
[worker modes](historical-validation.md#historical-sprout-proof-ownership).

### Selected JoinSplit circuit and setup

* [SproutCircuit](../examples/downstream/SproutCircuit.lean) imports
  `Zcash.Pools.Sprout.Circuit.WitnessConstruction`. Given an exact
  `JoinSplit.check` match, `JoinSplit.sound` projects **any** satisfying
  assignment with this primary vector. `JoinSplit.complete` constructs
  all wires from `Statement.Holds p w`, with the same `p` and `w` on
  readback. `JoinSplit.represents_iff` fixes both before quantifying over
  auxiliary wires. There is no assumption of a wallet-generated assignment.
* [SproutSetup](../examples/downstream/SproutSetup.lean) consumes the
  `CertifiedCircuit` returned by `CertifiedCircuit.ofFileCertificate` or
  `CertifiedCircuit.load`. The [offline producer](../tools/sapling-setup/README.md#compiled-lean-sprout-certificate)
  runs `HistoricalSetup.certifyFiles` on the original parameter bytes, ordered
  matrix and radix-21/radix-1 bases, then recognizes that same matrix. Checker
  soundness is a theorem about a successful return. A compiled run also trusts
  file I/O, the compiler and named arithmetic primitives. Neither a Rust report
  nor a digest constructs this object; execution is not kernel evaluation of
  embedded historical files.
* [SproutAssurance](../examples/downstream/SproutAssurance.lean) uses
  `loadInstalled` to obtain `SproutProofAt.assignCertified` at an original
  installed proof span. `NU8FrozenSprout.loadFrozen` specializes the same
  result to the returned winner, including the signed discrepancy.
  The physical verification key must be the one selected by the local
  verifier. `ProofCall.Knowledge` is the remaining implication from this
  certified association and this equation to a satisfying assignment.
  Neither the checker nor a successful verifier extracts private data.
  `SproutInventoryContext.fromCertificates` selects once per post-cut
  occurrence. `fromCertificates_selection_adapter` reads back both that call
  and the adapter chosen for its deployment and era, including the distinct
  pre-Canopy revisions. `certifiedHolding` follows that same projected note to
  live membership or an actual earlier spend.

`Zcash.Experimental.NU8.Monetary.CertifiedFrozenSprout` specializes
`selectedFrozen` to the same historical openings. The
[NU8FrozenSprout client](../examples/downstream/NU8FrozenSprout.lean)
uses the winner's actual inventory and adds the opening cut's signed
public-minus-opened discrepancy to the ordinary deficit. This replaces
the reservoir; it does not add another asset or enable V7 JoinSplits.

## Conditional Sprout lifecycle

`Zcash.Chain.Historical.SproutLifecycle` follows one connected retained path.
`SproutAssignments` chooses one satisfying assignment per original proof, not
one per old slot. `SproutHistory.selectedLineage` follows the retained parent
cache and the actual row-by-row, transaction-local map, including replacements,
branching from an earlier root and reset at transaction boundaries. It does not
substitute the current tree or search for equal bytes. The local path position
and the creator's global installation ordinal can differ.

`SproutAssignment.consume` ties both hidden and public accounting, the installed
outputs and fresh ordered nullifier insertion to that assignment. Enforced
paths give an indexed creator, a specific compression collision or an unfilled
zero-leaf preimage. Only an unenforced zero-value slot may omit the path; its
nullifier still counts. `SproutCreatorAt.openingSource` selects a previous block
or an earlier JoinSplit in the same transaction. The 105-byte message binds the
opening up to a concrete commitment collision; a common address need not give
the same secret. `SproutAssignments.same_creator_collision` exposes the opening
or address-PRF event needed for a repeat. Equal secret and rho are excluded at
distinct connected slots by deterministic nullifier insertion, not PRF injectivity.

`SproutCheckerRefines.publishLifecycle` retains common-prefix assignments and
requires proof meanings only for the final `blocks.length` chronological edges
of a successful switch. `lifecycleAfterRecovery` uses the healthy switch's own
candidate count. Neither requires fresh extraction for retained JoinSplits.
Failed switches retain the active branch, not its generation; mutually
exclusive forks are not combined.
The downstream `SproutLifecycle` and `SproutInterstitial` clients use only this
public root. Witnesses and paths are proof inputs, never validator requests.
**Historical PHGR/BCTV14 is unsound.** No successful compatibility check supplies
knowledge soundness, extraction, a satisfying assignment or circuit correspondence.
Groth16 also retains explicit proof, setup and circuit assumptions. Imported
ancestry, hash exclusions and unrelated acceptance checks remain separate.

## Conditional Sapling lifecycle

Historical and post-activation Spends share a position-based opening
comparison, not a signing algorithm. On configured NU8, import
`Zcash.Experimental.NU8.Acceptance.SaplingLifecycle` explicitly.
`publishedEdges` and `RetainedEdge.selectSpends` recover the winning
image's checked transition, the original Spend and its resolved context.
`AcceptedSpend.localAuthority` uses the actual Spend message; the bundle
checks a separate binding message. Ordered proof extraction is conditional.
`ConcreteSpend.nonzero` compares the chosen historical V4–V6 or suffix
V5–V7 Output at its position, with path, point and commitment failure
alternatives. Creator verification and extraction concern the selected
coordinate on the retained historical edge or the accepted suffix, not
other histories. A repeated root does not identify a unique history cut.
`zero` waives membership alone; `checkedSteps` ties the same assignment
to the economic row. Freshness uses the current inventory, even for an
old anchor. The validator never requests a private opening. These results
assume the stated initial agreement, setup, proof, extraction and binding
laws; they do not authenticate arbitrary snapshots or public deployment.

With `--local-sapling`, import
`Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local` for the
receipt-independent variant. `installedSelectSpends` starts from the
actual ticket and preserves its ordered local authorization.
`AcceptedSpend.openCertifiedCircuit` consumes the certificate for the
selected keys, recorded circuit artifacts and original parameter bytes.
`CircuitSpend.localOrdinary` handles positive creators across activation;
`localInstalledNet` relates the same assignment to the actual economic row.
The local replay theorems use the returned selected path and source work
totals over the eligible retained set. The conditional batch theorem still
needs the exclusion of bad events from that path. Neither route proves
network-wide work maximality or derives private witnesses from verification.

```sh
python3 -B tools/public_consumer.py --target NU8SaplingInputs --target NU8SaplingLifecycle
python3 -B tools/public_consumer.py --target nu8_local_sapling_client
```

The historical mixed finishers require original-byte V4 and JoinSplit
observations. `SaplingV4.check` and `checkM` compare each Spend's own
anchor, the ordered proof inputs and the ZIP 243 common message, including
the binding signature of a nonempty bundle with zero balance. This is not
the V5/V6 shared-anchor layout. Verify the selected opening with
`RetainedV4SaplingLifecycle.matchCreator`; `publishedV4SaplingLifecycle`
selects the installed Spend, not an arbitrary candidate. Both V4 and
modern Spend consumers use the creator edge's parent, original bytes,
receipt time and accepted result. Equal projected outputs on a different
deployment cannot supply its call. For zero value no origin is asserted.

`Zcash.Chain.Historical.SproutJoinSplit` connects the original transaction
signature and each selected PHGR or Groth16 proof to both installed leaves,
the fresh nullifiers and the public delta. `CheckedJoinSplit.statement`
requires the precise native calls, signature interpretation, extraction
and circuit correspondence. **Historical PHGR/BCTV14 is unsound.** Passing
the strict legacy verifier establishes compatibility, not knowledge of a
witness. Neither the installed result nor the supplied examples infer
extraction from acceptance. These APIs do not extend any retirement height.

```sh
python3 -B tools/public_consumer.py --target V4SaplingInputs --target V4SaplingLifecycle --target SproutJoinSplit
```

## Sapling consumers

Use `python3 -B tools/public_consumer.py --target sapling_grouphash_client
--target pedersen_client` for the shared generators and local historical
tree/recovery APIs. `groupHash` is one shot; only `findGroupHash` appends
a counter in 0–255. Exhaustion and unavailable segments are not successful
identity outputs. `Zcash.Primitives.Pedersen.Protocol` keeps the canonical
516-bit Merkle input separate from raw circuit operands and from the 582-bit
note message. In the historical worker use `--local-pedersen` before
the initialization frame; see [retained branches](historical-validation.md#local-sapling-on-historical-retained-branches).

`python3 -B tools/public_consumer.py --target nu8_redjubjub_client` opts
into `Zcash.Experimental.NU8.Acceptance.RedJubjub`. The historical clients
do not import this bridge. The local gate compares *individual* signature
results only after associating the entire reached report. Provider
disagreement is not a consensus signature rejection. The current native
proof check and the ordinary publication barrier are still required.
An unsupported Sapling signature variant at the typed checker is a
capability refusal. Invalid metadata or an inactive bundle can instead fail
consensus admission before the signature checker runs.

The separate [production IO consumer](../examples/downstream/NU8RedJubjubRuntime.lean)
uses ordinary and meta imports of the RedJubjub acceptance and publication
modules. It applies the ordered collector, configured admission, retained
switch and fresh replacement theorems. The linked executable checks the
original binding-only callback, typed metadata refusal and both policy
refusals; the external driver does not run it interpreted. It does not
extend the pure client's import surface.

```sh
python3 -B tools/public_consumer.py --target NU8RedJubjubRuntime
```

The opt-in [Pedersen publication proof client](../examples/downstream/NU8PedersenRuntime.lean)
uses ordinary imports of `Zcash.Runtime.NU8PedersenPublication` and
`Zcash.Runtime.NU8LocalSaplingPublication`, plus a meta import of the former.
It checks production admission and publication with both local trees, and
the local Sapling worker's installed inventory. It neither runs a worker
nor uses `import all`. The separate
[OffPath control](../examples/downstream/NU8PedersenRuntimeOffPath.lean)
uses private staged tree definitions and is not an external target.

```sh
python3 -B tools/public_consumer.py --target NU8PedersenRuntime
```

## Local historical recovery

Import `Zcash.Primitives.ChaCha20Poly1305.Proofs` for the typed IETF AEAD
interface and `Zcash.Pools.Orchard.Recovery.CommitmentProofs` for the
protocol Ironwood DiversifyHash and NoteCommit result. The historical
`Zcash.Chain.Historical.RecoveryLocal` completion and funding checks
retain the original-site and parent associations. The default and
`--local-recovery-keys` routes retain their own operation boundaries.
These checks do not change NU8/V7 recovery eligibility or provider meaning.

```sh
python3 -B tools/public_consumer.py --target chacha20poly1305_client \
  --target recovery_commitment_client --target recovery_local_installed
```

## Post-activation Equihash

The opt-in proof client imports only
`Zcash.Runtime.NU8EquihashPublication`, not a stable umbrella. It compiles
the bound-header and publication theorems; it does not run a worker.
The separate `NU8WorkerPublication` proof client imports
`Zcash.Runtime.NU8LocalActionExperiment`. Its selected local Action and
legacy worker results have different validator equations. The legacy
strict comparisons still require native Sapling proof verification
(`p.localSapling = none`).

```sh
python3 -B tools/public_consumer.py --target NU8EquihashRuntime
python3 -B tools/public_consumer.py --target NU8WorkerPublication
```

See [configured NU8 consumers](nu8-consumers.md) for mode selection and
worker scope. The historical `--local-equihash GENESIS_RAW` flag is a
different endpoint with a separate evidence cut.

## Reusable hashes

Import
`Zcash.Primitives.Blake2b.Digest` for
[standalone BLAKE2b](../examples/public/Blake2bClient.lean), or use
[the BLAKE2s leaf](../examples/public/Blake2sClient.lean). Neither leaf imports
validation or runtime code. `Zcash.Primitives.Blake2b.Proofs` provides the
whole-message refinements `hash256_eq_spec` and `hash512_eq_spec`.
See [source attribution](../README.md#license) for the original CC0 terms.
For the typed Zcash interfaces, import
`Zcash.Primitives.Blake2b256.Proofs`, `Zcash.Primitives.Blake2b512.Proofs` or
`Zcash.Primitives.Blake2s256.Proofs`. Use `hash` with exactly 16, 16 or 8 binary
personalization bytes respectively, or `unpersonalized` for all zeros. Results are
32, 64 or 32 raw bytes. These are separate unkeyed sequential modes, not prefixes
of each other. Each `hash_eq_model` applies to every message; the counters are
nonwrapping below 2^128 bytes for BLAKE2b and 2^64 bytes for BLAKE2s.

For SHA-256 and SHA256d, import `Zcash.Primitives.Sha256.Proofs`. `hash`
and `double` consume bytes, not hex strings. The [SHA client](../examples/public/Sha256Client.lean)
also uses `Transaction.Identity.PreV5.Concrete` to bind a V1 identity to an
interval inside a larger buffer. See [SHA refinement and limits](concrete-sha.md).
The pinned Git example above selects the stable shared library. For NU8 use
this branch's local package or pin its own revision.

## Concrete Pallas

Import `Zcash.Primitives.Pallas`. `decodeBytes_iff` equates success with
the original 32 little-endian bytes. `decodeBytes` rejects noncanonical
inputs; zero denotes the identity. `addBytes`, `scaleBytes` and
`bindingKeyBytes` propagate refusal. `bindingKeyBytes_encode` and
`bindingKey_spec` account for every commitment and subtract the signed
balance multiple of the value base. Algebraic permutation invariance
does not allow reordering Action occurrences.

Import `Zcash.Validation.Historical.Pallas` to use `realization`, `preflight`,
`acceptedUse` and `actionInstalledDeltas`. They retain the original block,
era, resolved job, occurrence, native meanings, receipts and state premises.
An inconsistent provider response fails correspondence, not consensus.
`protocolBases_iff` isolates `FixedBaseAgreement` at three sites; it does not
verify hash-to-curve, native cryptography or security. The selected
[Mathlib revision](../toolchains.lock.toml) and [curve port](../lean/vendor/NOTICE)
supply proof dependencies. The axiom and executable-substitution audits
are separate from dependency admission.

```sh
cd examples/public
lake build focused_client pallas_client
lake env lean --run PallasClient.lean
.lake/build/bin/pallas_client
(cd ../downstream && lake build PallasComposition NU8PallasComposition)
cd ../../lean
lake build +Zcash.Runtime.Historical.Pallas.Main +Zcash.Runtime.Pallas.Arithmetic
lake env python3 -B ../tools/pallas/inventory.py "$OUT/main-audit"
```

Set `OUT` to an absolute scratch directory. `pallas_historical` is the
explicit original-input worker. `pallas_arithmetic` is a qualification
target, not a verifier. Neither is imported by the public library.

## Pallas GroupHash

`Zcash.Spec` exports `GroupHash.Input.Frames`, `Fits` and `Registered` without
curve or execution imports. `Zcash.Primitives.Pallas.GroupHash.Profile`
connects those bytes to the actual frame builders, exact API acceptance and
bidirectional coverage of the fixed-point registry.

Import `Zcash.Primitives.Pallas.GroupHash`. `hash domain message` takes two
`List UInt8` values, including embedded zeroes and non-UTF-8 data. `none`
means the domain exceeds 227 bytes or the first BLAKE2b byte count
`160 + message.length + domain.length` does not fit in 128 bits. The group
identity is a valid `some` result. `hash_eq_some_iff` and `exists_unique`
relate it to the selected XMD, signed SWU and isogeny equations. Use `text`
only for textual sites; `specialize` keeps the supplied interpreter outside
the byte API's domain.

`Zcash.Primitives.Pallas.GroupHash.Bases` derives `fixedBaseAgreement`,
`bindingKey_spec` and `verify_iff` for that specialization. Import
`Zcash.Primitives.Pallas.GroupHash.Ledger` for the whole generator registry:
`ledger.s j` uses exactly four little-endian bytes for `j : Fin 1024`.
`fixed` also proves the canonical encoding and nonidentity at those sites.
The [external client](../examples/public/GroupHashClient.lean) checks a
non-registry input. Calculating public constants proves neither generator
independence nor random-oracle security.

Import `Zcash.Validation.Historical.GroupHash` for
`RedPallas.Installed.protocolSignatures` and the provider and local
`actionInstalledDeltasGroupHash` theorems. They discharge the named bases,
not the aggregate-proof, extraction or non-equivocation premises.

From the repository root, with `OUT` an absolute scratch directory:

```sh
(cd lean && lake build grouphash_vectors +Zcash.Primitives.Pallas.GroupHash.Profile +Zcash.Validation.Historical.GroupHash)
(cd lean && lake env lean ../tools/grouphash/Claims.lean)
(cd lean && lake env python3 -B ../tools/pallas/inventory.py --grouphash "$OUT/audit")
python3 -B tools/public_consumer.py --target grouphash_client --report "$OUT/client.json"
python3 -B tools/zpoon.py grouphash run --out "$OUT/native"
python3 -B tools/zpoon.py grouphash read --evidence "$OUT/native"
```

The live comparison needs the locked Cargo archives locally. The public
Pasta API accepts UTF-8 domains; a separately recorded SDK overlay exposes
binary domains and intermediate stages. The reader recomputes expectations
and compares retained observations, not the excluded executables. To regenerate
only the untrusted proof hints, run `lake env lean --run
../tools/grouphash/Certificates.lean Zcash/Primitives/Pallas/GroupHash 4`
from `lean/` after building the byte API and `Generators`.

### Reading a GroupHash review slice

`tools/grouphash/review.py issue` and `verify` apply the same checks to the
selected revision, source inventory, contract, audit compiler, public client,
gate exit codes and native receipts. A successful retained gate is not a
fresh run. `execution.reuse` names the earlier revision, evidence manifest
and observations reused, when applicable. The recorded H424 fixture is
selected but not executed. `claims.log` must be supplied and nonempty; it is
ancillary pretty-printed text, **not** a checked statement export. The
registered declarations and private audit roots are checked separately.

The public reader checks the parsed Lake selection and package inputs without
opening the original sandbox. The client-local raw manifest digest is a
recorded observation: the original Lake JSON bytes are not retained.
For this Lean 4.37.1 full public build, ordinary and meta edges to split
`module` sources in the package and vendored ports, and to the pinned
`Init`, `Lean`, `Std` and `Mathlib` imports, require `.olean`, `.olean.private`,
`.olean.server`, `.ir` and `.ir.sig`. Legacy package sources without a
`module` header require only `.olean`. Other external namespaces get partial
coverage. These records describe availability, not which regions Lean loaded.

The native reader checks the selected Lean release and source commit,
the observer manifest and lock, Cargo invocation, SDK source routing and
build/run identities. Only the combined review compares the worker's reported
Lean version to the audit account. An explicit worker override does not
establish execution of the selected build. Neither reader authenticates
excluded binaries, their derivation from source, or execution itself.

From a verified source export relocated to `main/`, with the independently
selected revision, source inventory and evidence manifest digest:

```sh
python3 -B tools/grouphash/review.py verify --revision "$REV" \
  --source-inventory "$INVENTORY" --archive "$ARCHIVE" \
  --manifest-sha256 "$PIN" --data "$OUT/evidence"
python3 -B tests/grouphash_review_controls.py --revision "$REV" \
  --source-inventory "$INVENTORY" --manifest-sha256 "$PIN" --data "$OUT/evidence"
```

The controls use disposable archives and newly selected hashes for semantic
faults. The separate original-pin control checks only transport integrity.

## Deterministic RedPallas

`Zcash.Spec` exports the wire admission, role selection and challenge model.
The focused entry adds the curve equation and its refinement.

Import `Zcash.Primitives.RedPallas`. `verify role key message signature`
takes the 32-byte key, arbitrary message and 64-byte signature. Use `.spendAuth`
or `.binding`. `verify_iff` covers both outcomes against `Valid` for the
named points. `verify_iff_protocolValid` requires `RoleBaseAgreement` for
just that role. The raw algorithm allows identity points and zero S; the
Action rules separately prohibit identity `rk`. See the [executable
client](../examples/public/RedPallasClient.lean).

Import `Zcash.Validation.Historical.RedPallas` for `verifyBundle` (original
block, era and resolved job) or the opt-in `validateExact` and `validateExactM`.
Pass the SDK `Attachments` in receipt order, with `none` on unrelated jobs.
`Installed.localAuthorization` and `Authorized.signatures` recover the
original SpendAuth and Binding equations at each present V5/V6 bundle.
`Authorized.acceptedUse` additionally requires `AggregateMeaning` on the
same proof inputs. The installed-balance theorem still requires fixed bases,
extraction for a supported revision and commitment security. In particular,
compatibility with the pre-NU6.2 circuit does not establish its soundness.

```sh
python3 -B tools/public_consumer.py --target redpallas_client
cd lean
lake build redpallas_history redpallas_vectors +Zcash.Validation.Historical.RedPallas
lake env python3 -B ../tools/pallas/inventory.py --redpallas "$OUT/redpallas-audit"
.lake/build/bin/redpallas_history "$SHA_BATCH" "$BLAKE_BATCH" --redpallas-history "$INITIALIZE" --note-tree "$NATIVE"
```

The history actor takes the existing checked-history frames with a full
`actionAuthorization` on each Action receipt. It still requires the native
Item. Local failure against an affirmative Item is `disagreement`; local
success against a negative Item cannot distinguish a bad proof from a native
signature failure. No refusal publishes a new parent. The default actor
and the randomized pilot have no new publication authority.

## Local historical Sinsemilla

Import `Zcash.Primitives.Sinsemilla` for `hash`, `hashToPoint`, `commit`
and `shortCommit`; malformed labels and lengths above 2,530 bits are distinct
from a well-formed computation returning `ok none`. `tree` is the canonical
tree adapter, not an unrestricted decoder. Import `Zcash.Primitives.Sinsemilla.Protocol`
for `protocolHash` and `protocol.compression`, and
`Zcash.Chain.Historical.SinsemillaConsumer` for original Action position,
installed leaf/root and witness update results.

Use `redpallas_history "$SHA_BATCH" "$BLAKE_BATCH" --sinsemilla-history "$INITIALIZE" --note-tree "$NATIVE"`
on the historical checked-history frames. `finishMConcreteSinsemilla`
computes the reply from the actual checked tree request; its observer only
records the reply. The corresponding pure finisher uses the same tree
interpretation. Orchard and Ironwood append and install separately, and
their installed roots feed history construction. Native Sapling, other
successful receipt meanings and redundant whole-tree comparisons remain.
`tools/sinsemilla/acceptance.py verify` reads its selected historical
campaign; this does not assert universal agreement with native code.
Importing these modules does not select a post-activation local Action provider.

## Ironwood formal route

Use the [Ironwood client](../examples/public/IronwoodClient.lean) with the
same `zcashLean` dependency and an ordinary, **non-`module`** Lean file.
The selected upstream verifier still uses the pre-module format. The
[public entries](ironwood.md) are explicit targets of the normal library
build, separate from `import Zcash`. A parser or hash client need not load
the verifier. `Zcash.Experimental.NU8.Acceptance.Ironwood.consume` also
requires the accepted resolved frame and the separately indexed signature
sites. The default V7 worker needs native proofs; `--local-action-authorization`
selects local proofs and Binding instead. The standalone historical
`LocalAcceptance` route can replace covered proofs but still requires signatures.

The historical IO publication client has a separate, explicit legacy import:
`Zcash.Runtime.Historical.LocalPublication`. The
[example](../examples/public/IronwoodLocalPublication.lean) starts at
successful worker returns, rather than a caller-supplied pure checker result.
`attemptWithLocalIronwood_joint` preserves both inventories on the returned
candidate. `publishLocalIronwoodM` reads the actual `publishM` result and
fresh suffix. Greatest work is over the eligible retained set. The retry
example uses the book returned by the failed operation in the same execution.
`redjubjub_history` uses a different IO entry point. Its publication proof
reads the staged local inventories, the selected pure replay and the state
returned to the next step. It covers both the local-only and comparison
routes. Signature-only replies have no attached native proof; comparison
still needs the full native verification and the local proof.

Resource bounds, truthful primitive exchanges, previous history and the
semantics of remaining native jobs are separate premises. On this branch
`standaloneAction` is the explicit capability passed to the historical
probe. The NU8 prefix, mixed acceptance and retained NU8 worker do not
supply it: their Action proof obligation remains native.

### Orchard Poseidon and nullifier derivation

In a non-`module` file, import `Zcash.Primitives.Poseidon` for `hash` and
`hashBytes`, or `Zcash.Pools.Orchard.Nullifier` for `derive` and `deriveBytes`.
The [value client](../examples/public/PoseidonClient.lean) checks ordered
fields including an independent pair, canonical-byte refusal and a
base-field wrap. Its readback theorem uses no Action verifier or witness.

For the conditional historical result, import
`Zcash.Chain.Historical.Ironwood.Poseidon` separately. The
[historical proof client](../examples/downstream/HistoricalPoseidon.lean)
consumes the original indexed Action, the origin-or-failure branch and the
concrete insertion. It is not imported by the module-system `NU8Consumer`
or stable `Zcash` façade. To check the reviewed opt-in inventory, run
`python3 -B examples/downstream/nu8_inventory.py`. To check the two named
clients from a fresh dependency checkout on macOS, use:

```sh
python3 -B tools/public_consumer.py --git-url "file://$PWD" \
  --revision "$(git rev-parse HEAD)" --target poseidon_client \
  --target HistoricalPoseidon
```

The private `Poseidon` and `PoseidonBridge` audits in
[Ironwood](ironwood.md#build-and-check) distinguish ordinary Lean axioms
from the pinned upstream Pallas/Vesta order and keygen certificates.
Ordinary validation still verifies an authorization proof without receiving
private preimages.

### V7 Action lifecycle

In a non-`module` file, import `Zcash.Runtime.NU8LocalActionLifecycle` for
the published path, including `Zcash.Experimental.NU8.Acceptance.Lifecycle`.
Use `Zcash.Runtime.NU8LocalActionSelected` for the module-system publication
interface. [Complete local Actions](nu8-consumers.md#local-action-authorization)
use the selected proof and Binding checks with individual, audit or
conditional SpendAuth. Only the conditional route needs exclusion of the
charged aggregate failures in place of individual positive equations.
The [V7 client](../examples/downstream/V7Lifecycle.lean) is separate from
`NU8Consumer` and the historical bridge. Use `select` with the original
transaction, pool and Action ordinals. `ScopeAt.relation` takes an explicit
witness; it does not extract one from an accepted signature. `consume`
requires a matching formal producer and can return a classified failure.
`ScopeAt.excluded` needs the corresponding exclusions. An anchor can be
older than the nullifier set against which the spend is checked. For a
replacement, `publishedInstalled` recovers the selected edge and child,
not just its parent. `ScopeAt.protocol_accounting` uses the selected
signature and commitment bases; security assumptions remain conditional.

For the actual returned image, apply `selected_publication`, then
`ImageFacts.v7Action` at the retained edge index. `ScopeAt.protocol_lifecycle`
uses the same extracted row for the concrete nullifier, its insertion into
the actual parent, and the bundle net installed in the child. Positive
origin is conditional on excluding the path and padding failures.
`Creation.retained_source` distinguishes an earlier historical creator
from a modern one. `creatorEdge` locates the latter within this image;
an earlier receipt is not upgraded to a local authorization by reuse.

```sh
python3 -B tools/public_consumer.py --git-url "file://$PWD" \
  --revision "$(git rev-parse HEAD)" --target V7Lifecycle
python3 -B tools/nu8_v7_lifecycle.py read "$OBSERVATIONS"
```

## Historical worker delivery

The shared [branch controller](historical-validation.md#historical-branch-controller)
stages ordered switches and returns `historical-report-v1` frames. The NU8
acceptance and selection actors retain `nu8-report-v1` and their own
attempt, publication and charge policies. `Zcash.Runtime.Report` and
`ReportRefinementMeasured` price the exact chosen document through its final
frame. Interrupted delivery does not reverse a successful publication.

## Historical monetary accounting

`Zcash.Chain.Historical.Monetary` exports the historical secure-cut inventory
and ledger lemmas. [CrossPoolComposition](../examples/downstream/CrossPoolComposition.lean)
uses supplied arithmetic examples, not an authenticated spend or a witness
extractor. The historical runtime monetary publication adapter belongs to
main. No V7 monetary theorem follows from reusing these definitions.

## Retained Orchard and Ironwood witnesses

Import `Zcash.Chain.Historical.Witness.Proofs`. The
[dependency-only client](../examples/public/WitnessClient.lean) runs with
`python3 -B tools/public_consumer.py --target witness_client`. Its small
projection and compression function exercise the API, **not** authorization.

* Use `retain` once per pool on the same certified controller, then `view store k`.
  Cut zero is prescribed genesis; cut `k` includes exactly the first `k` accepted
  positive-height records. Record `j` has height `j+1`. The logical scope fixes
  the deployment, interpretation, pool and exact original bytes, projections,
  heights and installed roots, including quiet blocks. A root, height, TxID,
  imported frontier or supplied map does not authenticate that scope.
* `View.atPosition i` selects by **global position in this pool**; it returns
  the event and path with the selected scope and cached tree. A missing view
  is unavailable, not absence. With `Branch.Certified`, the fixed primitive
  interpretations, checked-transition resource/truth premises and
  `InitialRootAgreement`, `retain_available`, `view_at_cut`, `Accepted.track_iff`
  and `Accepted.inclusion` give completeness for strict positions, original
  attribution and agreement with the installed, registered root. For supplied
  projections use `track` and `recheck` conditionally: validation of the originals,
  canonical commitment decoding and the capacity bound are separate issues.
  `action_path` connects the actual authorized row, append position and anchor.
* Siblings run leaf to root. The position bits choose sides, level 0 combines
  leaves, and the 32 canonical nodes use the existing padding, domain and
  exceptional result. `recheck_iff` compares the original event and independent
  sibling intervals. `Path.recomputeRoot` checks only geometry and an equation.
  Even padding can satisfy that equation. No injectivity, private ownership,
  spendability or circuit-membership extraction follows. The Action circuit's
  noncanonical/exceptional intermediates and zero-old-value waiver are unchanged.
* `Tracked.update` appends the **actual** new source segment; `Tracked.added`
  addresses offsets in it. `update_checked`, `update_split`, `added_eq_track`
  and `update_no_events` distinguish refresh, composition, new positions and
  no-change tree data. An old registered anchor can remain valid
  (`Accepted.historicalAnchor`). It never selects an earlier freshness cut.
* `View.interval a b n` scans original Actions at indices `[a,b)`, including
  disabled spends/outputs and zero balances. Invalid bounds are distinct from
  absence and a `Counterexample` with exact coordinates. `Certificate.join`
  requires the same source, pool, key and meeting endpoint. `recheckJoin`
  revalidates untrusted requests. `candidateFreshFromHistory` needs the complete
  parent prefix plus absence in the actual preceding candidate Actions and
  their ordered insertions. `candidateFresh` keeps supplied-map exactness as
  a premise. No discarded prefix, private note or nullifier derivation is inferred.
* Follow the controller's actual outcome and handle list with `Observer.follow`.
  Only the published suffix is applied, starting at its retained ancestor.
  A failed switch keeps the old snapshots, not the private attempt. Use
  `Observer.liveHandle` and `liveView` for the local owner and current generation;
  even a repeated tip retires old handles. A logical certificate can still describe
  its original branch. `shared_after_switch` justifies `transport` through the
  common prefix. Recheck a changed suffix. No observer result affects admission,
  branch eligibility or selection.

**Retention and work.** A frontier alone cannot recover old siblings. Keep the
original records and persistent sparse nodes, a shared table of 33 empty roots
and one checkpoint per cut per pool. The algorithm builds the table with 32
merges and copies one spine (32 merges plus a leaf) per insertion; unaffected
subtrees are shared. Lookup traverses 32 levels without hashing. These are
algorithm counts, not timings. Single-position refresh also copies the old
source list spine; it does not rehash the old leaves. The observer instead
drops one checkpoint per undo and pushes the published records only. Selecting
a checkpoint walks back from the tip. Constructing the chronological scope
traverses the retained branch; locating the original event materializes that
pool's event list. Interval checks walk at most `b` list cells for bounds,
skip `a` cells and scan the selected transactions/Actions until a hit. Unavailable
data, malformed commitments or overcapacity do not partially commit an update.

**Evidence.** `python3 -B tools/zpoon.py check` runs the bounded driver, checks
every result and the compression trace, and requires the witness, publication
and reference-reader regression cases. Use `--witness-output DIR` to retain
`bounded.jsonl` and `merges.log` in a fresh directory. To run only the driver
and oracle, from `lean/` with `OUT` set to a directory outside the checkout:

```sh
lake build +Zcash.Chain.Historical.Witness.Proofs +Tests.HistoricalGenesisFixtures
lake env lean --run Tests/ShieldedWitness.lean > "$OUT/witness.jsonl" 2> "$OUT/merges.log"
python3 -B ../tools/shielded_witness_controls.py "$OUT/witness.jsonl" "$OUT/merges.log"
```

The last case traces actual test-interpretation calls per level for initial
construction, a three-leaf refresh, retained lookup, interval lookup, a fresh
six-leaf build and a path equation. It is not a native throughput measurement.

The separate `tools/shielded_witness_history.py` stage/run/verify commands use
configured NU6.3 originals, retained receipts and reference snapshots, fresh
selected native checks, mined alternative headers and the locked
`shielded_witness` Cargo example. Both streams use Orchard Merkle CRH, not
a shared leaf index. The read-only branch probe rebuilds the previous store
per comparison batch, follows the actual publication and compares against fresh
reconstruction. It allows up to 1,024 requests and 8,192 table rows. A separate
native session checks reached compression calls; missing or inconsistent data
refuse observation. SDK `IncrementalWitness` comparisons are bounded execution,
not a proof of Sinsemilla, circuit security or collision resistance.

At each observed cut, the history checker derives activation from the frozen
deployment and reconstructs both pools from the selected originals and checked
SDK prefix roots. It checks signed bundle flows, encoded frontiers, counts,
roots and exact maps, including the initial anchor and distinct block-end roots.
A refusal must preserve the preceding verified publication, independently of
generation or progress. Retained reference comparisons require the pinned
actors for the era, matching component declarations, counts, scalar identities
and completion records. `fullRawSnapshots` describes the original run; the
compact delivery does not include the raw reference component files. Comparing
their declared hashes is not recomputation of withheld data.

For a detached review, use an independently trusted reader from the same
source revision. Keep `index.json` and the four `.tar.xz` files together.
Run `python3 -B tools/shielded_witness_review.py verify DIR --index-sha256 DIGEST`
with the index digest supplied separately. The reader needs Python 3.11+
but no Git checkout, compiler, native binaries or network. It extracts fresh
regular files; checks source, contract, dependency and actor identities; and
recomputes bounded cases, genuine transcript comparisons and rebound negative
controls. It does not rerun Lean, the miners or the omitted native executables.
The selected SDK versions are `incrementalmerkletree` 0.9.0 and `orchard` 0.16.0.
The model's fixed hash is deliberately not their production implementation.

### Conditional Orchard and Ironwood spend lifecycle

Import `Zcash.Chain.Historical.Lifecycle`. The [external
client](../examples/public/LifecycleClient.lean) consumes `Lifecycle.checked`
from a successful refining controller call; its executable uses a projection
model to distinguish interval, pool and Action order. Run it in isolation
with `python3 -B tools/public_consumer.py --target lifecycle_client`.

| Pool and selected era | Original bytes and installed state | Private assignment |
|---|---|---|
| Orchard NU5 through NU6.1 | `structural`, insecure pre-NU6.2 | No extraction. Supply a separate ordered creator relation to `Earlier.opening` or stop at the public output. |
| Orchard NU6.2 | `structural`, fixed | Conditional `FiniteExtraction` for this plan; no post-NU6.3 adapter. |
| Orchard NU6.3 and NU7 | `structural`, post-NU6.3 | Conditional extraction; restricted receiver. |
| Ironwood before NU6.3 | No admitted Actions | None |
| Ironwood NU6.3 and NU7 | `structural`, post-NU6.3, independent pool | Conditional extraction; cross-address permission uses the original flags. |

`structural` uses a certified parent, an observed edge, initial-root agreement
and the three indexed projections in `Site`. It gives the parent anchor
alternatives, full-prefix and earlier-candidate freshness, insertion and
**new** output. No secret, extraction or hash binding is needed. A cut counts
positive-height accepted blocks from genesis, not MMR leaves. A root is not
a branch, cut or pool identifier. `Structural.live_anchor` and
`follow_parent_anchors` use exact retained observers. After a switch,
`follow_shared_parent_cut` transports a common original prefix under a fresh
handle; a displaced certificate still describes only its retained source.

`checked` selects the original plan under the selected receipt and adapter
meanings. `Authorized.extract` obtains rows under finite extraction, not
from public bytes. `AcceptedLifecycle` is indexed by edge, pool, transaction,
Action, plan and witness. Its `accounted` result substitutes that returned
list's `totalNet` into the installed ledger, keeping the other transactions.
`zero_or_path` preserves the old-value-zero waiver. Neither a disabled flag
nor zero public balance deletes an Action or its signature.

For nonzero spends `AcceptedLifecycle.origin` derives `Earlier` at the
**old** path position or `OriginFailure`. Use `atCut` for a particular backed
cut. `CompressionAgreement` identifies canonical source calls with the fixed
statement interpretation. Failure includes exceptional old commitment, a
padding opening outside the inserted prefix, or a zero, noncanonical or
conflicting ordered query on a valid derivation of this path against that
prefix. Excluding these finite alternatives is sufficient, not necessary;
`Ordinary` alone does not exclude them. `matchCreator` uses the creator's
own revision and the same assignment. Its remaining alternatives are
exceptional openings, distinct points with the same x, or different openings
of one point. On success old rho decodes the **creator's** public nullifier.

`connected` requires two forward extensions to one accepted tip in one pool.
Identical nullifier preimages imply identical insertion positions. For equal
openings one also needs a defined commitment and equal `nk`; neither follows
from x, receipt success or a recovery key theorem. No link across forks,
knowledge of signing keys, hidden supply before the fix, or game bound follows.

Import `Zcash.Chain.Historical.Lifecycle.Adapters` separately for the installed
local signature path (`localAuthorization`, `redPallas`) and the successful
post-NU6.3 ordered extraction branch (`postNu63`). The former still needs
aggregate meaning; the latter still needs protocol bases, ordered relations
and the binding residual conditions. Neither treats a compatibility or
security failure as an ordinary consensus error.
The separate [formal client](../examples/public/LifecycleFormal.lean) consumes
`FormalUse.alternatives`. It keeps the deployment's classified failure, or
uses its exact extracted list under fixed bases and residual conditions.
Like the Ironwood client it uses a non-`module` file. After building the
dependencies, run `lake env lean ../examples/public/LifecycleFormal.lean`
from `lean/`; `zpoon.py check` also elaborates it.

The configured route is a separate qualification, not a way to ask a
validator for a note. With the retained H0–428 inputs and outputs, run:

```sh
python3 -B tools/lifecycle_history.py verify --inputs "$INPUTS" --output "$OBSERVED"
python3 -B tools/lifecycle_history.py challenge --inputs "$INPUTS" --output "$OBSERVED"
```

`lifecycle_notes` (the locked `offline-native` example) decrypts controlled
fixtures and checks their actual commitments, nullifiers, roots and witness
updates. `tools/lifecycle_notes.py` compares that report to original wire
fields. `lifecycle_history.py` rechecks the supplied original branch, live
witness and native actor observations. The same-transaction candidate prefix
is reconstructed from original order; the live observer answers block
intervals. `tools/lifecycle_review.py verify DIR --index-sha256 DIGEST`
combines both lanes with the H422 ordered amount check, bounded models,
selected contract and installed client. Use an independently trusted reader
and digest. It does not execute programs from the delivery.

The detached reader checks each theorem's recorded dependency graph and
compiler substitutions against the selected metadata. Only a provisioned
Lean export checks private bodies. The reader also binds each recorded
actor to its launch slot, build and checksum, without opening omitted
binaries. `compressionCoverage` counts every tapped result compared with
the source-bound SDK tables, including installation and restoration.
A native null is totalized to zero; an unsupported query is not counted
as a match. These are finite consistency checks, not new verifier runs.

These source-history certificates are not compact exclusion proofs. A future
Tachyon experiment could compare inclusion, interval composition and reorg
semantics against this baseline. It would still need its own evolving-nullifier,
succinct exclusion, privacy and service-availability arguments.

## Source and build identity

The quick command and the isolated clients read Lean module headers from the
installed package. They follow ordinary and meta imports transitively, check
`lean --deps` for each source and record resolved module artifacts. They reject
`Tests`, `Zcash.Runtime` and `Zcash.Meta` dependencies. A phase modifier on a
pure import is allowed. The external command prints a
`public-consumer-observation` JSON line with all edges, including implicit
`Init` phases, hashes of resolved artifacts and the available companion files.
This describes resolution, not which regions the kernel loaded or a private-body
audit. `zpoon.py check` separately checks that audit and ordinary visibility.

Building `examples/public` or `examples/downstream` before or after qualification
is fine. The two example `lake-manifest.json` files are generated, not first-party
source. The local client must still resolve to this checkout's `lean/` package.
An unexpected dependency is an error: inspect the manifest and run `lake update`
in that example directory to regenerate it. The tracked `lean/lake-manifest.json`,
Lake configurations, toolchain and Cargo locks, implementation, tests, readers,
case data and actual Zebra bytes are still bound. The source walk skips build
and replay trees, AppleDouble entries and `.DS_Store`, not arbitrary ignored or
untracked sources. Export includes tracked files beyond this qualification set
and refuses to drop an unregistered qualification input. Provision the pinned
Zebra tree separately for source-bound readback; the pure client needs none.

For `observations.source_closure`, new records use
`zpoon.qualification-source.v2` (canonical hash of `policy` and sorted `files`).
Use `observations.check_source(root, expected, policy=observations.SOURCE_POLICY,
vendor=vendor)` in a separately trusted checkout. Select the expected digest,
policy and vendor independently of the payload. Original sealed records use
`LEGACY_SOURCE_POLICY` (`zpoon.qualification-source.v1`, canonical hash of the
original sorted rows, including any example manifests or sidecars present when
issued). Use the original producer snapshot and independently trusted readers.
For the original five-lane Linux delivery, follow [the retained Linux
workflow](qualification.md#reviewing-the-retained-linux-selection); it checks
v1 throughout, including its pre-discovery Sapling evidence. Standalone Sapling
verification requires v2. Other old records still need their original readers.
Never retry a failed v2 check as v1. A source comparison is not a
fresh execution, contract check or verification of absent binaries.

## Imports and promises

`Zcash` combines `Zcash.Spec`, `Zcash.Exec`, `Zcash.Proofs` and the
primitive and historical Pallas, GroupHash, RedPallas, Sinsemilla, witness and
lifecycle entries described above. Import only
what you need. Use ordinary imports; `meta import` additionally loads code for
interpretation. Do not rely on `import all`, implementation bodies hidden by
the module system, equation lemmas, private constructors or the shape of
compiler-generated names. The supported surface is the named interfaces below
at the pinned revision, not every public helper or a cross-version ABI.

| Task | Import (under `Zcash.`) | Result and boundary |
| --- | --- | --- |
| Decode original transactions | `Transaction.Supported.Proofs`, `Transaction.V1.SourceBytesProofs` | Pass a `Cursor` with backing bytes, position and exclusive limit. `decodePrefix` returns a view and next cursor; `decodeExact` requires exhaustion (`decodeExact_view_iff`, `decodeExact_rejects_trailing`). Retain the backing buffer and extract spans from it. `V1.encode_original_of_decodePrefix` reconstructs the original slice, not trailing bytes. Historical dispatch covers V1, effective V2, V3–V6; wire success is not activation or resource admission. |
| Project blocks and commitments | `Validation.Historical.MixedBlockValidationProofs` | `validateExact` takes a bounded cursor, state, receipt time, interpretations and prepared receipts. `validateExact_success_source` binds ordered original occurrences, selected policy and header; `validateExact_success_admission` retains header time. Separate transaction, authorization and block identities. See [the block client](../examples/downstream/MixedBlockCommitments.lean). |
| Sign reached Script trials | `Validation.Historical.ScriptDigestProofs`, `Chain.Historical.ScriptExecutionProofs` | Supply version, input index, branch context, resolved prior outputs in order and the actual trial. `message_iff`, `check_sound` and `check_complete` relate the plan, consumed signing replies and digest. An original alias version word, redeem program, hash-type suffix and reached site matter. A digest is not a signature verdict. |
| Concrete hash and staged calls | `Primitives.Blake2b256.Exec`, `Primitives.Blake2b256.Batch.Proofs`, `Validation.Historical.HistoryStaged` | `hash` takes a 16-byte personalization. `Batch.check_iff` proves checked association, not `Truthful`. A provider answers each request with the same coordinates and result. `HistoryStaged.run` distinguishes a bad echo from a useful reply; do not retry an old job as the current one. |
| Account and retain history | `Accounting.ArithmeticProofs`, `Chain.Historical.Spec` | `checkedAdd_iff` includes operand and result ranges and the sum. A rejected `checkedSub` cannot supply a balance. Use `SourceRawBlockTransition` for a single transition and `SourceAcceptedHistory` for history; a supplied parent is not a derivation from genesis. See [the historical client](../examples/downstream/HistoricalSpec.lean). |

The executable client checks exact V1 readback and a trailing byte, a fixed
personalized BLAKE2b-256 vector, checked addition and underflow, and a real
staged continuation with correct and misassociated replies. The synthetic
history message tests the provider boundary, not validity of a history node.
Rust packages, private JSON protocols and corpus runners are verification or
integration tools, not a supported Rust validation API. A missing provider,
malformed reply or transport error is not evidence that a transaction is invalid.
Lean 4.37.1 rejects repeated JSON object keys, including escaped duplicates,
before dispatch, also in nested profiles and probes. A rejected frame installs
no state. This stricter transport rule does not change consensus byte decoding.

## Experimental imports

Import `Zcash.Experimental.NU8.Acceptance.Pallas` separately. Apply
`resolvedBindingFold_at` at the original job and reply index, and
`validateConcrete_sound` to `withConcrete native`. Parent fidelity,
per-site messages, native verdicts, provider evidence, trees and the
publication barrier remain required. This is not a mainline deployment.
The opt-in transition target is `pallas_nu8_transition`; `pallas_nu8_qualify`
is a case runner. Launch these from the repository root so they can find
`tools/nu8_transport_exchange.py`. From `lean/`, run the audit again
with `--nu8` and a different output directory.

`nu8_acceptance` and `nu8_selection` use the shared SHA-256 adapter for
modern block preparation. `Acceptance.validateM_concreteSha_sound` fixes
the send function for this channel and derives the source result for
`Meaning.concreteSha`. It still requires parent fidelity, header, collected
authorization and recovery evidence, and tree assumptions. It does not
replace the historical prefix provider or SHA inside modern Script or PQ
providers. The [historical SHA mode](concrete-sha.md#opt-in-backend) is a
separate opt-in, not a change to the default worker.

The configured acceptance and retained selection workers accept a leading
`--local-bonsai` before their normal arguments. This runs the Lean verifier at
each reached PQ site before continuing the VM. The native SHA provider is
still needed. The local session identifies both executables and cannot reuse
native verifier replies. Without the flag the verifier is native.
`Acceptance.validateM_local_sound` derives verifier refinement, not receipt
authenticity, SHA correctness, signature security or public ancestry.

Use the separate [NU8 consumer target](nu8-consumers.md), not the stable
umbrella. `Acceptance.Deployment.Admissible p a` requires the ZIP 219
deployment, representable parameters, scheduled NU7 after height 1 with
parameters and strictly before NU8, `a < 500000000`, enough averaging and
median-time history, and Equihash (48,5) or (200,9). An optional representable
successor must be later than `a`; selection stops before that successor or the
height ceiling. `Deployment.select` distinguishes historical, modern and
unsupported. This is not arbitrary-network support or an H600–639 rule.

`Admitted.successor` composes prior fidelity, initial root agreements and
eligible header time with a realizing backend and the source child.
`scoped_complete` is scoped to the prescribed construction and its provider
laws. Issuing a validation ticket is not publication. `Selection.source_greatest`
compares known eligible checked histories only, under its explicit authority,
refinement and residual assumptions. Time deferral permits recheck; refusal,
rejection, stale ownership and a blocked provider are not interchangeable.
Neither the configured checkpoint cut (H0–105) nor finite production state
queries from H106 onward authenticate a public chain or prove all possible reads.
