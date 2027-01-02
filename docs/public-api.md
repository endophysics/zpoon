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
same host. Only this linked entry point imports the private offline job
and reporting helpers. It must pass an FFI discriminator before reporting
its mode. The report identifies those native inputs separately. The
accelerated result depends on the native pairing calculation agreeing with
the Lean pairing equation; the linked positive and negative controls are not
a proof of that agreement.

## Typed historical validator

For the supported historical route, import `Zcash.Validator.Historical`.
[HistoricalValidator](../examples/downstream/HistoricalValidator.lean) adds
`.Outcomes` for the execution theorems. Neither import is required by `import Zcash`.
The executable opts into the original formal verifier. No native validator or
parameter setup executable is needed to elaborate the example.

1. Select the historical profile and `.local .legacy` or `.local .modern`
   once. `Config.ofProfile` takes the original historical v2 document and hashes its
   exact bytes. Do not send an `initialize` command or a supplied fingerprint.
   `openGenesis` checks
   raw genesis, the deployment and the selected parameter artifacts. Set
   `limits` explicitly: a missing anchor is not an unanchored research run.
2. `receive h parent ⟨raw, receivedAt⟩` associates one original submission with
   the retained parent. `validate` checks it with no external receipts. Only
   the explicit hybrid route uses `residual` and `validateHybrid` for PHGR.
   A checked side tip is not an installed tip.
3. `nominate` chooses among eligible retained tips by work and stable rank.
   `install` checks the live ticket and replays the suffix from the common
   ancestor. Inspect `committed`, `installed`, refusal and delivery independently.
   Re-nominate after an attempt. A failed private suffix may consume generation
   and diagnostics; it cannot publish its partial state. A broken output sink
   after installation does not undo the decision. Sinks run under the handle
   lock and must not re-enter it.
4. Continue with `current`, `retained`, `rewind` or `observe`. `checkpoint`
   moves this process's session to a single-use `openCut` capability, not a
   deserializable state. Reacquire handles after the move. Close the live
   handle or an unused cut. There is no crash-recovery or network-wide choice
   guarantee.

Use `Error.category` and `Error.code` for stable classification. Match the
payload for the exact rule and original occurrence, not diagnostic text.

| Observation | What it establishes |
|---|---|
| `malformed` | Inspect representation provenance: wire decoding, transport and a bad caller argument have different boundaries. |
| `rejected` | Inspect the historical branch failure and `branchSite`. The tag alone is not a proof of source invalidity. |
| `deferred`, `unsupported`, `context` | Distinguish a later clock observation, a different supported deployment and an unavailable or mismatched parent. |
| `quota`, `operational` | Resource and available counts where known, versus a failed service, association or mandatory spool. Neither is a negative proof verdict. |
| `ownership` | Stale or closed; a stale plan is not a retry capability. |
| Checked, not installed | Retain the checked contender. Only a selected publication can replace the incumbent. |
| `committed` and delivery | `notRequested`, `complete` and `incomplete` describe output separately. Observe the installed result before taking further action. |

For local operation, `Proofs.openGenesis_complete` accepts an explicit key
source. Import `Zcash.Validator.Historical.Canonical` to use
`openGenesis_canonical` or `Session.Supply.openGenesis_canonical` instead.
The embedded Spend, Output and Sprout Groth16 encodings, point checks and
role arities, plus Sprout PHGR coordinates and SHA-256, are proved once.
`Zcash.Runtime.Historical.CanonicalKeys` also exports `RawLocalOpening.startLocal_canonical`
and `LocalHistory.from_genesis_canonical` under `BranchProbe`. These are
representation results, not security assumptions about a setup ceremony.
`retained_complete` and `receive_complete` derive the checked parent and
submission facts. `validate_complete` gives the actual public `validate`
return and the still-installed incumbent. `validate_phgr` covers an original
nonempty JoinSplit. `nominate_complete` and `install_complete` give the
winner and fresh publication at the continuing handle. The checked cut can
be transferred with `checkpoint_complete` and `openCut_complete`.
Freshness of the replacement key is required only at the allocation reached
under that cut’s lock, relative to still-held capabilities. `reopenTwice_refuses`
uses this law to refuse an old submission and observe the second new owner.

For the actual returned value, import `Zcash.Validator.Historical.Correspondence`.
`validate_success_sound` binds the returned rank, retained parent, bytes,
receipt time and state to an allowed successor at the actual attempt budget.
`validate_correspondence` relates a particular observed result to that
successor at every positive budget under the reached measured capacity,
service and source-read assumptions. Keep the `Founded` certificate from
the original genesis. `LiveAt.registryRead` and `CutAt.registryRead` derive
the frontier and history interpretations for the incumbent and all retained
tips from checked ancestry. The returned checks establish
JoinSplit, Sapling and Action authorization at their original sites, including
the Action reader’s representation conditions. This does not derive witness
knowledge or arbitrary external proof truth.

Import `Zcash.Validator.Historical.OriginalOutcomes` for the whole
original-input decision and finite command session.
`validate_reachable_decision` keeps operational failure and withheld storage
separate. `validate_original_observed_rejection` reads the exact cause at
the issued attempt. `validate_original_rejected_iff_no_allowed` derives
the component alternatives on the supported field, tree and resource
domain, without asking for Script success or for a signature verdict.
`Session.Program.fromGenesis` follows each actual public return under
the [sequential host model](historical-validation.md#typed-local-command-effects).
The model requires storage to give the same write or denial disposition
before and after a successful owner-key comparison when both admit startup.
[HistoricalOutcomes](../examples/downstream/HistoricalOutcomes.lean)
reuses one current parent across two receives and proves that each returned
submission still belongs to the resulting session. An earlier submission
can be stale; custody does not promise a successful validation.

`Zcash.Validator.Historical.DecisionDomain` gives a different equivalence:
`validate_rejected_iff_no_allowed` covers supported preparation failures
and the final sigops gate, with an independent continuation satisfying the
other rules. The clock, deployment, preparation frame, checker and storage
services matter. This is not a classification of every later invalid proof.
See [HistoricalCorrespondence](../examples/downstream/HistoricalCorrespondence.lean)
and [HistoricalRejection](../examples/downstream/HistoricalRejection.lean).

Import `Zcash.Validator.Historical.Outcomes` for the broader case-based contract.
For the wider original decision frame, `DecisionDomainReadback` gives
`validate_decision_partition` and `validate_error_iff_no_allowed_dispatch`.
The successful partition retains `BudgetValidatedAt`, including the active
rank and limits. [HistoricalValidator](../examples/downstream/HistoricalValidator.lean)
uses these coordinates for `current` and distinguishes `.research` nomination
from `.missing` refusal using the limits installed by `openGenesis`.
Under parent readback and reached execution and capacity conditions, no
allowed successor forces an actual error, including for a prepared block
within the sigops limit. `validate_prepared_rejected_iff_no_allowed`
requires the prepared component domain (including Script success on woven
rows, admitted pure diagnostics and completion support), the reached issue,
capture, storage and cleanup services, and the independent positive supply.
It yields a rejection on that domain, not a converse from every public error.
For V4 Sapling proofs there is a separate source-based alternative:
`validate_prepared_v4_sapling_rejected_iff_no_allowed`. It requires the
non-proof conditions and signature equations but leaves the V4 proofs
open. Valid modern Sapling authorizations remain a premise in mixed
blocks. `validate_prepared_sapling_proofs_rejected_iff_no_allowed`
leaves both the V4 and V5/V6 proof equations open. The failed check
identifies the first failing original occurrence, circuit and proof ordinal
in mixed order, which can precede a particular known bad site. Neither
result eliminates the non-proof source and reached-service obligations.

`validate_rejection_original_source_at` keeps the actual retained-parent
controller and reached attempt with the rejected original. Only the gates
with source inverses establish a more specific cause than the failed phase.
`validate_prepared_no_allowed_dispatch` recovers the reached
checker gate or caught IO exception. With the earlier source and authorization
prefix, ordinary sigops, old-header finalization supply and reached services,
`validate_prepared_ordinary_no_allowed` instead derives a commitment, funding
or amount rejection. `validate_ordinary_finalization_rejection_source` reads
back the cause and excludes an allowed successor under additional positive
service. [HistoricalRejection](../examples/downstream/HistoricalRejection.lean)
checks the old-history commitment failure followed by a healthy check
at the same retained parent.

`Proofs.validate_iff_source` relates each returned child or `rejected` cause
to the same original submission on `SourceJudgment`: either a valid source
or an independently reached negative site after its successful prefix.
It requires the selected keys and deployment, live retained parent, receipt
and clock facts, reached services for each case and command finalization.
`validate_public_outcomes` additionally treats reached PHGR or Groth16
JoinSplit proof failures, retaining the applicable occurrence without
promising a unique defect. `validate_refused_source` includes the ordered
Action, Script, recovery, commitment, JoinSplit signature, Sapling and final
sigops cases. The negative proofs require the corresponding successful
prefix, not a fully valid block. `validate_checked_original` reads back
worker evidence independently of that case split. This does not classify
every invalid input. `validate_zero_budget` and `validate_stale_generation`
do not establish invalidity.

`validate_empty_admission` distinguishes an exactly framed zero count
(`empty-block`) from a missing count (`wire`); the former is a semantic
refusal with no allowed successor on the selected deployment.
`validate_reached_header` separates version rejection from deferral and
wrong context. `headerDenied_observe_retry` covers a denied mandatory
attempt or decision row at any of these header stops. The retry reacquires
the actual parent and reuses the notice rank, not the spent submission.
The late cases include computed commitment roots, the
Heartwood sentinel, funding, ZIP 209 and reached amount bounds. Inspect
`actionIdentity_public` and `saplingPoint_public` for the typed field
payload. `validate_zero_budget` returns attempt quota, not checker quota.

`install_interrupted` covers an attempted suffix stopped by a private
budget or a mandatory spool operation. `install_interrupted_stale` retires
the old ticket; `retryAfterInterruption_complete` nominates the same winner
on the returned actor under the stated healthy retry conditions. For an
explicit allowance of one and a two-block winner, `denyFirstAndObserve_stale`
consumes the denied row, checks the spent ticket and re-elects the same
winner on the returned owner before a healthy install. Finalization
uses the sink configured on the handle, including after a cut transfer.
`InstalledAt.opened` applies the actual replay to the stated monetary and
Sprout opening assumptions, independently of output delivery.

`install_spool_denied` covers withheld publication. For a selected install,
`observe_installed` reads back the installed state even if the requested
output failed. This requires the stated returned sink and storage behavior,
not reentrant callbacks or crash recovery. Do not retry validation to repair
an incomplete delivery.

These results require sufficient work capacity, storage and reached memory,
lock and spool operations. Output delivery is separate. See
[covered historical validation](historical-validation.md#covered-historical-validation).

`Proofs.openGenesis_returns` in `Zcash.Validator.Historical.Canonical`
proves a successful public IO return from the configured genesis source
alone, in every entry world. It uses no storage laws. The stronger
`openGenesis_canonical` additionally supplies a usable live owner, conditional
on the stated reference freshness, initialization and lock services.

`Zcash.Validator.Historical.Session` composes finite sequential public IO
programs. Use `Session.Ready.step` with a supplied command case, then use its
returned value, postcondition and `Owns` certificate in the continuation.
`Ready.run` constructs a trace; `Ready.readback` identifies an independently
observed return. [HistoricalValidator](../examples/downstream/HistoricalValidator.lean)
checks a quota retry, a denied write and retry, and stale use after a new
notice. `Session.FramedReady` additionally keeps previously spent handles
and cuts across subsequent commands, subject to primitive frame laws. The
consumer reopens a cut, probes the old handle, then observes the fresh one.
A refused non-ancestor rewind preserves both the saved selection and ticket
counter. `NominatedAt.ofUnchangedSelection` lets the same ticket install a
winner. If saving the quota row fails, `install_quota_row_denied` reports
mandatory storage failure and retires the ticket instead.
`install_quota_decision_denied` separates a later failure to seal the
decision after the quota row was acknowledged. `install_tree_job_interrupted`
distinguishes checker quota during replay from either failed write.
`current_retained_complete` lets the same handle receive against `current`
directly after replay, even when the issuance journals differ. With healthy replay
and storage, `install_torn_complete` derives incomplete delivery from a
returning torn sink and keeps the committed state for `observe` and `current`.
See [command effects](historical-validation.md#typed-local-command-effects).

`Zcash.Validator.Historical.MonetaryPublication` provides
`install_monetary_observe` and `install_spool_denied_monetary_observe`.
The former uses the exact winning replay and the following observation.
Its common ancestor must be at or after the certified cut. A pruning floor
at that cut suffices, but a full unpruned book need not discard older ranks.
`MonetaryInstalledAt.continueLocal_sameAssignments` keeps the openings when
the caller proceeds. `conservation` is relative to the supplied cut;
`absoluteBound` additionally requires nonnegative initial backing. The
[monetary consumer](../examples/downstream/MonetaryPublication.lean) keeps
that premise even when subsequent validation succeeds. It uses
`Proofs.install_certified_monetary_bound` from `CertifiedMonetary` with the selected Sprout circuit, returned Action producer
and concrete tree and nullifier operations. `ReplaySproutReturns` records
the response of a fixed `SproutExtractionExperiment` at each fresh call on
its own path and ordinals. The experiment is a security input, not a result
of accepting a proof. Equal proof bytes on a sibling path do not justify
copying its response. The separate knowledge law binds
that same assignment to the certified R1CS and public ports when the local
equation holds. `ReplaySproutKnowledge` alone establishes existence, not
identity with a designated extractor output. The
[active and streamed client](../examples/downstream/ActiveSproutMonetary.lean)
uses the same `certifiedSproutExtract` adapter. The monetary client checks
that nonempty common-prefix openings survive a divergent winner and that
the replacement uses its own designated returns. Sapling extraction and binding
are required only at indexed sites of the successful local inventory.
Knowledge, producer correspondence, event exclusions and private origin
laws remain hypotheses.

The [represented Action producer](../examples/downstream/ActionProducer.lean)
relates its ordered statement, proof bytes and parsed output to the same
local proof site. The accepted bytes establish the writer’s encoding
conditions. They do not prove that the private producer ran.
At a returned active job, `producerAlternativesAt` keeps
the classified failure branch. `producerExtractAt` requires all five
pointwise exclusions. This is neither verification of an external prover
nor a probability bound. [ActiveSproutMonetary](../examples/downstream/ActiveSproutMonetary.lean)
uses the designated replay assignments for circuit and ledger reasoning.
The four Pasta generator witnesses and `Zcash.Snark.Keygen.certificate`
are kernel-checked. The [Action certificate](ironwood.md) covers the
structural fields, the full captured Lagrange prefix, and all 29 fixed
and 15 permutation commitments. It does not certify external setup,
deployment or proof knowledge.

## Route assurance

Read each row as a conditional claim about the named route, not a claim
about every consumer of a primitive. This checkout targets historical
V1–V6 through NU7. The related NU8 track is an opt-in deployment experiment.
Exact proof declarations and requirement IDs are in the
[coverage catalog](consensus-coverage.md); execution and its applicability
are tracked separately in [qualification](qualification.md).

Here **S-main** means the bounded synchronization observations produced at
`86589103c33b`: original inputs H0–H109, three historical worker modes, and
a read-only Orchard inclusion check. The detached S index identifies its
inputs, workers and companion groups. The separate qualification index
identifies the integrated main execution at `0d12f77343e2`, including the
combined H424 mixed-pool route. These results belong to the named revisions.

| Route and entrypoint | Domain and local work | Checked conclusion and what remains | Consumer and evidence scope |
| --- | --- | --- | --- |
| `mixed_block_commitments_probe --checked-history`; `MixedBlockValidation.validateExact` | Historical V1–V6. Exact original spans, resolved context, header policy, state effects and checked append; native primitive exchanges. | `validateExact_success_source` and `validateExact_success_admission` attach source and time eligibility. Need truthful primitive/authorization exchanges, parent fidelity and admitted deployment. A supplied prefix is not authenticated ancestry. | `PublicClient.lean` / `public_client` is a pure boundary smoke. Through H109, S-main compared the worker’s emitted `installed` summary and `modern` pool snapshot with both RedPallas modes. Full pure/staged state equality was checked within each RedPallas mode, not across modes. |
| `mixed_block_commitments_probe --concrete-blake-history` or `--concrete-sha-history` | Historical opt-ins: local BLAKE2b-256 batch and MMR, plus selected Sapling and Ironwood recovery hashes. SHA mode adds block SHA-256/SHA256d, Script SHA256, HASH256, the SHA leg of HASH160 and legacy signing hashes. | `ConcreteBlake.staged_success_pure`, `ConcreteSha.validateExactM_installed`, `finishMConcreteRecovery_success_truthful`. RIPEMD160, SHA-1, signatures, proofs, provider-internal hashing, recovery AEAD/group/commitment operations, header, tree and parent conditions remain. See [SHA dispatch](concrete-sha.md). | `Blake2bClient.lean` / `blake2b_client`, `Sha256Client.lean` / `sha256_client` ran in S-main. S-main did not execute either worker option. |
| `mixed_block_commitments_probe --sapling-recovery-history` | Ordinary `finishM` with recovery diagnostics and optional pure replay, not the concrete recovery-hash preflight. | Ordinary finisher premises remain. Diagnostic output does not establish recovery or provider truth. | The diagnostics mode was not executed in S-main. |
| `redpallas_history --redpallas-history`; `--sinsemilla-history` | Historical V5/V6 Action sites; local deterministic signatures with original common message per bundle. Sinsemilla option computes separately owned Orchard and Ironwood trees. | `Installed.protocolSignatures` derives role bases through GroupHash; `finishMConcreteSinsemilla_success` and `History.protocolCut` connect the actual request and installed history to the protocol tree and empty root. Native proof/receipt meaning, redundant root checks, Sapling and other provider truth, bounds and predecessor fidelity remain. | `RedPallasClient.lean`, `GroupHashClient.lean`, `SinsemillaClient.lean` and matching executables. S-main ran both modes through H109, including 64 H108 Action comparisons in the local mode and a healthy retry after receipt/provider controls. The slice reached Orchard, not funded Ironwood. |
| `Zcash.Chain.Historical.Ironwood.contribution` | Additional single-bundle formal check, supported post-NU6.3 inputs only. | `Input.check_iff` relates the typed decision to the formal verifier. The contribution needs exact accepted source rows, selected deployment and proof/transcript, represented primitive compatibility, fixed bases, extraction and residual binding/opening conditions. | Legacy-format `IronwoodClient.lean` and `ironwood_compare`; S-main recorded Verifier, Installed and Comparator closure audits, not the H424 Recorded audit. See [the distinct H424 fixture and lock](ironwood.md). No formal result replaces the native verdict. |
| [`--local-ironwood`](ironwood.md) | Historical V5/V6, supported NU6.3 and later eras; same concrete verifier for the distinct Orchard and Ironwood occurrences. Keeps only native SpendAuth and Binding receipts for those bundles. Composes with `--local-sapling`; `--compare-ironwood` instead keeps the aggregate native gate. | `validateWithLocalIronwoodM_source`, `publishLocalIronwood`, `Finished.Source.ledgerDelta`, `LocalInstalled.openFinishedBundle`. Original bytes and rows, actual returned proof evidence, installed accounting and exact retained cut. Signature/provider and conditional opening, extraction and lifecycle premises remain. | `IronwoodLocalAcceptanceClient.lean` imports the opt-in legacy-format entry. Ordinary `import Zcash` does not import the formal verifier. |
| `Witness.retain` / `view`; `Lifecycle.checked` / `AcceptedLifecycle.consume` | Historical original Orchard/Ironwood occurrences and retained cuts; indexed inclusion, interval answers, updates and conditional spend/accounting composition. | `view_at_cut`, `update_checked`, `consume`. Certified history and initial-root premises; private extraction for supported circuits, positive old value, canonical compression compatibility, exclusion of exceptional paths and padded leaves, note/key consistency and commitment/opening conditions for stronger conclusions. | `WitnessClient.lean` / `witness_client`, `LifecycleClient.lean` / `lifecycle_client`. S-main had two Orchard events. Of four SDK queries, only Orchard position 0 at size 2 returned a path. Three returned absence; stale/unavailable refusals and continued readback were also checked. No funded Ironwood witness or lifecycle spend in that slice. |
| `nu8_acceptance` / `nu8_selection` with `--local-redpallas` or `--local-bonsai` | Experimental branch only. Indexed V7 messages; local individual checks and reached Bonsai sites. | Installed/source and greatest-work results are conditional on deployment, provider, admitted history and publication premises. No V7 claim for this checkout. | Experimental `NU8Consumer` and its own evidence must be selected on that branch. |
| `Zcash.Primitives.Poseidon.hashBytes`; `Zcash.Pools.Orchard.Nullifier.deriveBytes`; `Zcash.Chain.Historical.Ironwood.Poseidon` | Main, ordered canonical two-field hash and represented nullifier derivation. The conditional accepted-use bridge selects the post-NU6.3 Action circuit; no new runtime validation call. | `poseidonCompatible` and `concreteNullifier` close primitive compatibility for the selected profile. `FormalUse.poseidonAlternatives` preserves the classified failure or same indexed witness; `Lifecycle.composePoseidon` still needs the certified observed edge, original authorized row, initial root, matching producer and deployment, event exclusions, ordered assignment and transcript-specific binding residuals. Origin, path and commitment conditions remain. | `PoseidonClient.lean` / `poseidon_client` and the separate formal bridge client. Feature evidence at `67fe160f5cae` records 28 arithmetic vectors, seven schedule states, four original V5/V6 bundle observations spanning both pools, and two controlled openings. It does not extract witnesses from proof bytes or add a runtime validation call. |
| [`--local-action-authorization`](historical-validation.md#local-action-authorization-on-historical-and-retained-paths) | Historical and retained workers; all deployed V5/V6 Orchard revisions and Ironwood, with optional local Sapling. | Original proof, ordered SpendAuth and Binding equations on the installed edge. Residual exchanges, ledger-cut and conditional opening premises stay explicit. | `IronwoodLocalAcceptanceClient` and `IronwoodLocalPublication` are opt-in legacy-format proof consumers. |
| [Historical execution](historical-validation.md#covered-historical-validation) | `ExecutionConfig.local` on `redjubjub_history` or staged `historical_branch_probe`: original genesis and V1–V6 through NU7. The selected SHA, BLAKE, signatures and proofs are local. | No external verdicts. `.hybrid` retains precisely PHGR kind 3. Publication and monetary openings retain the stated history, parameters, extraction and trust boundaries. | `LocalExecution`, `HistoricalPhgr`, `Branch`, `LocalStatePublication`, `ActiveSproutMonetary` |
| `Zcash.Runtime.Historical.StatePublication` | `--local-state-trees` and `--local-coinbase-recovery` on historical and retained workers. | Source-bound local append, anchor and Sapling and Ironwood recovery results; external meanings only for residual jobs. | `LocalStatePublication` |
| `Zcash.Primitives.Ironwood.Selected` | Original, fixed and post-NU6.3 Orchard proofs at the selected occurrence. | The original insecure circuit provides no knowledge result. Proof-only and comparison modes remain post-NU6.3. | `OrchardHistoricalAuthorization` |
| `Zcash.Chain.Historical.Monetary` and `Zcash.Runtime.Historical.MonetaryPublication` | NU6.3 active Sprout and NU7 freeze, actual coins, opened notes, deferred funds and reserve. | `publishNativeOpened` and `publishFullLocalGroth16Opened` keep selected assignments and signed cut discrepancies. Requires extraction, binding, creator consistency and deployment assumptions. Seed credit is external. | `CrossPoolComposition` and `MonetaryPublication`; only the latter needs a legacy header. |
| Post-activation local Action compression | Experimental track only. | Not a mainline runtime route. | Select the experimental branch and its own acceptance and evidence. |
| `Jubjub.decode`; `Zcash.Primitives.RedJubjub.verify` | Canonical encodings, full-group signed scaling, role-specific BLAKE2b-512 challenge, cofactored equation with literal bases. | `Jubjub.laws`, `verify_iff`, `challenge_eq`. Raw decoding is not Sapling input admission. No signing or unforgeability claim. | `redjubjub_client` checks the H429 V6 SpendAuth and Binding inputs and rejects a different message or role. This is not a block transition. |
| `Zcash.Primitives.Jubjub.GroupHash`; `Zcash.Primitives.RedJubjub.Protocol` | Exact personalization, 64 ASCII beacon bytes, cofactor clearing, bounded counter search, named generators and six segment bases. | `Generator.derived`, `Role.base_derived`, `verifyPoint_protocol_iff`, `Use.protocolDerived`. The fixed identities require no external base agreement. No independence, random-oracle or universal success claim. | `sapling_grouphash_client` and the comparisons at `4ea2c8109bd2` cover the protocol specializations. |
| `redjubjub_history --local-redjubjub` | Historical V5/V6, exact prepared inputs, original shared signing message, SpendAuth and derived Binding. V4 stays on its previous route. | `finishM_sound`, `Use.statements`, `Scope.installed`. Proof-batch soundness, circuit meanings, extraction, commitment assumptions and other gates remain. | H428/H429 Spend observations at `419242bf5b38` apply to the unchanged signature logic, not the new dispatcher. H108 at `6b2e08f9b730` reached V5 Binding and Action checks. |
| [`--local-sapling`](#individual-sapling-proofs) | Historical V4–V6 `redjubjub_history` and `pedersen_branch`; no native Sapling authorization job. | `validateExactLocal_sound`, `stagedLocal_success_source`, `LocalCompletion.noSaplingReceipt`. Prepared originals and residual provider meanings remain required. | `SaplingLocalPublic` consumes original-site and conditional lifecycle results. `delivery_combined.py` and `sapling_local_controls.py` check mixed execution and retained replacement. |
| [`--local-groth16`](#individual-sapling-proofs) | Original V4–V6 Spend and Output proofs, RedJubjub signatures and matched native combined receipt. | `Retained.saplingUse` and the indexed `Use` theorems recover local individual equations, not knowledge or a native per-proof verdict. | Mixed actor `1f04c1e886a7`: retained source cases and H107→H108 continuation. The SDK individual lane is separate. |
| [`SaplingCircuit.checkSystems`](#sapling-circuit-statements) | Public matrices and arbitrary satisfying assignments. This is not a runtime witness check. | `selectedCircuitOrdered` uses the concrete statement projection. Setup association, Rust capture fidelity and extraction remain separate. | `SaplingEquationCircuitClient` applies the V4 and V5/V6 consumers. `SaplingSelectedMatrices` uses SDK test assignments, not historical witnesses. |
| `redjubjub_history … --local-pedersen`; `pedersen_branch` | Historical depth-32 tree, covered V5/V6 coinbase recovery `Gd` and note commitment. Original native receipt must still agree. | `Protocol.combine_eq`, `noteCommit_refines`, `ConcretePedersen.truthful`. Supplied parent validity, remaining recovery calls, decryption, Groth16 and authorization are separate. | `6b2e08f9b730`: H0–H425 combined and retained histories, altered `Gd`, commitment and append-root refusals, restoration and healthy reapplication. Branch replay does not enable every joint signature gate. |
| [`SaplingAuthorityProofs`](#concrete-sapling-prfs-and-spend-authority) | Historical V5/V6 original indexed Spend; concrete `PRF^nf`, `CRH^ivk`, position mixing and authority equations. | `FixedSaplingStep.concreteSpend` indexes the same accepted row, accounting, freshness and insertion. `ConcreteSpendAt.witness` derives the nullifier and key equations under adapter, batch and verifier meanings. Retained anchor eligibility is not note creation or unique private position. No runtime private preimages. | `sapling_prf_client` and the conditional `sapling_authority_client`; fixture witness comparison is distinct from extracting a witness from a network block. |
| [`--local-recovery-keys`](historical-validation.md#local-recovery-keys) | Historical reached V5/V6 Sapling and V6 post-NU6.3 Ironwood coinbase recovery. Locally check recipient admission and the reached shared-secret/ephemeral-key multiplications. | `RecoveryKeys.saplingInstalled` and `ironwoodInstalled` bind completion to the same recovered note; the Sapling bundle can be used with `fundingAt` for a matched obligation. The Sapling plan still needs AEAD. Ironwood also needs `DiversifyHash` and commitment meanings. Other authorization, state and parent assumptions are separate. | `recovery_keys_client`, `recovery_keys_installed`; combined checked-history and retained-branch observations are distinct from earlier Pedersen-only observations. |
| [`--local-recovery`](historical-validation.md) | Historical checked-history and retained workers only: reached Sapling V2 in V5/V6 coinbase and Ironwood V3 in post-NU6.3 V6 coinbase. Adds local authenticated decryption for both pools and local DiversifyHash and NoteCommit for Ironwood to the existing keys, hashes and Sapling commitments. | `Zcash.Chain.Historical.RecoveryLocal` binds local recovery to original installed sites and matched funding obligations. No external deterministic recovery-operation meaning in this mode. Receipt association, authorization/proof meaning, tree and header checks, original state and predecessor fidelity still apply. | `recovery_local_installed` is a pure installed-use client. Worker execution and retained-history readback are separately identified in qualification; the older keys-only observations do not cover the new operations. |
| `mixed_block_commitments_probe` / `historical_branch_probe` with `--local-equihash GENESIS_RAW` | Original historical genesis and candidate headers, `(200,9)` or `(48,5)`, counted verification. | `checkCandidate_source`, `localEquihashInstalled`, `localEquihashGreatest`. Header receipts, target, time, difficulty, sigops, ancestor fidelity and other checks remain. | `equihash_client` consumes both profiles. Joint historical execution at `6b2e08f9b730` includes this gate. No post-activation solution claim. |
| `redjubjub_history`, `redpallas_history`, `pedersen_branch` with `--local-script-hashes` | V1, effective V2 (including raw aliases), V3–V6: local RIPEMD160, SHA1, SHA256, HASH160, HASH256 and legacy signing SHA256d. | `ScriptCertified.hashes_input` retains only reached verification answers as Script primitive premises. `AcceptedInput.hash_operand_domain` derives the 520-byte limit and standard SHA-1 length from the indexed VM event, not for signing preimages. | `script_hashes_client` and original-transaction probe. No V7 adoption. |
| Same workers with `--local-ecdsa` | Verify each reached key/DER/raw digest locally, including negative trials. Local SHA256, HASH256 and SHA leg of HASH160. | `ScriptCertified.ecdsa_input` retains only RIPEMD160 and SHA1 calls, including the transformed RIPEMD160 request. | Original transactions with supplied or resolved coins; not a new block format or signature policy. |
| Same workers with `--local-script` (or both flags) | Both operations before continuation. No external Script primitive answers; transaction BLAKE, block SHA, trees, shielded authorization, recovery and headers retain their own selection. | `drive_replay`, `ScriptLocal.concrete_history`, `published_input`, `script_veto_retry`. Requires real prepared source, parent history and unrelated transport/validation conditions. | `script_local_installed`; configured-regtest history through H108 (funded V4 H101), retained replacement through H102. V1 supplied coins only. Not a claim of public ancestry, SHA-1 security or unforgeability. |
| [Sapling lifecycle](#conditional-sapling-lifecycle) | Historical V4–V6 Spends and verified creators. Original ZIP 243 or modern common message, selected anchor occurrence. | Both mixed finishers check the inputs. Publication, extraction, opening alternatives and accounting use one retained occurrence under the stated laws. | `V4SaplingInputs`, `V4SaplingLifecycle`, `SaplingLifecycle`; configured H431 distinct anchors. In the same H432 block, V5 transaction 1 and V6 transaction 2 spend distinct H429 outputs at positions 124 and 122 respectively. The H433 activation case uses a separate deployment. |
| [Historical JoinSplits](#historical-joinsplit-signatures) | Admitted V2–V4. Native by default; opt-in local sodium or ZIP 215. | `finishLocalSignatures_at`, `SproutAssignment.consume`; conditional [creator and insertion proofs](#conditional-sprout-lifecycle). PHGR is unsound. | `SproutJoinSplit`, `SproutLifecycle`, `SproutInterstitial`; scoped PHGR and V4 comparisons. |
| V7 per-site Sapling signatures | Experimental branch only. | Neither V7 envelopes nor post-activation header checks are mainline APIs. | Use the experimental branch's `nu8_redjubjub_client` and selection evidence. |

Deterministic signature correctness is not unforgeability, and derived bases
do not establish generator independence. A successful formal check does not
manufacture an extracted witness; named upstream native-evaluation roots are
recorded separately from ordinary logical axioms. Exact historical inventories
do not authenticate the live public chain. The old `maintenance/index.json`
capsules retain their original identities (including `no_mathlib` where
recorded) and are not current qualification.

## Historical worker delivery

The [historical branch controller](historical-validation.md#historical-branch-controller)
stages ordered switches and returns `historical-report-v1` frames. The shared
`Zcash.Runtime.Report` and `ReportRefinementMeasured` interfaces price one
fixed document, including the terminal frame. Host services must provide
reached I/O, storage and truthful primitives. Publication and report delivery
are different events. An interrupted read is not permission to republish.

Use `python3 -B tools/public_consumer.py --target Branch` for the public
served book and staged decision entries. `WorkerServed.serve_local_original`
uses the supplied line, the finite remaining suffix and job cursor, the
charged spool prefix through the final row, and the selected fields read
from that frozen prefix. Its result binds both actor writes, the ticket
retirement and the measured report to the same controller. Host contracts
still cover finite ABI room, reached file, reference and output operations,
truthful primitive replies and the serializer leaves. The opt-in
`ActiveSproutMonetary.conservation_on_streamed_replay` client starts with the
nominated original suffix, indexed feasibility and local services. It returns
the published book and its actual delivery. Its conditional opening result uses exactly that
winner, its paid claims, skips, seed credit and fixed prior inventory. It
requires extraction and collision premises at the reached fresh sites; no
assumption says that the worker already published. This is a local-mode
application, not a proof of provider liveness for every deployment.

## Historical Equihash

Import `Zcash.Header.Equihash` to verify the original fixed header and
solution from a bounded source cursor, with explicit `(200,9)` or `(48,5)`
parameters and a leaf budget. A supported false verdict concerns the solution
only, not target difficulty or other block checks. Try the
[fixture-driven client](../examples/public/EquihashClient.lean) separately from
the argument-free consumer inventory:

```sh
python3 -B tools/public_consumer.py --target equihash_client --equihash-headers \
  fixtures/historical/short-canopy/blocks/0000000000.raw \
  fixtures/historical/sprout/blocks/0000000000.raw
```

For the historical mixed actor, add `--local-equihash GENESIS_RAW` after
`--note-tree NATIVE` and before any audit flags. Its input still includes
the ordinary initialization and receipt frames. The original genesis and
each prepared candidate must pass the local check before publication. A valid
local solution paired with a native Equihash rejection is a provider
disagreement, including at genesis. A foreign genesis job is an association
failure and unsupported parameters are a capability failure. Recovery replay
reports `staged-refused` for a preflight refusal; no finisher ran to replay.
`localEquihashInstalled` and `localEquihashGreatest` retain
unrelated target, Merkle, sigop, transaction and state obligations. The opt-in
does not alter default validation or the experimental NU8 route.

## Jubjub and local Sapling signatures

Import `Zcash.Pools.Sapling.Statement.JubjubOrder` for `Jubjub.laws`,
`Jubjub.card_affine` and the canonical `Jubjub.decode` / `encode` pair.
The 32-byte little-endian decoder returns a validated **full-group** point:
the high bit selects the parity of `u`, the other bits encode `v`. It rejects
out-of-field values, missing roots and both sign-one encodings of `u = 0`.
Signed scaling preserves torsion. Only `Jubjub.SubgroupPoint` licenses
reduction modulo the prime order; `Jubjub.clear` explicitly multiplies by eight.

For public messages import `Zcash.Primitives.RedJubjub`. `verify` takes the
role (`.spendAuth` or `.binding`), encoded key, message and 64-byte signature.
`verify_iff` and `tx_iff` cover the raw and transaction APIs. They require a
canonical R and `s < r`, hash the original R, canonical key and message with
BLAKE2b-512 personalization `Zcash_RedJubjubH`, and check the cofactored
equation. Neither R nor a raw key must pass Sapling's separate non-small-order
test for `rk`, `cv` and applicable ephemeral keys. A binding key may be the
identity. SpendAuth uses the spending base; Binding uses the randomness base.
The literal bases are checked nonzero subgroup points. `Use.protocol` accepts
an interpretation via `ProtocolBases`. Import
`Zcash.Validation.Historical.RedJubjub.Protocol` for `Use.protocolDerived`,
which instantiates the required base identities from the actual searches.
This variable-time code is not for signing and proves no unforgeability claim.

Import `Zcash.Validation.Historical.RedJubjub.Balance` for the opt-in mixed
route. `Scope.pure` and `Scope.staged` couple original preparation to the
successful local `finish` or `finishM`. `Use.originalSpend`, `originalOutput`,
`bindingKey` and `originalBinding` retain ordered source occurrences, the
resolved signing context and the signed balance. Native combined validation
and exact batch comparison remain required; disagreement is not a consensus
verdict. The route covers **V5/V6 after ZIP 216**, not V4. The protocol notes
that canonical R rejection is retrospectively valid on Mainnet and Testnet;
that is not equivalence for arbitrary pre-NU5 inputs. V4 stays on its old route.

`Scope.balance` and `Scope.installed` derive the per-transaction and whole-block
installed value results. The latter requires modern coverage for every present
bundle, including zero-net and output-only cases. `ResidualAt` retains the
adapter, Groth16 batch soundness and circuit interpretation, paired extraction
and commitment non-equivocation, **not** native signature truth. The wire bounds
justify no-wrap. A fixed Pedersen history from genesis remains necessary;
`Scope.spendAt` also requires the initial-root agreement for anchor provenance.
Staged exchange truth and resource bounds, the surrounding deployment, other
native checks and parent fidelity are separate from signature verification.
See the [arithmetic client](../examples/public/RedJubjubClient.lean) and
[installed-use client](../examples/public/RedJubjubBalance.lean).
Run both as external Lake consumers with `python3 -B tools/public_consumer.py
--target redjubjub_client --target redjubjub_balance`. Only the latter
imports historical validation. Before any local signature diagnosis, the
receipt prefix must match the prepared jobs, including the complete ordered
previous outputs; a foreign context is an association failure.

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

`WitnessFamily.Catalogue.complete` remains a regression for the older,
finite family of compatible bases.
## Sapling generator derivation and commitments

`Zcash.Primitives.Jubjub.GroupHash` distinguishes one-shot `groupHash` from
`findGroupHash`, which appends one counter byte and stops at the first
success in 0–255. A failed decode, a cleared identity or exhaustion never
supplies a point. `GroupHash.SignatureBases` suffices for the three signature
bases. `GroupHash.Generators` also supplies the proving, position and note
bases and one-based segment messages `LE32(i−1)`.

`Zcash.Primitives.Pedersen.Protocol` specializes the bounded signed-digit
hash to the canonical 516-bit tree message and 582-bit note input. Use the
separate raw 255-bit path interface for circuit operands, not a reduction
into canonical nodes. The output coordinate is `u`, not the sign encoding.
Try `python3 -B tools/public_consumer.py --target sapling_grouphash_client
--target pedersen_client`. Only the latter imports historical validation.

## Concrete Sapling PRFs and Spend authority

Use `Zcash.Primitives.SaplingPRF.Proofs` for the fixed-width byte PRFs, or
`Zcash.Pools.Sapling.Statement.Concrete` to compose their outputs with the
Sapling Spend and nullifier arithmetic. The Spend relation uses the full
represented Jubjub group where the circuit does; coinbase recipient admission
is not a stronger replacement for that witness domain.

Import `Zcash.Chain.Historical.SaplingAuthorityProofs` for the indexed
accepted-use consumer, with its explicit native proof/circuit and witness
premises. Verifying a block does not compute a private note, key, or Spend
witness; the executable worker does not ask a provider for one.

```sh
python3 -B tools/public_consumer.py --target sapling_prf_client --target sapling_authority_client
```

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
`Sha512` and `SproutJoinSplit` downstream clients.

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
  installed proof span. `ActiveSproutMonetary.loadRetained` specializes the
  same result to the returned winner and the inherited opening cut.
  The physical verification key must be the one selected by the local
  verifier. `ProofCall.Knowledge` is the remaining implication from this
  certified association and this equation to a satisfying assignment.
  Neither the checker nor a successful verifier extracts private data.
  `SproutInventoryContext.fromCertificates` selects once per post-cut
  occurrence. `fromCertificates_selection_adapter` reads back both that call
  and the adapter chosen for its deployment and era, including the distinct
  pre-Canopy revisions. `certifiedHolding` follows that same projected note to
  live membership or an actual earlier spend.

The [active monetary client](../examples/downstream/ActiveSproutMonetary.lean)
uses `certifiedSproutExtract` on the actual local and streamed returns.
It neither asks for a replacement native proof receipt nor reopens the
retained cut. `publishNativeOpened` remains available for the native route.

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

Import `Zcash.Chain.Historical.SaplingLifecycle`. In
`Zcash.Validation.Historical.UtxoProvenance`, `FixedSaplingStep.lifecycle`
and `publishedSaplingLifecycle` use the original transaction and Spend
indices, the selected edge's prefix, and the same verified assignment as
the signature, nullifier insertion and balance calculation. Select a
registered anchor **occurrence**, not a unique height inferred from a root.

For positive old value, `RetainedSaplingAnchor.originOrCollision` gives
an original Output or a path-compression discrepancy. Concrete Jubjub
commitments exclude the padding value. `RetainedSaplingLifecycle.consume`
requires verifier events only for the indexed V4/V5/V6 creator in the
selected prefix. It uses that call's ordered proof extraction, not a
creator binding-key extraction or an extractor for discarded siblings.
The ordinary result excludes the path discrepancy, ambiguous point
extraction and different normalized openings. `zeroValue` preserves authorization,
insertion and accounting without claiming a path or creator.

The extraction, batch, circuit, profile and checked-history conditions
are premises. `RetainedSaplingLifecycle.extend` and `.cut` preserve the
same call, assignment and witness on connected extensions and retained
cuts that contain the spending edge. `.excludesVerifiedSameNote` also
requires consistent nullifier keys. Freshness uses the current inventory,
not the old anchor. It does not exclude spending on mutually abandoned
suffixes. Fixture reconstruction is not a network witness extractor.

```sh
python3 -B tools/public_consumer.py --target SaplingLifecycle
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

## Recovery-key operations

Import `Zcash.Pools.Sapling.Recovery.KeyAgreement` and
`Zcash.Pools.Orchard.Recovery.KeyAgreement` for the represented byte APIs.
These are recovery-site policies, not general Jubjub or Pallas encoding
rules. Use `Zcash.Chain.Historical.RecoveryKeys` for the checked history
consequence and [local recovery keys](historical-validation.md#local-recovery-keys)
for worker selection and scope.

```sh
python3 -B tools/public_consumer.py --target recovery_keys_client --target recovery_keys_installed
```

## Local historical recovery

Import `Zcash.Primitives.ChaCha20Poly1305.Proofs` for the typed IETF AEAD
interface. The two recovery adapters use the prescribed zero nonce and
empty associated data; a locally detected mismatch cannot supply an answer
to the next operation. `Zcash.Pools.Orchard.Recovery.CommitmentProofs`
covers Ironwood's protocol DiversifyHash and NoteCommit computation.
These are functional checks, not confidentiality or constant-time claims.

Import `Zcash.Chain.Historical.RecoveryLocal` for checked completion and
funding with those local operations. The pure clients do not import a worker
or run native proving. `--local-recovery-keys` remains the narrower route;
`--local-recovery` does not widen historical coinbase eligibility.

```sh
python3 -B tools/public_consumer.py --target chacha20poly1305_client \
  --target recovery_commitment_client --target recovery_local_installed
```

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
(cd ../downstream && lake build PallasComposition)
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
same proof inputs. The generic installed-balance theorem requires fixed bases;
the GroupHash specialization still requires extraction for a supported
revision and commitment security. In particular,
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

### Combining checks on a single historical candidate

`redjubjub_history` adds Sapling V5/V6 signature checks to the same checked
history session. For local RedPallas and Orchard/Ironwood tree compression
as well, select `--sinsemilla-history`. Pass the original genesis block,
not just its initialization frame, for local Equihash:

```sh
cd lean
lake build redjubjub_history
.lake/build/bin/redjubjub_history "$SHA_BATCH" "$BLAKE_BATCH" \
  --local-redjubjub --sinsemilla-history --concrete-sha-history \
  --local-pedersen "$INITIALIZE" --note-tree "$NATIVE" \
  --local-equihash "$GENESIS_RAW"
```

Omit the additional modes for RedJubjub alone. `--sinsemilla-history`
implies RedPallas; use `--redpallas-history` for Action signatures without
local Action compression. Select at most one concrete hash mode:
`--concrete-sha-history` includes local BLAKE, while `--concrete-blake-history`
keeps the previous SHA backend. Both retain their audit options. The Equihash
suffix also works without RedJubjub on `redpallas_history` and on the
mixed probe's history modes, before any `--blake-audit` suffix. Each
candidate has one ordered native receipt vector and one publication
decision. A contradictory native binding key is a provider discrepancy,
not a consensus signature failure. Refusal leaves the parent installed.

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

## Ironwood formal route

Use the [Ironwood client](../examples/public/IronwoodClient.lean) with the
same `zcashLean` dependency and an ordinary, **non-`module`** Lean file.
The selected upstream verifier still uses the pre-module format. The
[public entries](ironwood.md) are explicit targets of the normal library
build, separate from `import Zcash`. A parser or hash client need not load
the verifier. The comparison route needs the independent native result.
`Zcash.Chain.Historical.Ironwood.LocalAcceptance` instead binds the local
verdict to the installed occurrence and retains separate signature receipts.
See the [downstream client](../examples/public/IronwoodLocalAcceptanceClient.lean).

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
semantics of remaining native jobs are separate premises.

### Orchard Poseidon and nullifier derivation

In a non-`module` file, import `Zcash.Primitives.Poseidon` for `hash` and
`hashBytes`, or `Zcash.Pools.Orchard.Nullifier` for `derive` and `deriveBytes`.
The [ordinary client](../examples/public/PoseidonClient.lean) checks an
ordered two-field hash, a rejected encoding, and the nullifier at a
base-field wrap. These imports use the legacy value-level port, but do
not import the Action verifier or require a private circuit witness type.

The byte adapters take exactly 32-byte canonical little-endian field
encodings (key first) and, for derivation, a full canonical Pallas point.
`hash_schedule` relates the hash to the 4/56/4 ordinary rounds and
`deriveBytes_readback` gives exact input and output encodings. An identity
commitment is a mathematical input, not a valid-note certificate.

The separate legacy import `Zcash.Chain.Historical.Ironwood.Poseidon`
provides `FormalUse.poseidonAlternatives` and `Lifecycle.composePoseidon`.
The selected profile satisfies `Statement.Ironwood.Compatible` without a
primitive agreement premise. The bridge preserves the actual indexed
witness branch, matching proof producer and deployment, classified
failures (or event exclusions), binding residuals and accepted history.
The resulting insertion is about the same original Action; ordinary
validators still verify a proof and do not receive private preimages.
The [bridge client](../tools/ironwood/clients/PoseidonBridge.lean) applies
the original lifecycle origin-or-failure theorem to that concrete profile.

## Monetary accounting at a retained cut

Use `Zcash.Chain.Historical.Monetary` for the inventory laws. The
[publication example](../examples/downstream/MonetaryPublication.lean)
imports `Zcash.Runtime.Historical.MonetaryPublication` without a `module`
header. `publishNative` and `publishFullLocal` consume the actual
`publishRetained` return. A candidate that merely finished validation is
not an installed balance.

Start with `CertifiedCut.ofNative` or `CertifiedCut.ofRetained`. An earlier
local Sapling completion need not supply a native Sapling receipt. The cut
needs initial root agreements and openings for the initial notes being
accounted for. A positive spend reaching behind the cut requires coverage
of that pool and position. Earlier issuance, missing openings and the
initial public-versus-opened discrepancies are not repaired by activation.

The incumbent `ExtractedSuffix` records the ordered openings, including
zero-valued creations. Rewind keeps its actual prefix. On the fresh suffix
each route derives the accounting rows from the original proof sites.
Supply the extraction context for each replay edge, then fix one
`ExtractionChoice` within that context. `NativeReplay` keeps the supplied
models and `FullLocalReplay` keeps the certified assignment projection and
returns. Another projection with the same public amount is not a substitute.
The worker proof establishes availability; `Chosen.unique` keeps one family
for creator lookup, spending and balance. Even for a spend on the retained
prefix, a post-cut creator must match the selected creation row. Sapling
authorities compare the normalized note opening, position and key, not
unrelated raw witness fields.
Extraction, Binding, path and key consistency, actual provider meanings
and the selected Sapling setup remain premises. `Published` exposes the
fresh sites, per-pool `PoolAgreement` and conservation at the returned tip.
Both routes retain the old authorization of the common prefix. Even the
native replay theorem mentions local proofs there and depends on the
existing Pallas and Vesta group-order certificates. Full-local replay also
uses the selected verification-key certificate. Greatest work is relative
to eligible retained contenders.

`assetValue` includes immature and encumbered UTXOs and outstanding opened
notes, not evidence that anyone can spend them. It also includes deferred
funds, the stored NSM reserve and the public Sprout balance.
Skipped transparent outputs are counted from original scripts separately
from claim loss. Fees transfer value internally. The stored seed is an
explicit credit, not a second subsidy or a proof of prior funding.
`History.noAdditionalInflation` needs a bound at the cut;
`History.absoluteBound` additionally requires a nonnegative initial deficit.
[CrossPoolComposition](../examples/downstream/CrossPoolComposition.lean)
distinguishes supplied arithmetic from authenticated worker executions.

### Opened Sprout assets

`SproutInventory.History` keeps the exact row/slot and original creator of
each holding, not an amount indexed by commitment bytes. Both old slots
are processed before the outputs. Zero-value waivers do not waive nullifier
insertion. An interstitial spend must use the earlier visible origin in the
same transaction or its valid parent lineage. Rewind restricts the incumbent
family; the replacement cannot reopen a retained creation differently.
The cut opening family is fixed for the history. Coverage at that boundary
does not assert that a later creation is still unspent. For a reached
positive slot the history tracks whether that occurrence remains live or
has a prior spend. Binding and authority comparisons concern the reached
openings of that creator, not uniqueness of every possible note.

`publishNativeOpened` and `publishFullLocalGroth16Opened` specialize the
returned publication to an active NU6.3 suffix and the NU7 freeze. The
full-local route takes the checked Groth16 result, not a kind-5 provider
premise. `publishOpenedRefused` keeps the incumbent. Supply the certified
cut, opening coverage, extraction, circuit and setup assumptions, creator
and nullifier consistency and the remaining exchange laws. This does not
establish knowledge for PHGR or original Orchard, nor repair an earlier
deficit or establish an unconditional genesis bound.

The opened measure **replaces** the public Sprout coordinate. Write
`d = public Sprout − opened Sprout` at the cut. At the tip, opened assets
plus `d` equal reported assets; opened deficit equals reported deficit plus
`d`. The sign is unrestricted. A freeze preserves the actual inventory,
not just its value. No worker report discloses the private notes.
`OpenedHistory.selectedAbsoluteBound` only bounds the selected holdings.
`OpenedHistory.absoluteBound` additionally requires coverage for the same
cut families and nonnegative backing. Neither is needed for the signed
relative identity.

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
issued). Use the original producer snapshot and original readers for those
records. Never retry a failed v2 check as v1. A source comparison is not a
fresh execution, contract check or verification of absent binaries.

## Imports and promises

`Zcash` combines `Zcash.Spec`, `Zcash.Exec`, `Zcash.Proofs` and the
primitive and historical Pallas and RedPallas entries described above. Import only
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
