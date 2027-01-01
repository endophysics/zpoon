# Experimental NU8 consumers

NU8 is opt-in and is not exported by the stable `Zcash` umbrella. Depend on a
specific ZPOON revision using the ordinary Lean package instructions, then
import only the experimental route you need:

- `Zcash.Experimental.NU8` provides the V7 framing, transaction, policy,
  state and component proof APIs. These checks alone do not install a block.
- `Zcash.Experimental.NU8.Acceptance` adds configured deployment selection,
  staged validation, source history and retained-state publication.
- `Zcash.Experimental.NU8.Acceptance.RedPallas` adds individual signatures
  and concrete Pallas preflight. Use `RedPallas.validate` or supply
  `RedPallas.withConcrete backend` to `Acceptance.validateM`. See
  `NU8RedPallasComposition` for indexed Action and binding readback.
- `Zcash.Experimental.NU8.Selection` adds cross-activation selection and
  checked publication over locally known eligible histories.
- `Zcash.Experimental.NU8.Resources` adds [source-derived budgets and cost
  bounds](nu8-resources.md) for the acceptance and retained selection routes.
  This separate import is not a new consensus policy or a deadline guarantee.

The `nu8_acceptance` and `nu8_selection` workers accept `--local-redpallas`
after optional `--parallel N` and `--spend-batch` arguments and before `--local-bonsai` or
`--legacy-h600`. In individual mode, post-activation mixed blocks retain
native proof and individual signature calls. For eligible SpendAuth jobs,
[batch mode](#opt-in-ironwood-spendauth-batching) overrides individual
comparison, including when RedPallas is selected by `--local-sinsemilla`.
In individual mode the worker checks receipt ownership in source order,
then runs SpendAuth and Binding from the resolved plan before publication. V5/V6 use their common message; V7 uses each original site's
digest, including binding. A failed proof is not a signature failure.
A matching negative signature rejects; disagreement is a provider failure,
so even a correct local result can be vetoed. Transport failure can prevent
local execution altogether. The `redpallas` attempt rows record only entered
local checks, including a failed last call, independently of native receipts.

`Installed.authorization` uses the installed block and typed proposal.
`Residual` still requires aggregate proof, Sapling, transparent and recovery
meanings; header, hash, tree and predecessor obligations remain. The local
Bonsai specialization shares the SHA interpretation. Formal Ironwood checking
on this comparison route is additional, not a way to skip the native proof.
For this RedPallas-only interpretation the equations do not require native
signature truth, but protocol identification takes `FixedBaseAgreement`.
Neither key extraction nor batch soundness follows. Parallel equivalence
requires compatible entered runs, not identical timeouts. The native work
bound does not include local curve arithmetic.

## One selection from genesis through activation

The [typed API](public-api.md#typed-experimental-validator) offers a separate
source-to-execution direction. `Proofs.ofSourceRows` uses independent original
Sapling and Action equations, including the selected message, encoding and
proof revision. For Actions, `NU8SourceAction.OriginalSource.run` derives
the layout and adapter identity from ordered source rows and the original
proof spans. Repeated occurrences are selected by position. `realize`
produces the selected evidence; `edge_complete`
produces the actual observed result. `runWorker_original_complete` and
`selector_worker_concrete_source_session` consume the checked deployment,
original historical prefix and finite command sources, including refusals.
Their operating hypotheses describe reached IO turns, not successful loops.
Use `selector_worker_concrete_recorded_source_session` for a live batch owner.

`individualMoney` uses deterministic evidence. `settlementFromCut` and
`settledMoney` keep the actual returned controller, ancestry and cumulative
debit record. Monetary soundness on conditional paths still requires the
opening laws, live entropy/owner conditions and exclusion or a bound on the
relevant bad events. Valid member acceptance alone needs no such exclusion.
Published amounts are not private inventory disclosures.

```sh
nu8_acceptance --local-validator GENESIS.raw PROFILE --signature-deployment modern ADVANCES
nu8_selection --local-validator GENESIS.raw PROFILE --signature-deployment modern REPLAY CUT
```

`PROFILE` is the scheduled deployment document, not a successful initialization
receipt. The worker checks the original genesis against that deployment; an
absent activation is not a schedule. `--legacy-h600` explicitly selects only
the pinned unscheduled fixture overlay. The acceptance worker replays to the
predecessor. The selector can start earlier and rechecks the winner's original
suffix against its common ancestor, including historical blocks. The selected
era and fixed SDK determine the JoinSplit signature rule. The worker checks
canonical empty Sprout and Sapling roots and frontiers, and rejects a `legacy`
cut reaching Canopy before acquiring keys. A later extension through Canopy
is unsupported, not an invalid block or a missing provider.

| Route | Authorization and remaining operations |
|---|---|
| `ExecutionConfig.local` | No consensus-verdict executable. Historical SHA/BLAKE, header, Script, sigops, commitments, trees, eligible recovery, Sapling, Action, PHGR, Groth16 and JoinSplit signatures are local. Modern V5/V6/V7 adds the selected local PQ, header, recovery and shielded checks. |
| `ExecutionConfig.hybrid` / `--hybrid-validator` | Same modern producers. Historical PHGR (kind 3) alone remains external, in original order. |
| Default individual / strict audit | Individual checks remain decisive. Audit records the comparison; an aggregate positive is not an individual verdict. |
| Conditional SpendAuth | Only eligible groups use this owner. Preserve live entropy after freeze, budget, cumulative charges and exclusion of the charged bad event over eligible paths. Failed private work can retire a ticket without installing state. |
| Positional native and comparison routes | Retain their requested service operations and exact associated replies. No local error can fall back to a native success. |

Opening fields `executionProfile`, `joinSplitSignatureDeployment`, `shaMode`,
`blakeMode` and `historicalLocalWork` describe the admitted prefix. Local PHGR
also reports `sproutPhgrMode` and `historicalLocalPhgr`. Counts describe
installed operations, not provider calls. A hybrid opening supplies the count
and ordered original PHGR occurrences (`historicalExternalPhgr` and
`historicalExternalJobs`). `tools/nu8_reports.py` checks the reached attempt
plan, session, generation, parent, source, phase and progress. It compares
`externalJobs` with the ordered residual of historical `receiptJobs`, not
just the kind numbers, and checks modern `externalOperations`. Pass the
original commands to `captured(..., requests=...)` to bind a recording to
those inputs; without them it checks internal consistency. Publication advice
comes from the outcome frame, even when trailing diagnostics are incomplete.

Use the `NU8Capacity` and `NU8MonetaryPublication` consumers for returned
worker and accounting facts. Activation preserves the same typed coins,
lockboxes, reserve, persistent openings and frozen Sprout discrepancy. No new
seed or gross-turnover cap is introduced. Verification does not reveal
private assignments or prove old PHGR knowledge. Parameters, checked source
metadata, compiler/runtime, host resources and the existing extraction,
initial-cut and deployment assumptions are not external verdict processes.

The local session proofs also cover supported late stops. In
`Zcash.Validator.NU8.Proofs`, use `validate_late_refuses` or
`install_late_refuses` with a reached source site and the service facts
for that prefix. `LateRefusal` separates Script/PQ, Sapling and Action
proofs and signatures, required recovery, payout and inventory/tree/history
rules. Original source, selected deployment, actual earlier work, reached
collector and host effects are required; a final negative receipt is not a
substitute for the rule. Historical rejection in the mixed line uses the
full-local ordered Action case. `RefusedSource.debits` and
`StoppedSource.debits` count the work actually issued. A stopped private
suffix neither installs its hypothetical balances nor clears conditional
ancestry. Individual fallback is a different case from a conditional
positive; the latter needs the lifetime bad-event qualification for
soundness. See the [outcome table](public-api.md#typed-experimental-validator).
## Streamed worker reports

Use `tools/bonsai_session.py` for live commands and `nu8_reports.report_file`
for saved stdout. Both workers emit `nu8-report-v1` by default. A command
produces an `outcome` (invocation, owner, status, progress and `committed`),
contiguous `chunk` frames (byte offset and hexadecimal payload), then
`complete` with the total logical byte count and measured frame peaks.
Chunks may split a field or a UTF-8 sequence. The envelope's owner applies
to the entire invocation. `complete` is required even if a partial body parses.
Standalone `--deployment` remains a one-response query.

New logical bodies carry `causeSchema: 1`. A refused checker attempt has a
`cause` object with stable `category` and `code`; `txIndex` and `itemIndex`
identify the original site where available. Successful attempts have no
cause (absent or null). The physical protocol, decision, owner and legacy
status fields are unchanged. Readers also accept unmarked legacy sessions,
but not a schema switch, unknown typed code or incomplete frame sequence.
Do not treat an interpretation failure as consensus rejection.
A typed, framed refusal must agree with the terminal attempt and its status.
For example, `missing-input` records both the transaction and input indices;
`subsidy` refers to the coinbase, not an arbitrary balance failure. A wire
error retains the transaction ordinal when decoded. Inventory failures
identify the pool without inventing an Action revision. A selected local
spool I/O failure is operational; a byte cap is quota. An unframed legacy
row cannot claim `causeSchema: 1`.
Acceptance also reports the top-level cause, including refusals before
entering the checker. A selector preflight need not have an attempt. A
local Action refusal identifies `pool` and `revision`; optional quota fields
are `requested`, `available` and `reached`. The latter describes already
issued work, not a promise that a failed operation refunded it.

A checked candidate or progress on a private rebuild is not publication.
Selection reports name `operation` on `publish` and `detach`. A successful
detach retains the legacy status `checked` but **commits** the selected
ancestor; a refused detach does not. Use `committed`, not `status` alone.
A lost stream **after** a committed outcome means publication with incomplete
observation, not a rejected block. Before an outcome, publication is unknown.
Do not resubmit blindly. In a live acceptance session `observe` reads the
installed state without issuing a new check. The reader spools the original
body and exposes large arrays by file-backed views. Preserve the spool
while using those views. Optional attempt diagnostics can be abbreviated;
inspect their retention counts separately from the authorization ledger.

Acceptance campaigns retain each session's physical `.replies.jsonl` beside
the logical reports. Verification pairs each outcome with its command and
checks the logical content against the completed frames. Older logical-only
campaigns require `--legacy-reports` when verifying; this does not authenticate
a missing commitment record. An inconsistent commitment is a protocol error,
not a reason to retry a switch.

A rechecked winner has the same source and monetary coordinates as the
checked contender but can have different generations and SpendAuth tickets.
Verify the contender against admission and the installed path against its
fresh replay and the charged journal, including failed attempts.

For an acceptance replacement send `switchBegin`, then ordered
`switchDetach` handles and `switchBlock` inputs, ending with `switchEnd`
or `switchCancel`. Use the same session and generation throughout the
command. No staged input installs a private prefix. `--frame-bytes N`
selects an input **record** limit including LF; use a larger limit if necessary. If a
wrapper hides this option, pass `input_frame_bytes=N` to `Session`. Only
a valid switch whose staging envelope fits is split. Other requests stay
one command, so one refusal cannot leave a stray reply for `observe`.
Selection plans default to the exact number of replacement edges. An explicit
`capacity` remains an operational ceiling, separate from the attempt budget.

For historical startup and retained replay only, see
[Sprout proof ownership](historical-validation.md#historical-sprout-proof-ownership).
Select `--local-sprout-groth16` or `--compare-sprout-groth16` in the shielded
authorization slot. To select the independent signature adapter append
`--local-joinsplit-signature legacy|modern` or
`--compare-joinsplit-signature legacy|modern` **after** the positional
arguments (including the selection root height). Legacy is pre-Canopy only.
Default is native for each. Keep comparison rows and omit only standalone
jobs, in the same order at startup and when admitting or rechecking a fork.
The retained native-Sapling crossing is exercised by
`tools/nu8_local_action_routes.py --role selection --native-comparison` with
the funded activation and local-action inputs. This does not enable active
Sprout after the freeze, change batch debits or select local state recovery.

## Local legacy Script

For `nu8_acceptance` and `nu8_selection` the default Script backend is
unchanged. Select `--local-script-hashes` to compute all five reached
hash opcodes locally, leaving ECDSA external. `--local-ecdsa` verifies
each reached trial locally and leaves VM hash opcodes external on the
mixed route. Historical-only workers separately retain their local SHA
dispatch. Use `--local-script` or both standalone flags in either order
for both operations. Duplicate owners are rejected.

V7 legacy inputs use their preselected message. Old V5/V6 inputs use
their own signing mode and the resolved spent vector, retaining local
digest construction. Local false is a trial outcome, not a fallback or
necessarily a Script rejection. `scriptMode` reports a non-native
selection. Combined mode needs no Script primitive worker; independent
verdict receipts, PQ authorization, shielded jobs and other validation
gates still have their own owners. Parallel collection reconstructs
source order before publication. A later PQ refusal does not mask a
bad answer to a reached local V7 legacy operation. This check does not
inspect unreached V5/V6 work. It does not guarantee availability,
identical timeout behavior, or unforgeability.

Import `Zcash.Experimental.NU8.Acceptance.ScriptLocalSource` for
`ScriptLocal.validate_sound`, `validateM_sound`, `v7_input` and
`old_input`. These specialize the reached primitive meanings without
removing residual authorization, receipt, parent or deployment conditions.
Use `Zcash.Runtime.NU8ScriptInstalledPublication` for the retained
publication bridge. `attempt_installed_combined` takes residual laws
for the production collector's returned answers on that run.
`CheckedReplay.Along` restricts the corresponding publication laws to
the returned witnesses on the replacement path. See the separate
[production proof client](../examples/downstream/NU8ScriptRuntime.lean).
The configured H602 mixed candidate and late refusal are original-block
exercises, not a public activation.

```sh
python3 -B tools/public_consumer.py --target NU8ScriptLocal
```

## Protocol-derived Action trees and RedPallas

Choose `--local-sinsemilla` on `nu8_acceptance` or `nu8_selection` after any
parallel/frame options and before `--local-bonsai` or `--legacy-h600`.
This opt-in includes the local RedPallas gate with the same SpendAuth
batch override; `--local-redpallas` is not needed. The default route is unchanged. For example, the option prefix
`--parallel 4 --local-sinsemilla --local-bonsai` uses an isolated scheduler,
local Action compression and per-site RedPallas, and local Bonsai. Without
`--local-bonsai`, the PQ verifier is still the selected native worker.

The historical replay and any historical part of a replacement use the same
local Action compression as modern acceptance. Historical Script, Sapling
and compared native append receipts stay independent. After activation,
the local exchange supplies Orchard and Ironwood compression to the existing
checked runner. The roots installed in those pools are used to construct the
MMR; an empty append keeps the tree bytes but still has its ordinary anchor
registration. A mathematical undefined compression result is not a provider
timeout. The attempt trace marks entered local Action rounds and records
their original pool, height within the tree, children, request, and result.
Neither observation nor native comparison provides a replacement tree.
The historical actor can reuse bounded, locally computed compression values
by exact level and children; it always returns the current request, never a
cached job, result envelope, or tree state.
Modern SHA/BLAKE, Sapling, Equihash, Script, native proof, Binding,
recovery, funding and capability checks keep their separate roles. This option does not enable the formal Ironwood proof checker.

Import `Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla` for `validate`
and `validateM`, `ProtocolSinsemillaAuthorization` for original installed
old-format and V7 signatures, and `ProtocolSinsemillaHistory` for the
cross-activation retained and publication theorems. `ProtocolSinsemillaProgress`
states sufficient admitted budgets with the real local exchange; runtime
scheduling refinements are in `Zcash.Runtime.NU8ProtocolSinsemillaProofs`.
The downstream `NU8ProtocolSinsemilla` example reads a SpendAuth and Binding
pair from their original V7 use sites.

There is no Action-exchange truth, Action empty-root, or role/base-agreement
premise on the selected route. SpendAuth uses the spending base, Binding
verification the randomness base, and the binding-key subtraction the value
base. Parent representation, authorized historical execution, other
provider and build meanings, native comparison, deployment and registry
conditions remain wherever used. Neither these facts nor the runtime trace
prove signature security, proof-key authenticity, native proof refinement,
public ancestry or liveness.

## Installed monetary accounting

Use `Zcash.Experimental.NU8.Monetary` for the accounting rules and
`Zcash.Runtime.NU8MonetaryPublication` for acceptance readback. For
selection through the concrete historical Action checker and the returned
worker, import `Zcash.Runtime.NU8ReturnedSelection` from a file without a
`module` header. `WorkerOpening.prepare` and `WorkerOpening.Prefix.replay`
consume the admitted raw inputs, provisioned keys and positioned source
turns. `WorkerOpening.OneLine.startup` constructs the nonempty H1 service
from those inputs. `AcceptanceWorker.runWorker_activation` returns the
controller after installation of the first modern edge and EOF.
`selector_worker_local_money` carries the publication, selected accounting
and charge policy through spool cleanup, EOF and both installed-cell reads.
See `installed_acceptance` and `installed_selection` in the `NU8Capacity`
client. File delivery, coherent reference reads, output and retirement of
the actual allocated monitor remain host obligations, not additional
validation verdicts.
`Coins.AssessmentSource.complete` constructs the assessed successor from
source economics and the resolved parent, not a supplied success or a cap
on aggregate V7 turnover. `NU8Acceptance`, `NU8Capacity` and
`NU8MonetaryPublication` carry this through source replies, activation and
selected publication. Truthful available services, sufficient capacity and
retained eligibility remain conditions. Deterministic individual/audit
checks are distinct from conditional batching with cumulative charges and
bad-event exclusion.
This proof client is opt-in. Build it with
`python3 -B tools/public_consumer.py --target NU8MonetaryPublication`.

`crossActivation` carries one certified historical cut and its chosen
openings through the actual predecessor. Embedding counts the stored legacy
coins, carries the stored reserve without reseeding, and starts FDLDF at
zero. For a live state, assets are the sum of actual legacy **and** PQ
payloads, unspent opened Sapling, Orchard and Ironwood notes, frozen Sprout,
deferred funds, FDLDF and the stored reserve. The exact-claim equation is

```text
installed assets + skipped output value
  = cut assets + scheduled issuance + change in stored seed credit
```

Skipped legacy outputs are measured on original output rows, not obtained
by subtracting totals. Fees, voluntary removals and reserve reissuance move
value between coordinates; they are not extra issuance. The absolute bound
also needs seed backing and a nonnegative initial deficit. No statement
infers those conditions, private witnesses or a secure original Orchard
circuit from successful validation.

The reported `frozenSprout` is a public coordinate, not observed private
notes. Import `Zcash.Experimental.NU8.Monetary.FrozenSprout` and use
`selectedFrozen` on the same book, selected opening families and charged
transcript. Provide `SproutInventory.History` ending at the historical cut
and the per-edge freeze evidence. `SelectedReadback.frozenAccounting` then
carries those holdings through embedding and the actual selected spine.
The opened view subtracts the public balance before adding the holdings.
Its deficit is the reported deficit plus the **signed** cut discrepancy
(public minus opened). This neither requires a zero discrepancy nor changes
the published money fields. The `NU8FrozenSprout` public client specializes
this result; `NU8Capacity` is the separate proof-only runtime client.

`defaultAcceptance` and `actionAcceptance` read the returned worker
transition. They require the selected exchange meanings, extraction and
binding openings for the actual offers, and agreement with the creators
of positive spends. The concrete local Action bridge is the opt-in
`Zcash.Experimental.NU8.Monetary.ActionLocal` import.

For a selector without a batch owner, use `nativeSelection` or
`jointSelection` with the configured providers. Both consume the returned
publication, including its historical suffix. `selectedPublication` is
the underlying replay theorem. Its `SelectedReadback.spine` carries the
winning inventory into the next replacement. The opening obligations
concern the selected inputs and their retained predecessors, not
unrequested siblings. Rechecking an original occurrence gets a fresh
owner, not fresh opening choices.

`chargedSelection` and `chargedRefusal` cover the ordinary worker.
`chargedActionSelection` and `chargedActionRetry` use the joint-local
worker's actual visits, including unsuccessful work. A retry gets a new
command log but keeps the same owner budget. A conditional positive still needs the
transcript bad-event exclusion and the owner, entropy and transport
hypotheses.

`monetary` reports the active tip, typed coin sum, **public** pool ledgers,
both lockboxes, reserve, source skips and ordered edge deltas.
`activationPredecessor` is null until that path reaches the last historical
block before activation. It then identifies that block, including after
replacement. Selection reports these with full observations and
on each checked tip; `inspect` returns `detailMonetary` alongside `detail`.
The report contains no extracted witnesses. Public pool balances are not
an observation of the private inventory or its initial discrepancy.

## Local Action authorization

Select `--local-action-authorization` in `nu8_acceptance` or `nu8_selection`
in the Action slot, after any batch and Sinsemilla options and before the
Sapling slot. For example, use
`--spend-batch audit CAP WIDTH QUOTA --local-sinsemilla --local-action-authorization --local-sapling`.
Omit `--spend-batch` for individual checks. `--local-redpallas` selects
comparison and conflicts with complete local Actions. The two NU8 workers
do not accept the historical `--local-ironwood`, `--compare-ironwood` or
`--local-groth16` switches. `--local-sinsemilla` still selects local trees,
not a second signature decision on a locally authorized bundle.

| Occurrence | Proof and Binding | SpendAuth |
| --- | --- | --- |
| Historical prefix and replacement | All deployed Orchard revisions and applicable Ironwood, with the original occurrence’s proof reader. Supply exactly the ordered residual replies. | Same local domain; individual, common V5/V6 message. |
| V5/V6 in a modern block | Local, original bundle and common message. | Individual. |
| V7 Orchard, or ineligible Ironwood | Local, original rows and site-specific Binding message. | Individual with each site's message. |
| Eligible V7 Ironwood | Same local proof and Binding, even if an aggregate succeeds. | Individual by default; audit checks all members. A conditional positive skips individuals. A negative needs funded ordered fallback. |

No native proof, Binding or SpendAuth authorization verdict is used on these
local jobs. A local proof failure cannot be repaired by a signature or a
provider reply. An unsupported input, disagreement on a comparison route,
unfunded fallback or transport error is not proof of an invalid signature.
Sapling, recovery, Script/PQ, header, tree, deployment, history and economic
checks retain their own policies. Preparation alone does not install a block.
After any private progress, only the published result changes the active
path. Charges survive failure, rewind and later reuse. Reusing an old cut
does not upgrade native or conditional evidence to local individual checks.

## Local Sapling authorization

Both `nu8_acceptance` and `nu8_selection` accept `--local-sapling` in
the Sapling authorization slot: after optional `--spend-batch`,
`--local-sinsemilla`, and the Action selector (`--local-redpallas` or
`--local-action-authorization`), and before optional
`--local-pedersen`, header verification, and recovery options. Do not pass
`--local-redjubjub` with it. An incorrectly placed, repeated or conflicting
Sapling switch is refused before replay or provider dispatch.

| Sapling authorization selection | Historical replay and retained rechecks | V5/V6 transactions in NU8 blocks | V7 Sapling bundles |
| --- | --- | --- | --- |
| Neither flag (default) | Native authorization | Native authorization | Native authorization |
| `--local-redjubjub` | Native authorization | Native proofs; compare native and local signatures | Native proofs; compare native and local per-site signatures |
| `--local-sapling` | Local V4–V6 proofs and signatures; `finalize` supplies only residual receipts | Local proofs and signatures, using the original resolved common message | Local proofs and signatures, using the original distinct per-site messages |

The local-only worker selects both embedded Sapling verification keys
once. It builds public inputs from the original effects and physical
anchor, not native proof rows. It verifies the complete original proof
span for each Spend and Output, each SpendAuth signature and the separate
Binding signature. Output-only and zero-balance bundles still require
Binding; an absent bundle does not. Local evidence and native replies have
different provenance. Neither a provider verdict nor an alternative key can
rescue a local rejection.

In local-only mode no mixed shielded-provider request has `pool: "sapling"`.
Action authorization, transparent Script/PQ, recovery, header verification
and tree exchanges keep their selected realizations. `--local-pedersen` selects the
Sapling tree realization independently. The batch owner still handles
eligible Ironwood SpendAuth; local Sapling neither changes eligibility nor
waives the Ironwood residual proof and Binding request. If an earlier group
has already been charged when a later local check fails, the charge remains
but no candidate state is installed. Backtracking and publication recheck
each rebuilt edge against its own current parent and deployment.

An attempted local authorization is identified by
`saplingProofMode: "local-sapling"`. Modern `localSapling` rows give the
original job and transaction positions, and either reached Spend/Output
counts with checked Binding or the refusing role and index. Local proof and
signature rejection, unsupported signature variants, and operational
provider/representation limits are distinct. These traces are observations,
not authorization inputs or claims about private note witnesses.

Import `Zcash.Experimental.NU8.Acceptance.SaplingLocal` for concrete
proof judgments and the ordinary/conditional accepted-use theorems.
`Ready.localSapling` is the authorization retained by the actual installed
edge. Local verification does not recover witnesses; extraction, binding
security, opening uniqueness, and authenticated ancestry are separate
conditions on the lifecycle and accounting conclusions. Import
`Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local` to consume an
installed occurrence, the certificate for the exact selected parameter
bytes and circuit artifacts, and an extractor for that occurrence's
transcript. The returned assignment is the one used for the Spend
nullifier, branch-local anchor, positive creator, and installed Sapling
balance. A zero-value Spend does not assert a creator. A checked setup
association does not establish ceremony honesty, erasure, or extraction.

For joint authorization, use `NU8LocalAction.selected_publication` from
`Zcash.Runtime.NU8LocalActionSelected`. On an arbitrary published edge,
`ImageFacts.edge` returns the Action and local Sapling inventories from the
same `Ready` value. Both use the selector's live session. With local keys,
a Sapling job at its original ordinal has a local reply, not a native
receipt. Exclude bad events on the whole eligible competition, not only
the winning replacement.

For the selection worker, import `Zcash.Runtime.NU8LocalSaplingSelected`
through the ordinary [publication client](../examples/downstream/NU8LocalPublication.lean)
(`python3 -B tools/public_consumer.py --target NU8LocalPublication`).
`NU8LocalSapling.selected_publication` uses the actual `publishM` return
with `selectedValidators`, including the charged batch path. Supply the
issued paths from the same `HistoricalRoot`, its initial tree agreements
and `PublicationLaws` for the selected keys and residual exchanges.
The worker readback retains both Action trees and the Sapling tree on
historical rechecks. `CheckedLocal.fidelity` derives the activation state
from those checks and the historical epoch. Only external tree answers
need provider laws. Ordinary and batch calls retain the owner session.
For strict acceptance, `StrictPublication.safe` derives the exclusion
from individual decisions on the returned and eligible paths. It does not
restrict later uses of the same handle. Conditional acceptance excludes
the batch bad event over those same paths, not just the winner.
`LocalInventory.edge` recovers the original indexed parent, installed
transition and local authorizations. `selectSpends` and
`AcceptedSpend.localEvidence` select the Spends and their original
transaction and job indices. An inherited historical creator need not
have a fresh local proof. Maximality is over eligible retained contenders,
not unseen forks. Sapling selection by itself leaves V7 Ironwood proofs native.

When repeating the activation supplement with a relocated fork capture,
pass `--bins DIR` to `tools/nu8_local_sapling_supplement.py run` and
`guard`. `DIR` contains `nu8_selection`, `sha256-batch`, `blake2b256-batch`,
`bonsai-native`, `historical-canopy-reference` and `shielded-native`.
Their bytes must match the prior host's selected executables. `read` uses
only the retained observations, not the original installation.

## Opt-in Ironwood SpendAuth batching

The `nu8_acceptance` and `nu8_selection` workers accept
`--spend-batch {conditional|audit} CAP WIDTH QUOTA` before the usual provider
arguments. Omit it for individual verification (the default). `CAP` is
0–1024 for the entire worker session, `WIDTH` is 1–16, and the per-group
individual quota saturates at 16. Without local Action authorization, the
provider must support the separate Ironwood proof-and-Binding residual
operation. Its reply is not a complete authorization reply.

Only selected modern V7 Ironwood SpendAuth groups of 1–16 Actions are
eligible. A conditional positive discharges those exact original sites
without an individual call. A negative enters ordered individual fallback
only when funded; only a genuine individual negative attributes an invalid
Action. Before reserving the first audit chunk, the owner checks the
remaining session attempts against the number of chunks and the individual
quota against the number of members. An underfunded audit draws nothing
and spends neither budget. A funded audit runs the aggregate and obtains
all individual decisions. Attempt cap, coefficient-screening and
provider failures are operational refusals. Proofs (including the bundle's
aggregate proof), Binding signatures, other pools, recovery, balances, trees
and header/history checks are not replaced by SpendAuth batching.

In either batch mode **on the native route**, an eligible job's reply includes the
proof and Binding only. With `--local-redpallas` or `--local-sinsemilla`,
the local signature comparison for this packet is **Binding only**. Native
and local Binding disagreement is a provider failure. SpendAuth decisions
come from the owner: every member in audit, no individual check on a
conditional positive, ordered fallback on a funded negative. Ineligible
jobs and individual mode still compare the original sites. The Action
tree option does not change this division of work.

In an enabled worker, send `batchMode` with `mode` set to `individual`,
`audit` or `conditional` and the normal live owner fields. The command
invalidates previously issued work or a saved publication plan. It does
not refund opportunities, change the active consensus state, or relabel
retained edges. Rebuilding a suffix runs the newly selected policy from
its own parent; an unchanged common prefix preserves its existing
assurance. Reusing an accepted prefix is not a new experiment or
individual revalidation. A fresh worker has a new session, not restored
credit for the same lifetime risk claim.

Enabled replies report the session's charged tickets and work in `batch`,
and the active modern edges' assurance in `assurance` (newest first).
A `conditional` edge lists the exact positive ticket sequences used for
that edge. Timed out, rejected, abandoned, and competing candidate work
remains in the session ledger. Negative outcomes never install the
speculative state. Selection compares only eligible checked retained tips,
using the existing greatest cumulative work and tie policy.

`Acceptance.Batch.validate_sound` uses the real prepared candidate and
concludes the corresponding serial source transition and returned state
outside `TranscriptBad` for the published positives. The runtime cannot
test this exception. `Selection.BatchPublication.sound` additionally uses
the eligible contenders' events, not just the installed suffix's events.
The session readback checks exact typed requests and ticket rows; only then
do `adaptive_batch_publication_error_le` and
`adaptive_batch_publication_lifetime_error_le`
bound incorrect publication by the smaller of one and the one-session
bound or the sum of the session bounds. Per-session cost is
`CAP × (2^-128 + δ + μtransport)` under fresh conditional coupling after
the full past. OS entropy, live owner and readback integrity, and compiled
execution remain premises; there is no native SpendAuth aggregate
arithmetic or global independence premise. This is not a durability or
network-wide best-chain claim.

For the live workers, use `python3 -B tools/public_consumer.py --target NU8WorkerPublication`.
For `--local-action-authorization`, the client imports
`Zcash.Runtime.NU8LocalActionExperiment`. `NU8LocalAction.LocalExecution`
tracks actual acceptance and selection calls. `LocalExecution.charges`
embeds the reached reservations in the complete closed session, including
speculative work. `NU8BatchPublication.Closed.worker_action_failure_charges`
starts from a typed failure of `selectedActionAttempt`: later local proof
or Binding rejection cannot erase a prior aggregate charge. The caller
supplies the scoped reference frame, legal continuation and session close.
`local_worker_error_le` and `local_worker_lifetime_error_le` use the same
owner and conditional coupling assumptions as the native route. Neither
bound certifies OS entropy or recovery after a crash.

For the native Action route,
`NU8BatchPublication.Execution` starts at the historical root and records
`switchM`/`resumeM` or the retained book commands, including `completeM`
and `publishM` with the production validators. `Execution.greatest`
certifies the returned image and eligible competition outside their events.
`Closed.charged` locates every earlier debit in the complete closed session,
not just the tickets that appear on the winning branch. `worker_error_le`
and `worker_lifetime_error_le` bound any incorrect result of those executions;
the consumer supplies neither a list of winners nor a per-winner ticket map.

`Execution.timeline` also follows successful speculative checks before a
later refusal, and the final failed check. Command histories record the
initial and final worlds and permit only legal owner transitions between
calls. A policy change uses `configure`; a batch-mode change consumes the
current generation. Neither can restore an old controller. Given the
per-invocation reference frames, `Execution.charges` locates every debit
in order in the closed session. `Closed.retry_charges` separates the
indices of a refused switch from all fresh work on a retry.

`Closed.worker_failure_charges` starts from a failed `selectedAttempt`
return. It recovers the ordered reservations of the reached wire calls,
including earlier successful groups and the charged part of a late refusal.
The caller supplies the frame of this invocation, the legal continuation
from the returned world, and the complete session close, not a debit list.
The frame ranges over the tagged operations entered by the selected worker:
an early Sapling allocation refusal reaches cleanup but no wire or lifetime
operation. This covers typed failures, not an unobserved process crash.

`NU8StrictAdapters.validateIO_strict_selected` compares the actual validator
returns with serial or parallel collection, including local RedJubjub,
RedPallas and Sinsemilla. Both this comparison and `validateIO_strict_serial`
require native Sapling proof verification (`nativeSapling : p.localSapling = none`).
Pass `configured_selected nativeSapling` for the worker's ordinary collector.
`PreparedSelected` relates the script replies, shielded packets
at reached positions, local source decoding and recovery replies. It also
requires strict mode at the reached owner calls. The comparison needs the
common pipeline and a frame for external effects; it does not assume either
collector's verdict. Success compares the full installed state. Two semantic
rejections may report different reasons, for example `shielded authorization`
and `shielded input`. Provider disagreements and operational stops remain
separate. `NU8StrictVerdicts.validateIO_strict_serial` is the narrower serial
comparison without local RedJubjub.

`strict_worker_source` needs strict mode at each reached
owner start and the primitive meanings, but no batch bad-event exclusion.
These are IO equations, not a verification of JSON parsing, the OS or the
compiler. Primitive observations must have their stated meanings. The
mutex, token identities, lifetime cell and ordering of nested calls must
be faithfully interpreted on one live owner. The final ledger must include
all requests and terminal outcomes in order (settle pending losses first).
The fresh conditional law is on that whole path, including intervening work.
A missing or untrusted close is not evidence that the budget was unused.

## Protocol-derived Equihash

Both workers accept `--local-equihash` or `--compare-equihash` after the
optional local signature/tree flags and before `--local-bonsai` or
`--legacy-h600`. For example:
`--parallel 2 --local-sinsemilla --local-redjubjub --local-pedersen --local-equihash --local-bonsai`.
Omit both Equihash flags for the unchanged native default. The options
apply to the modern header decision in serial and bounded-parallel modes,
including every fresh modern attempt in a private publication replay.
They do not change the historical prefix or public-network deployment.

Use `Zcash.Experimental.NU8.Acceptance.ProtocolEquihash` for `evaluate`
and `withLocalHeader`. The header-only endpoint consumes one exact
canonical header, not a transaction-bearing block prefix. It selects a
supported `(n,k)` before width arithmetic. An omitted budget reserves the
selected profile's leaf count; an inadequate budget is not a negative
solution. The source-derived request uses the owning deployment and exact
original header, not a caller-owned view. The whole header continues to
determine identity and compact-target eligibility; the verifier uses only
140 original bytes through the nonce and the separately framed solution.

Local mode does not start the native header exchange. Comparison mode
requires exact owner and Boolean agreement; disagreement, foreign/malformed
response, timeout, or unavailability withhold publication. Neither affects
the original contextual checks or freshness. A future-time candidate can
retry with the same reception rank and a new checking time and attempt
owner. Median-time and expected difficulty failures are not deferred.

`ProtocolEquihashProofs` gives independent validity, exact original-slice
binding, work bounds, `Id` sufficiency and actual Lean IO return/observation
theorems. `Zcash.Runtime.NU8EquihashPublication` specializes installed-state
and greatest-work results without a provider Equihash truth law. It retains
the selected SHA/PQ build, transparent, shielded-proof, recovery, historical
authorization and retained source premises. The published history's modern
suffix is local; historical Equihash is local only for a separately checked
prefix using the existing historical local Equihash route.
Run `python3 -B tools/public_consumer.py --target NU8EquihashRuntime` for
the opt-in proof client. This is not a proof of native agreement, compiled
runtime behavior, public ancestry, availability, or mining/security.

## Local Ironwood coinbase recovery

Both `nu8_acceptance` and `nu8_selection` accept `--local-recovery` or
`--compare-recovery` after the optional Equihash flag and before
`--local-bonsai` or `--legacy-h600`. For example:
`--parallel 2 --local-sinsemilla --local-redjubjub --local-pedersen --local-equihash --local-recovery --local-bonsai`.
Omit both recovery flags for unchanged native recovery. An optional
`--recovery-worker PATH` immediately after the recovery flag position
selects a separate recovery executable without changing the shielded
authorization worker. Local mode never invokes that recovery executable.

With either recovery flag, an earlier shielded authorization refusal
takes precedence over an invalid note or unavailable recovery provider,
including on the serial and parallel paths without local RedJubjub.
`NU8ParallelIO.ordered_refusal` states this boundary after the transparent
gate. `NU8LocalRecoveryIO.standalone_recovery` identifies successful local
replies under the joined-handle and worker-count conditions. These results
do not assert provider availability. Parallel request and response bytes
count only the native supervisory handoff. `localDiagnosticBytes` measures
the separate local observation, not SDK traffic.

The local job consumes the first original bounded coinbase, including its
authorization bytes, and the original ordered V6 or V7 Ironwood Action
views. V5 and absent Ironwood have no recovery work. Zero value does not
remove an Action. The Lean producer runs the existing full zero-OVK
construction, including both authenticated decryptions, key agreement,
DiversifyHash and NoteCommit, before the unchanged economic checker.
It does not change authorizations, eligible recipients, payouts,
fees, reserves or lockboxes.

Local attempt observations identify `lean-ironwood-v3` and retain the
generation, original Action intervals, complete plaintext and ordered
call prefix, including the failing stage for a reached invalid note.
These rows are not SDK observations. Comparison additionally runs the
native worker for each nonempty recovery job and requires exact ordered
agreement, including plaintext and calls; a native negative must agree
on the failing Action ordinal. A disagreement, unavailable worker,
foreign or malformed response does not constitute a consensus-invalid
note. The native SDK frame is source-bound; the generation is owned
by the one-shot Lean exchange, not echoed by the SDK.

The optional mode uses the same one-job scheduling and publication
barrier. Failed acceptance or a failed private replacement does not
install state. The proof client `examples/downstream/NU8LocalRecovery.lean`
recovers a genuine V7 Action by public APIs and demonstrates indexed
accepted-output readback. The selected recovery theorem removes only
external recovery-operation truth; original source, represented parent,
nonlocal authorization, tree and header interpretations, and runtime
coordination remain required where used. It is not a proof of AEAD
security, provider availability or public-network deployment.

## Protocol-derived Sapling trees

`nu8_acceptance` and `nu8_selection` accept `--local-pedersen` after
`--local-redjubjub` and before `--local-bonsai` or the legacy fixture option,
for example `--parallel 2 --local-sinsemilla --local-redjubjub --local-pedersen
--local-bonsai`. Each option remains independent; omitting `--local-pedersen`
keeps native Sapling compression. The opt-in checks the configured genesis
Sapling root and frontier, then uses the existing local Sapling computation
during historical replay and modern validation. Historical native full-append
comparisons can still veto publication; the modern route opens no native
Sapling compression stream. Its tree job still binds the original attempt.
`saplingTreeMode` and the `sapling` rows identify the reached local calls.

The pure opt-in is `Zcash.Experimental.NU8.Acceptance.ProtocolPedersenHistory`.
`output_of_original` maps a transaction and output index to the absolute
position in the installed tree, even when two commitment values coincide.
`across` combines the checked tree history with the other historical
authorizations, without requiring the Sapling whole-append callback.
`Zcash.Runtime.NU8PedersenPublication.publication_source` covers the combined
local Pedersen, Sinsemilla and RedJubjub route. The historical replacement
uses the local Action memo enabled by `--local-sinsemilla`. On a successful
publication, the theorem certifies greatest work in the eligible registry
and reconstructs the published image from a certified rewind and the fresh
historical and modern checks. It does not certify the registry or retained
prefix on its own.

In native mode the modern proof uses the configured Equihash verifier
(command and deadline) on the invocation with that attempt's log. It also
uses the selected PQ build and the remaining transparent, shielded proof and
recovery meanings. The serial and bounded-parallel collectors establish
RedPallas and RedJubjub signatures and the Action encodings and binding
folds; they do not assume their truth from the native replies.
Fresh historical replay uses the selected SHA batch exchange law and a
resource bound for the actual preflight plan, with local BLAKE and history
hashing. It does not assume that its checker already returns a
source-certified edge.
Historical authorization and provenance are still separate premises.
Neither tree backend requires external compression truth or empty-root
agreement: the Sapling result comes from the exact profile check, and the
Action empty roots are proved from the local interpretation. Historical
Sapling whole-append truth is not a premise.
A native comparison can still veto a historical check. Success proofs do not
guarantee provider availability or progress outside admitted resource bounds.

Ordinary allowed Sapling transfers retain all outputs (including at zero
public balance); Sapling coinbase and net-increasing transfers remain
prohibited.

For the pure client, run
`python3 -B tools/public_consumer.py --target NU8ProtocolPedersen` from the
repository root. The separate `NU8PedersenRuntime.lean` example applies the
production IO publication theorem through its explicit runtime import.
`NU8Consumer` includes both examples. The pure client remains independently
selectable and does not import the runtime.

From `examples/downstream`, check and build the opt-in aggregate separately:

```sh
python3 nu8_inventory.py
lake build NU8Consumer
python3 ../../tests/test_nu8_inventory.py -v
```

The inventory checker binds the aggregate to the reviewed example names and
checks that the target remains outside `defaultTargets`. The catalog controls
accept nested comments and reject missing, duplicate, substituted or
wrong-phase imports. The aggregate imports the
existing component examples and `NU8DeploymentSelection`, which composes an
admitted transition with its source relation and source-derived greatest-work
selection with provenance. The stable default build remains separate.

`Acceptance.Deployment.Admissible` requires the inherited ZIP 219 deployment
conditions, representable wire parameters and heights, a scheduled NU7 before
NU8, supported Equihash parameters, and a sufficient historical header window.
There is a height ceiling and an optional exclusive successor stop. This is a
parameterized domain, not support for arbitrary networks or an assertion of
public-network activation. `Deployment.select` uses the candidate height and
returns unsupported outside its domain.

Match `Acceptance.Failure` constructors rather than parsing their diagnostic
strings. `timeDeferred` is retryable, `rejected` is consensus rejection,
`unsupported` is a deployment/capability refusal, and `provider`, `operational`
and `stale` are not consensus verdicts. Selection's `classify` intentionally
maps both provider and operational failures to `blocked` and preserves the
other machine categories. Ownership and generation checks remain necessary
before publishing asynchronous results.

Completeness is scoped: the generic `scoped_complete` assumes `Admitted`,
prior state fidelity, initial-root agreement, header-time eligibility and a
realizing provider. The ideal-provider existence theorem does not guarantee
a real provider's availability or truth. Source and primitive assumptions,
including historical authorization, remain explicit. Greatest-work selection
is over the known eligible checked histories, not unknown network branches;
its source/publication claims require their stated deployment, provider and
historical provenance premises. A supplied state is not authenticated public
ancestry, and these APIs do not promise global liveness or durable storage.
