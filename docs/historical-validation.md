# Historical validation

Run commands from the repository root unless noted otherwise. See
[native check setup](native-checks.md) for toolchains, inputs, and corpus generation.

## Typed local command effects

An `Except.ok` publication is not a commitment. Inspect `committed`,
`refusal`, `progress`, `installed` and `delivery` together. The public
[session theorem](../lean/Zcash/Validator/Historical/SessionCoverage.lean)
uses the actual public IO calls, including the error arms. A program gives
the next command as a function of its public return. `Session.command_complete`
derives the applicable effect rather than asking the client to choose a
success or refusal proof. Diagnostic text is not a classification rule.

| Reached case | Installed state and retained data | Counters, ownership and delivery |
|---|---|---|
| Oversize, configuration, genesis or empty-tree cache refusal | No handle allocated; same entry world. | No invocation or delivery. |
| Raw genesis | Original genesis at rank zero | Live owner; generation zero. The selected keys are fixed in the canonical specialization. |
| Read, missing rank, local residual, stale token, wrong receipt mode or caller bounds | Same index. A ready local residual is empty; a nonempty external receipt list is not a local verdict. | No command report. In particular a foreign or stale capability is not a negative consensus result. |
| Undecodable bytes, repeated notice or already checked rank | No new notice or edge. A repeated notice uses its existing ordinal; checking an occupied rank is a duplicate. | `ReportOnly` keeps the selection session, rank and nomination; reported progress zero. |
| Same bytes at an earlier time than the first receipt | The notice keeps its original time and ordinal; the check fails association, not consensus. | Reported stale, not the early stale-token exit. |
| Fresh receipt, then successful validation | Register a notice; retain the exact child of its parent without installing it. A checked side tip can compete later. | Each fresh notice advances revision and invocation once, not generation. It makes older submissions stale. Validation reports no publication and zero replacement progress. |
| Reached semantic refusal (including an exactly framed empty block), time deferral, context failure, incompatible next-era deployment, tree job exhaustion or mismatch, or zero attempt quota | Keep incumbent, ranks, notices and limits. Record the reached cause at the submitted ordinal. Only the applicable semantic cases exclude an allowed successor. | `RefusedAt`: generation and revision each advance once; the saved slot may remain but old coordinates are stale. Zero progress. If mandatory recording fails, the storage result below takes precedence, including at zero quota. |
| Mandatory receipt, election, configuration, rewind or validation storage refusal | Keep incumbent, tips, notices, limits and prior refusal history. No pending candidate becomes checked. A denied attempt and a denied final decision are distinct. | Generation advances once; revision unchanged. Clear the saved ticket. Report no commit and zero progress. |
| Election or policy refusal | Compare only eligible retained paths. Election returns the greatest-work ticket; refusal leaves the book and clears the slot. A denied rewind does not install and preserves a saved nomination, including its ticket counter. | A new nomination replaces the old token even for the same winner. Policy refusal is not invalidity. |
| Private replacement stopped after `k` successful blocks | Retain the old incumbent, tips and notices, including on failure of the next mandatory append. No suffix of the private replacement becomes active. | `InterruptedAt`: progress `k`, generation advances by `k + 1`, same revision, saved ticket cleared. |
| Final publication decision not sealed | Entire replacement withheld even after every private check. | `WithheldAt`: progress is the full suffix length. Retire the generation past the old one and by at least the private progress, same revision, no ticket. |
| Committed publication, including optional sink failure | Install the nominated winner at its actual cut, with the original ordered suffix. Retained comparison data survives. `current` and `observe` read this state. | New generation and exact installed rank/revision. Full progress. Incomplete delivery records the report without rollback. |
| Configuration or permitted rewind | Configuration changes limits, not the incumbent. Rewind restores the selected ancestor, keeping retained tips. Equal height does not commit a change. | Configuration increments revision. Rewind increments generation even at equal height and keeps revision. |
| Checkpoint and reopen | Move the book, provider, rank, observation and sink through a checked cut. Do not copy a caller snapshot. | Old handle and then cut are spent. The next invocation is preserved. The new owner has no saved ticket; fresh-key separation prevents old submissions being used. |
| Handle or cut close | Release the owned cell even when a modeled cleanup fails. | Repeated close succeeds; using a spent cell fails closed under the primitive release contract. |

`ReportedAt` advances the invocation once, records the actual command,
generation, commit bit, progress and delivery, and preserves the previous
incomplete marker unless this delivery is itself incomplete. A checked
prefix, a returned error and a committed state with missing output have
different continuation certificates. `install_committed_replay` reads back the
winner, replay, installed observation, report, final write and unlock for
the actual allowance. `install_quota_row_denied` covers a failed mandatory
quota record, including at zero allowance. This is a storage refusal, not
a consensus verdict. If that record is acknowledged but the final decision
cannot be sealed, `install_quota_decision_denied` reports mandatory storage
failure. Neither case needs a successful replay of the unattempted suffix.
`install_tree_job_interrupted` distinguishes a reached checker quota from
failure of the attempt or decision row at positive remaining allowance.
`install_reached_interruption` separates the requested allowance from the
reached gate: even with a positive explicit budget, an accepted private
check can lose its mandatory row. The same theorem distinguishes a tree
allocator mismatch from exhaustion and either from an unsealed stop.
`install_decision_denied_with_allowance` covers final denial after the whole
suffix under a sufficient explicit or default allowance. Each interruption
spends the ticket.
`install_torn_sufficient_allowance` covers a committed installation followed
by incomplete output when the sink returns with a failure. `InstallActorReadback`
requires the read of the temporary actor after this specific report’s
terminal write, not a readback law for arbitrary higher-order contents.
`install_returned_at` also gives a live index under the reached host laws.
`Finalize` and `TornOutputHost` bind the actor to the command’s actual
locked entry read. A configured sink can fail on a noncommitting command
without affecting selection or spending the previous nomination
(`rewind_refused_withSink`).

Missing count bytes fail framing at `receive`. Exactly zero transactions
pass framing but fail admission on the represented supported deployment:
`validate_empty_admission` gives `empty-block`, excludes every source
successor, and retires the submitted notice without installing. With a
positive allowance and mandatory storage denial, however,
`validate_empty_admission_spool_denied` and `validate_reached_header_spool_denied`
return the spool error. The generation advances and any saved ticket is
cleared, but the incumbent, revision, pending notice and old refusal log
survive. This includes both wrong-parent and deferred-clock stops. Retry
with a new submission at that rank. An earlier deferral is
not evidence of an invalid transition.

`Session.Program.fromGenesis` starts with no handle or assumed genesis
certificate. Opening establishes `Founded`; the active chain and each side
tip then have a `RegistryRead` for **any** later submission. This includes
Sprout's retained anchors, all three note frontiers and the chronological
history cache, including on an epoch reset. Checking, replay, rewind and
transfer use the actual paths and roots, not an externally supplied state.
`Session.Program.readback` also accepts an observed IO result.

The sequential model has one working handle or cut and a growing set of
spent capabilities. `Session.Environment` binds same-owner tokens to their
issued data. Each step preserves the active rank and carries retained
parents, submissions and tickets through changes to the same live handle.
For example, the caller can reuse the parent returned by `current` after
adding a notice. A submission can go stale without losing its association
with the original notice. An arbitrary token supplied from outside the
session still needs provenance. The validator's own saved election is an
invariant, not a service: opening starts empty, current coordinates identify
the elected winner, and committing a replacement clears the slot. Neither
a stale ticket nor an oversized receive requires reporting storage. For a
replacement, the model permits the first failing
attempt append or tree allocation at any ordinal, quota exhaustion and
failure of the final decision row. An append needs space for the actual
checker response, not for hypothetical responses with longer receipt lists.
Tree-counter exhaustion does not require another sequence number.
Earlier replay service must be adequate;
there is no assumption of success after the first stop. A second independently
live session is outside this model. See
[HistoricalOutcomes](../examples/downstream/HistoricalOutcomes.lean) for
opening and reading the issued handle, receiving a normal block after
an oversized input, and retrying an installed ticket before re-election.

`Session.Supply` includes positive check budgets and successful publication
with the default, exact or surplus allowance. `RankCoordinates` tracks
active ancestors across checks, installation and rewind. The opening
certificate retains the caller’s selection limits. The successful decision
partition carries active rank and policy coordinates, so a client does not
need to supply rank equality after the check. After replay,
`CurrentAt.atActiveRank` recovers the retained parent of the actual `current`
return from the matching original sequence, not equal issuance journals.
The next `receive` need not perform a separate `retained` call. A failed read of a
spent cell preserves the other owner under the stated unlock frame.
`Session.FramedReady` threads a growing inventory of retired handles and
cuts. The lock-entry frame preserves only cells with other mutexes; it
never authorizes a second lock of the held cell. A probe of the old handle can follow reopening, then `observe` can
still use the fresh owner. Fresh-key separation for an old submission is
required at the actual cut opening, not at every past or hypothetical
allocation.

Storage has one additional uniformity requirement. `CommandLock` admits
both the world just after reading the live cell and the world after a
successful owner-key comparison. If both admit startup, the chosen write
or denial must apply from both, even when the command uses only one. For
example, the model excludes a receive whose append would succeed directly
after the read but fail after the key comparison. Preserving the cell
contents alone does not establish this assumption. Finalization uses
`SelectedLock`, which follows the command's actual comparison path.
The storage contract admits the startup payload and closed facade updates,
not allocation of arbitrary predicates on the IO world.

Import `Zcash.Validator.Historical.OriginalOutcomes` for three different
claims about `validate` at one positive attempt:

- `validate_reachable_decision` starts with a nonempty original frame,
  selected deployment, size, parent and clock. It follows the actual
  checker and mandatory recording, including denial. A returned child can
  be a parent immediately. A provider error, quota or denial is not a
  statement about consensus validity.
- `validate_original_observed_rejection` reads a returned `.rejected`
  at the exact issued attempt. `PreparationFault` distinguishes, for
  example, duplicate nullifiers in one transaction from a conflict with
  the set accumulated before that transaction. Later failures keep the
  indexed prepared obligation. Decodable but disallowed Action and
  Sapling points are semantic faults, not prerequisites for success.
- `validate_original_no_allowed` derives a **semantic** refusal from
  absence of a successor. `OriginalSupport` requires representable source
  fields, digest contexts, primitive widths, available pool and history
  geometry and Sprout capacity. `OriginalServices` requires issuance,
  reached tree allocation and capture, cleanup and refusal storage.
  Signatures, proofs, Script and completion can fail together. The
  selected gate, not an arbitrary other defect, determines the return.
  `validate_original_rejected_iff_no_allowed` also uses the measured
  positive services for a source-valid child. Neither theorem applies
  to an arbitrary unsupported input or an unsealed refusal.

The following narrower results remain useful to clients that already have
a particular execution prefix or work on only one stage.

`validate_decision_partition` starts from the original decision frame, not
an assumed positive or negative verdict. On the prepared path it reads back
a successful check or retains the actual typed stop. A public error is not
in general a semantic rejection: the latter requires a source reason. The
preparation/sigops equivalence still needs its other gates, and the original
history commitment mismatch needs only the earlier prefix. On the supported
old-header path, `validate_prepared_ordinary_no_allowed` needs the earlier
source and authorization prefix, ordinary sigops, original component
supply and reached services. Without an allowed successor it identifies
a failed commitment, funding or amount rule. It does not classify an
arbitrary provider error as a bad block. `validate_rejection_original_source`
reads back an actual public rejection on the original decision and Action
representation domain. For a prepared original the certificate retains the
attempt, backend, preparation and gate. The Action branch identifies the
original failing proof or signature. The covered authorizer phases identify
the header commitment, original JoinSplit proof or signature failure, or
an original Script input and failed VM obligation. At the Sprout construction
stop, `OriginalSproutAnchor.atOriginal` excludes both a prior retained root
and an eligible earlier output in the same transaction at the reported wire
ordinal. `validate_rejection_original_source_at` also preserves the exact
parent controller and issuance and attempt worlds. Other dispatch cases
record a reached gate, not an independent failed
source rule. `validate_prepared_rejected_iff_no_allowed` is the stronger
prepared equivalence: each failing pure component must be in its supported
diagnostic domain, Script must succeed on the woven completion rows,
and issue, capture and storage must be available on the reached prefix.
It does not presume which gate fails. For original V4 Sapling uses,
`validate_prepared_v4_sapling_rejected_iff_no_allowed` instead derives the
proof decision from the represented transactions, original signatures
and other source conditions. That theorem still needs valid modern
Sapling authorizations. `validate_prepared_sapling_proofs` instead keeps
both proof families open while requiring the original non-proof fields
and signature equations. It checks occurrences in their mixed order. An exhausted tree job counter gives checker
quota; different allocated identifiers give
provider failure. The latter is not a reachability claim from healthy clocks.

Sequential memory, allocation, reference identity, mutex operations,
private work budgets, reached storage, report and cleanup services remain
assumptions. No claim is made for concurrent reentry, process termination,
allocation failure outside that model, unmodeled cleanup exceptions,
crash recovery or durable storage. The typed results cover historical
V1–V6 through configured NU7, not NU8 or full hybrid completeness.

## Historical branch controller

[Branch.lean](../examples/downstream/Branch.lean) replaces a retained suffix using
original block buffers, receipt times and the checked mixed validator. `detach`
publishes the selected ancestor. `switchBranch` instead keeps the old tip until
the full replacement succeeds. The newest edge is undone first; handles must
match the current generation, occurrence, deployment and full parent and child.
Only locally retained records can be selected. Direct switching is separate
from [greatest-work selection](#greatest-work-selection). Neither route
imports snapshots, persists state or establishes native authorization truth.

Generations are unbounded, session-local naturals outside consensus state.
A failed switch keeps the original tip **and record spine**, but retires past
the last private check, including the failing call. A rejected rewind, empty
switch or detach also advances generation. Re-entering the same state does
not revive old work. The probe checks the outer `generation` separately from
the `completion.owner` returned for the pending preparation. `resume` takes
`blocks: []` and a `completion` containing that owner and the response frame.
It binds the whole parent (including profile), buffer, receipt time and ordered
jobs. Only a live receipt-coverage gap permits correction under the same plan;
a foreign job is not a gap. These are association checks, not authentication
of a caller who can fabricate envelopes. `trial` and `deliver` are bounded
qualification commands for retaining and redelivering a private preparation.

`advance` and `switch` take immutable candidate evidence, **not** asynchronous
replies. The input's legacy request number is not an owner. Reuse requires
fresh preparation and exact receipt-to-job matching, including previous
outputs and profile. The adapter reruns staged hashing, trees, history and
selected Script execution; it does not re-prove cached native results.
Full source acceptance additionally needs the old source certificate,
faithful projection of each new occurrence and granular provider truth for
those exact jobs. Fixed-interpreter state provenance alone does not imply it.

**Cost (analysis).** For a suffix of length *k*, let *Sᵢ* bound the full
parent/child sizes at edge *i*, counting ordered headers and work, deployment,
tree caches, frontiers and history peaks, balances, and all ten finite maps
including prefix, keys and variable-size values. Let *Bᵢ* be original input
size. Worst-case checked rewind scans `O(∑ᵢ (Sᵢ + Bᵢ))` data: one source check
and three complete state comparisons per edge, with temporary map enumerations.
Only returning a retained before-image is constant-time. Reapplication adds
full validation per new block; snapshot output also traverses state. Each
record adds a fixed number of references, but keeps original bytes, accepted
results, past states and changed tree paths alive. Unchanged subtrees can be
shared; without sharing, retained space can grow with the sum of all images
and evidence, including speculative work until it is released.

A command may use one bounded JSONL frame (`--frame-bytes N`, default
32 MiB of payload, excluding LF). This is an operator quota, not a bound
on undo length, replacement length or session lifetime. A candidate still needs
one fitting frame. `workReceive` accepts at most 2,100,000 original block
bytes and a receipt time below 2^64. The standalone legacy worker retains
its 256 MiB line limit; branch commands use the structured decoder. The default
`switch` allowance is one attempt per supplied block. `workCheck` defaults
to one attempt and `workPublish` to the selected suffix length. An explicit
smaller `budget` may stop private work; the incumbent remains installed even
though generations, tickets and provider sequences can advance. End with EOF.
There is no persistence or pruning.

For larger switches send `switchBegin` with `generation`, `observe`,
`undoCount`, `blockCount` and optional `budget`. Reuse the returned `stage.owner`
(generation and opening invocation), generation and observation choice. Send
`switchAppend` with `owner`, consecutive zero-based `ordinal`, and exactly
one `undo` handle (newest first) or `block` (forward order, after all handles).
Finish with `switchCommit` or `switchAbort` and the same owner. No staged
prefix is installed. EOF discards an unfinished switch. Staging retains the
decoded inputs; it is not a constant-space representation of history.

Each invocation, including initialization, emits `historical-report-v1`:
a disposition with owner and `committed`, bounded hex fragments at ordered
byte offsets, then completion with the exact logical extent and frame peaks.
Chunks may split UTF-8 or JSON tokens. Use `tools/branch_sessions.py` and
`tools/historical_reports.py` for file-backed readback. The legacy single-line
reader is only for bounded, explicitly selected archival inputs. Size disk
for the actual acknowledged attempt rows, separators, publication decision
and reader spool; size the sink for the complete wire, not just its payload.

New logical bodies carry `causeSchema: 1`. A refused checker attempt has a
`cause` object with stable `category` and `code`; `txIndex` and `itemIndex`
identify the original site where available. Successful attempts have no
cause (absent or null). The physical protocol, decision, owner and legacy
status fields are unchanged. Readers also accept unmarked legacy sessions,
but not a schema switch, unknown typed code or incomplete frame sequence.
Do not treat an interpretation failure as consensus rejection.

A `quota/attempt-budget` refusal describes the command allowance, not a
checker service limit. A `local-sapling-key` service failure is distinct
from `local-sapling-proof` rejection. Source failures distinguish an
Action field from a proof and a Sapling point from a signature; inspect
the typed site for the field role and point error. A cause that contradicts
the recorded historical reason is not a valid typed report.

For a fresh historical `Handle` configured with a report sink, use
`HistoricalReader.typed_sink(profile_bytes, execution="local", sdk="legacy")`
with the **exact** profile bytes and the configured mode (`local` or `hybrid`)
and deployment (`legacy` or `modern`). Feed this reader the contiguous sink
from invocation one. `openGenesis` does not emit a startup report. Do not mix
this mode with the CLI reader, start it at a cut or skip an incomplete report.

Each checked attempt binds its own source, supplied and normalized receipts
and `localAuthorization` (Sapling sites and Action sites/coverage; null for an
unselected authorizer). These inventories come from the checked occurrence,
not the optional stderr trace. A committed result requires its matching
final decision. A failed mandatory append is a prepublication refusal. The actor installs its decision before emitting it: truncated output
is **not** a rejection or evidence of rollback. Observe `reportStatus` on the
same live session for the latest disposition, incomplete delivery and latest
publication before deciding whether to retry. Contradictory or incomplete
identity evidence does not establish rollback. A local `CaptureFailure`
after validation carries the report and advances the reader; it means the
capture was not persisted, not that the worker failed. This is not a crash
journal.

For scale, the **reviewed** `original-branch` session on Darwin arm64 took
24.20 s for 510 commands including forward validation, providers and output.
At H479 it held 113 headers and 1,810 map entries (1,159 UTXOs, 480 prefix
entries). This is a whole-session observation, not an isolated undo benchmark.

Run `lake build +Zcash historical_branch_probe` in `lean/` for the public proofs
and actor. Build the locked release `sha256-batch`,
`blake2b256-batch` and `historical-canopy-reference` providers. The gate needs
the issued Script capsule (manifest SHA-256
`b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a`)
for original inputs, not its results. For bounded verification place its
`script-vm-capsule.json` and `output/history` under `INPUTS/branch/`.

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$OUT/branch" historical-branch \
  --authority "$SCRIPT_ISSUED" --corpus "$INPUTS/corpora/nu7" \
  --expected-contract-digest "$CONTRACT"
python3 -B tools/script_vm_capsule.py --gate historical-branch export "$OUT/branch" "$OUT/branch.tar.gz"
```

Use a fresh external output and an independently chosen contract. `unpack` and
`verify` use the printed manifest digest and the pinned Zebra vendor tree.
The configured fork is not a public-chain claim. The independent native control
constructs each branch forward, not via a native undo API.
The H109 Orchard siblings retain the same transaction bytes under the H108
parent. Re-mining the header changes the occurrence, not the transaction's
authorization context. The gate checks rollback, legal reuse and H110 on the
replacement, as well as the separate transparent sibling at H478.

### Local Sapling on retained branches

| Worker and compatible choices | Reached checks and residuals | What can publish |
|---|---|---|
| Historical default | Native Sapling and Action authorization. Local script, header, tree or recovery checks do not replace these jobs. | Publish only after all selected checks. |
| `redjubjub_history --local-sapling --local-ironwood --local-pedersen --concrete-blake-history` | Local V4–V6 Sapling proofs and signatures and post-NU6.3 Action proofs. Keep Action signatures, earlier proof revisions, external SHA, other tree and recovery work. | One deterministic mixed candidate. The same receipt schedule is required at every replacement. |
| `pedersen_branch … local --local-sapling --local-ironwood` | Rebuild both local inventories at each new parent. Keep the ordered residuals, including signature-only jobs and matching append results. | Atomic greatest-work selection; private progress or a refused proof does not install a suffix. |
| `--compare-ironwood` instead of `--local-ironwood` | Native combined Action verification **and** the local proof on covered revisions. | Neither implementation can override the other. |
| `redjubjub_history` or `pedersen_branch … local` with `--local-action-authorization [--local-sapling]` | All deployed V5/V6 Orchard revisions and applicable Ironwood: local proof, every SpendAuth, and Binding. No combined or signature-only reply for those jobs. | Deterministic installed result or fresh retained suffix; the inherited prefix keeps its original assurance. |
| `redjubjub_history --local-sapling --concrete-blake-history --local-pedersen --redpallas-history` | V4–V6 local Sapling; local history hashing, Sapling tree and applicable Action signatures. Keep external SHA, other pools’ proof checks and residual recovery. | Deterministic mixed history; no kind 6 job in the receipt schedule. |
| `redjubjub_history --local-groth16` | Same original proof and signature equations **plus** native batch comparison. Even a favorable reply cannot override a failing Binding signature. | Deterministic, only on agreement. |
| `pedersen_branch … local --local-sapling [--local-recovery-keys]` | Local Sapling and Pedersen on every fresh replacement; compare residual appends and replay supported recovery operations. | Atomic retained publication, including greatest-work selection. Private checks alone do not install a branch. |
| NU8 workers (experimental), default or `--local-redjubjub` | Native Sapling authorization throughout. The latter also compares modern signatures. No local V7 Action proofs. | Individual decisions, unless an explicit SpendAuth mode is selected. |
| NU8 `--local-sapling`, serial or `--parallel N` | No native Sapling authorization in the historical prefix, retained rechecks or mixed V5/V6/V7 work. V7 messages remain per-site. Keep Action proofs, applicable signatures, PQ, tree, recovery and economic checks. | The ordered collector controls publication. Parallel preparation is not permission to skip an earlier refusal. |
| NU8 `--local-action-authorization [--local-sapling]` | Covered historical rechecks and mixed modern V5/V6/V7. No native Action authorization verdict. Select the original deployed revision on replay. Keep the other configured providers and checks. | Local proof and Binding. Individual, audit or conditional SpendAuth under the live owner on the experimental track. |
| NU8 `--spend-batch audit CAP WIDTH QUOTA --local-sapling` | Eligible V7 Ironwood SpendAuth groups and their individual members; keep proof and Binding. Local Sapling does not consume this quota. | Deterministic on completion; exhaustion is operational, not invalidity. |
| NU8 `--spend-batch conditional CAP WIDTH QUOTA --local-sapling` | Skip individuals only on eligible positives. Fund negative fallback in order. Other sites and residual gates unchanged. | Conditional on exclusion of charged bad events. No charge refund on a later failure, rollback or reuse. |

Select Script hashes/ECDSA, header checking, tree compression and recovery
independently where supported. For example, `--local-script` does not choose
`--local-equihash`, and `--local-pedersen` does not select local recovery.
Without those choices keep the configured provider checks. The NU8 rows
refer to the experimental branch only. Without explicit local Action
authorization, those routes retain native V7 proofs and Binding.

Select at most one Sapling authorization mode before `INITIALIZE`:

| `redjubjub_history SHA_BATCH BLAKE_BATCH` | Authorization input and result |
|---|---|
| No authorization option | Ordinary receipt route with another selected history option. |
| `--local-redjubjub` | Additional original V5/V6 SpendAuth and Binding equations. Native combined authorization still required. |
| `--local-groth16` | V4–V6 individual proofs and signatures **and** the matching combined receipt. A missing, failed or mismatched comparison cannot authorize a block. |
| `--local-sapling` | V4–V6 individual proofs and signatures, **no** Sapling batch receipt. Keep the original order of every other receipt. |

V4 uses its original ZIP-243 digest and the anchor of **each** Spend. The
prepared deployment selects legacy RedJubjub before NU5 and canonical
RedJubjub from NU5, including when a V4 transaction appears after NU5.
V5/V6 use the original bundle digest and the owning prepared previous
outputs. Each proof uses its original span and ordered public inputs.
An output-only bundle still requires its Binding signature. No private
witness is requested at runtime.

`Zcash.Chain.Historical.SaplingLocalSelected` exposes the accepted original
equations and conditional lifecycle/accounting for the same ordered assignment.
It does not prove or run extraction. Circuit correspondence uses the selected
artifact and its offline setup certificates. Extraction, binding-opening
security and the needed collision exclusions remain separate assumptions. The
zero-value path exception does not imply note membership or a positive-value
creator.
For example, `--local-sapling --concrete-blake-history --local-pedersen
--redpallas-history INITIALIZE --note-tree NATIVE` checks a mixed history.
`preparedJobs` includes the original Sapling jobs. `receiptJobs` omits
exactly kind 6. `localSapling` reports the proof spans, inputs, selected
keys and signed bytes for each successfully checked site. Header, Script,
Sprout, other pools, append and recovery receipts remain in scope. The
native primitive service can enforce this separation with trailing
`--without-sapling-batch`; submitting a Sapling job is then an operational
error, not a consensus rejection. Duplicate or conflicting authorization
options are usage errors.

Use `pedersen_branch SHA BLAKE NATIVE INIT local --local-sapling` for
retained replacement. The `local` positional argument selects the hash
backend; it does not select local proof verification. Each reapplied edge
is prepared against its own parent. A failed replacement does not publish
its private prefix. Use `--local-recovery-keys` to include the supported
recovery key checks. Group these options **before** `--local-equihash GENESIS_RAW`.
Only the accepted branch reply publishes state. On the mixed activation case,
removing the authorization job moves recovery from prepared slot 4 to residual
slot 3; its original job, output and recipient still identify the same insertion.
V4 retains one native recovery result. V5/V6 support granular recovery replay;
neither case needs a native Sapling authorization verdict in local-only mode.
`tools/sapling_local_controls.py` consumes original
receipt schedules, not regenerated signatures or imported state.

`redjubjub_history --local-pedersen` and `pedersen_branch` check the empty
Sapling root and frontier **before** reporting an initialized state, even
without local Equihash. A mismatched profile fails initialization. For local
Pedersen without Action signatures use `redjubjub_history`; the separate
`redpallas_history` always requires `--redpallas-history` or `--sinsemilla-history`.

`pedersen_branch SHA BLAKE NATIVE INIT local [--local-equihash GENESIS_RAW]`
takes the same commands as `historical_branch_probe`. It checks the original
genesis and prepared headers locally only with the Equihash option. In this
target, `local` versus `native` chooses the existing hash backend, **not** the
Sapling backend. Every attempt, including reapplication and selection, uses
local Sapling compression. The usual append receipt must still match. Before a
successful finish can become a checked edge, the checker recomputes the
covered recovery `Gd` and `Commit` operations on that finish's own receipts.
Decryption, other supplied operations and proof checks not selected locally
remain external. Detaching an edge restores its checked parent; no tree is imported.
Standard output remains the branch protocol. Standard error records the
ordered local rounds and recovery calls by allocated note job. `finished`
reports whether the mixed finisher succeeded, not publication. Without
local recovery keys the Pedersen-only check can still veto that success.
Only the controller response determines which state is live.

### Local Action authorization on historical and retained paths

`redjubjub_history SHA BLAKE --local-ironwood … INITIALIZE --note-tree NATIVE`
and `pedersen_branch SHA BLAKE NATIVE INIT local --local-ironwood` select the
same proof checker for Orchard and Ironwood. The validated successor era
selects the post-NU6.3 key. The older Orchard revisions keep their existing
native path. Orchard and Ironwood are separate proof occurrences even when
their original authorization lengths agree. This option applies to supported
V5/V6 historical layouts, not to V7.

In this mode `preparedJobs` retains the original kind 11/15 authorization
jobs. `receiptJobs` replaces covered jobs in place with kind 18 (Orchard
signatures) and kind 19 (Ironwood signatures). Use a native provider that
supports these signature-only jobs. It recomputes the common signing
message from the transaction and previous outputs, checks each SpendAuth
signature and the Binding signature, and returns one verdict with counts
for the successful roles, not per-signature verdicts. The local gate reads
the actual original proof span and ordered
Action rows; a successful signature receipt cannot approve a bad proof.
Add `--local-sapling` independently to also omit kind 6. Other selected
exchanges keep their existing requirements and order.

For **complete local Action authorization**, use one of:

```sh
redjubjub_history SHA BLAKE --local-action-authorization --local-sapling INITIALIZE --note-tree NATIVE
pedersen_branch SHA BLAKE NATIVE INIT local --local-action-authorization --local-sapling
```

Unlike the post-NU6.3 proof-only and comparison choices, this checks every
deployed Orchard revision, including original NU5–NU6.1 and fixed NU6.2.
The era comes from the checked successor profile, not a supplied revision.
The proof reader follows the [selected circuit policy](ironwood.md#pinned-deployment-material).
The local verifier checks the original proof and
RedPallas checks each original SpendAuth and the derived Binding key against
the resolved common message. The ordered residual list contains neither the
covered 11/15 jobs nor substitutes 18/19. Remove `--local-sapling` to retain
the separate Sapling job. Frames must supply exactly the selected residuals.
`--redpallas-history` requests a signature comparison and conflicts with
complete local authorization. A local signature or proof failure rejects
without fallback; an unsupported domain, a comparison disagreement and a
provider or resource failure are not interchangeable with invalidity.

The proof-only joint finisher uses one ordered schedule: it replaces a
covered Action proof job with a signature-only job and omits the Sapling
authorization job. A successful joint completion therefore cannot be
reinterpreted as a Sapling-only completion. `Finished.Completed.saplingModernSite`
selects the returned Sapling inventory and original V5/V6 occurrence.
`saplingInstalledBalance` relates an opened net to the same successor.
The [joint consumer](../examples/public/IronwoodLocalPublication.lean)
uses H426 transaction 2 and Output 0, including its original proof bytes,
actual receipt shapes, tree and updated balance. The circuit opening still
requires the selected certificate, extraction and balance-security premises.
`--compare-ironwood` is an alternative, not a second local-only mode. It
keeps kind 11/15 and requires both the normal combined acceptance and the
local proof check. Local rejection after a successful combined check is
a disagreement. A negative native combined verdict cannot distinguish
a bad proof from a signature failure. Duplicate or conflicting Action
mode flags are usage errors.

`localAction` names the mode and reports each checked proof's original job
and transaction index, pool, revision, byte span and digest, anchor, ordered
rows, binding key and signing digest. Retained stderr diagnostics describe
finished private work; the controller's response alone publishes a new
active state. A bad proof cannot publish any portion of a failed
replacement. Missing, malformed or misassociated exchanges are not proof
rejections, and an unavailable worker or exhausted process budget supplies
no consensus verdict. See [the concrete proof and acceptance API](ironwood.md).

### Historical Sapling setup association

Use `sapling_setup_certificate_client` or `sprout_setup_reference` for
Lean pairing without the setup substitutions. The accelerated Sapling
client uses the linked packed-pairing implementation; the GNU-linked
`sprout_setup_certificate` also assumes the wrapped arithmetic, encoding,
subgroup, hash and ABI controls. A `zpoon-offline-setup-observation-v1`
receipt distinguishes execution modes and binds the matrix, parameters,
role-specific phase-one radix and separate radix-one input. Neither mode's
stdout is a proof term. Agreement on controls is not universal FFI
correctness or evidence of honest ceremony execution.

`SaplingEquationCircuit.selection keys artifact` fixes the concrete setup
relation for both proof roles. It is not a predicate the verifier caller
can choose. The independent proof equation still runs without setup or
private-witness inputs. For accepted openings, `certifiedSetup` consumes the
two checked setup certificates; extraction for that same transcript is a
separate assumption.

`Zcash.Pools.Sapling.Circuit.HistoricalSetup.check` is an offline public
admission check. Supply the immutable Spend or Output matrix capture and
the complete historical parameter file, not just its verification-key
prefix. It checks both SHA-256 digests, the exact selected key bytes, the
public density suffix and query layout, the H and L lengths against the
matrix, and exact public beta and delta cross-group equations. The
recorder already includes the density rows; QAP interpolation uses one
copy, with zero padding to the next power of two.

From `lean/`, with `PACKET` pointing at the selected setup inputs:

```sh
lake --offline build sapling_setup_admission
for role in spend output; do
  .lake/build/bin/sapling_setup_admission "$role" "$PACKET/$role.r1cs" "$PACKET/sapling-$role.params"
done
```

Each invocation checks the selected role and then rejects a change to the
last byte beyond its proving core. The latter is a digest-binding control,
not a test of the algebraic association or a claim of ceremony honesty.

Import `Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate` for
`HistoricalSetup.certify` or the file API `certifyFiles`. Supply the matrix,
complete parameters, the role's `phase1radix2m17` (Spend) or `phase1radix2m13`
(Output), and `phase1radix2m1` from the official Powers of Tau archive.
The selected verifying key comes from the library and must match the file
prefix. These are offline inputs, not dependencies of transaction acceptance.

The checker admits every required point and binds every slot to the exact
original file. It checks normalized, same-τ evaluation bases, the
alpha/beta-weighted bases, and the H recurrence. It reconstructs the
ordered initial queries and verifies the circuit hash and all 97 phase-2
records in order. The entire final H and L queries satisfy individual
inverse-delta equations; no randomized aggregate replaces any slot.
The checker never computes the historical scalars.

`certify_sound` yields public admission and the full `HistoricalSetup.Algebraic`
relation on the same original bytes. `Certified.association` supplies the
association consumed by the selected opening APIs, including
`AcceptedSite.openSelected`. The default evaluator is pure Lean. The opt-in
external setup client can accelerate just the exact two-pair equations;
its compiled results additionally rely on the fidelity of that native
primitive, its coordinate transfer and the compiler/runtime. Runtime
observations are not kernel-checked ground historical theorems. Missing
files and exhausted challenge generation are operational failures.

Digest identity is not hash injectivity. Equality with a historical circuit
capture is separate compiler/recorder evidence, not a proof of Rust compiler
fidelity. Public algebraic consistency does not establish honesty, secrecy,
erasure, knowledge extraction or binding-opening security.

### Local recovery keys

Add `--local-recovery-keys` before the `redjubjub_history` initialization
frame option, or immediately after the `pedersen_branch` hash mode, to
check reached Sapling and Ironwood coinbase recovery keys locally.
The option composes with the historical Pedersen
route, which separately checks Sapling tree compression and the covered
recovery diversify hash and note commitment. The new option checks
recipient admission and the reached shared-secret and ephemeral-key
multiplications against their associated provider responses. The Sapling V2
plan computes the selected hashes, diversify hash and note commitment;
authenticated decryption remains external. The Ironwood V3 plan also
computes its selected hashes; it retains AEAD, diversify hash and commitment
meaning. Neither check replaces ordinary authorization or turns provider
disagreement into consensus rejection. A successful recovery must still
pass the ordinary funding and completion gates before publication; on a
retained branch a failed candidate does not replace the live parent.
If a native job fails, an earlier positive modern recovery in that exact
receipt prefix must still pass its local checks. A forged positive is a
provider failure. Missing future jobs are not demanded, and a genuine
negative with consistent earlier replies retains its original classification.
This includes operational history-root failures. With local signatures,
only the reached Action jobs in a recognized failing prefix require reports.
Association and coinbase authorization failures still take precedence.
A signature or proof-item refusal in a later transaction is reported only
after checking the earlier positive coinbase recovery. Even with only one
signature adapter, a missing or misindexed recovery summary is an association
failure, not evidence that the later transaction is invalid.
A failed Sapling V5/V6 or Ironwood V6 recovery cannot return a successful
summary or trace. The local key gate checks this on typed and decoded rows.
The retained key route checks the authorized receipts immediately after
job allocation and Script enrichment. A local refusal goes to the same
inspector and stops before ordinary replay, tree work or provisional
completion: `finished` is false and no recovered summaries are reported.
On a retained branch, a later transparent Script, amount or funding
rejection does not excuse a contradictory recovery, even when every
native job reported success. Successful candidates still require the
complete ordered inventory.

Use `Branch.validateRecoveryKeys` or `Branch.validateRecoveryKeysM` for
typed key-only validation. For authenticated recovery use
`Branch.validateRecoveryWith p RecoveryLocal.profile` or
`Branch.validateRecoveryWithM backend RecoveryLocal.profile`. Both modes
check reached rows before reporting a provider fault if a failed job also
supplies recovered outputs, even for an unselected pool. The generic
`Branch.guardRecoveryKeys` only vetoes ordinary successes: a checker that
already failed cannot supply its prepared receipts to that adapter.

### Historical deployment choices

The selections below concern the original occurrence and its admitted parent.
They do not change the pinned specification, repair an SDK or resolve an upstream issue.

| Decision | Installed rule and comparison boundary |
|---|---|
| [Prohibited signing demand](../decisions/script-prohibited-message.json) | A reached V5/V6 digest demand with a prohibited suffix or missing SINGLE output stops before ECDSA. An ordinary false verification can be negated; a missing message cannot. The pinned callback's substitute is not the selected result. |
| [NU5 branch](../decisions/protocol-nu5-branch-literal.json) | Use ZIP 252's `0xc2d6d0b4`, not the conflicting protocol literal. Even original V4 at NU5 uses the containing upgrade for its ZIP 243 branch. |
| [Short histories](../decisions/historical-short-history-difficulty.json) and [NU7](../decisions/nu7-short-window-threshold.json) | The checked history includes the retained genesis and uses the deployed averaging window. Through height `W` select the limit; then use the contextual rule. This is not universal agreement with Zebra's short-history or window-change threshold. |
| [NU6.1 debit](../decisions/nu61-predecessor-debit-order.json) | Check the installed deferred balance `D + (C − L)`. On an accepted public prefix with the checked schedule, the activation predecessor has `D = L`, so debit-first agrees. At a supplied `D = 9, C = 1, L = 10` the two guards differ. |
| [V5 input/output presence](../decisions/nu63-v5-input-output-presence.json) | At NU6.3 and later apply the rule to each original layout. V5 does not gain a V6 Ironwood input or output from another transaction in its block. |

`ScriptAuthority`, `DifficultyExec` and `SourceAuthority` demonstrate these
public projections, including a fresh replacement edge and a public-reserve
corollary. Supplied headers and configured deployments are not public ancestry.

### Covered historical validation

The typed [historical API](public-api.md#typed-historical-validator) and
`workCheck`/`workPublish` share the decoded `SelectionProbe.perform` operation,
mandatory spool seal and installation decision. `RawLocalOpening.startLocal_complete`
uses the deployment, original genesis, pinned parameter bytes and primitive
reference services. `LocalSource.Allowed` fixes the original parent, receipt
time, bytes and semantic successor; it does not ask for returned receipts or
an accepted checker call. It includes the source fold, applicable original
proof/signature equations, recovery, tree and history rules.
Sprout inputs describe frontier representation, anchor choice and ordered
commitments; the producer derives cache reads and appends. Sapling plaintext
and primitive relations give the recovery trace. Script spends use their
original ordinal, format, branch and resolved coins, not a local admission bit.

`RedJubjub.historicalCoveredLocal_from_genesis` and `LocalHistory.from_genesis`
start from raw genesis. `historicalCoveredLocalPrefix_complete`, `checked_prefix`
and `choose_retained` also work from an established cut. They require reached
host operations, identifier room, and the applicable attempt/storage bounds.
A prepared attempt consumes one identifier per tree before capture. The last
legal identifier can be used once; exhaustion affects the next attempt.
A covered edge has no external verdict jobs; the local proofs are not statements
of prover knowledge, parameter ceremony security or private inventory extraction.

The [experimental reservation decision](../decisions/public-experimental-reservation.json)
keeps raw decoding and the pinned operational consensus check. On a public
Sprout deployment the otherwise admissible unflagged word `0x7fffffff`
differs from the literal reservation. Private applicability is separate;
reserved group IDs do not pass contextual format admission. Use
`Allowed.protocolTransactions` with the explicit agreement condition when
claiming the protocol-note interpretation. No public block is inferred.

`Zcash.Runtime.Historical.ExecutionConfig` fixes hash, state, authorization
and JoinSplit signature deployment for the invocation. In
`Zcash.Runtime.Historical.LocalStartup`, `BranchProbe.startLocal` checks the
original genesis before constructing the worker. Use `LocalExecution` for
the retained endpoint. `LocalExecution.retained_phgr` obtains the chronological
fresh edges from the spool-wrapped publication. `HistoricalPhgr.retained_equation`
uses a replacement ordinal and a JoinSplit ordinal to select the original wire
proof. `HistoricalPhgr.sequential_equation` reads the corresponding result
from a sequential return.

```sh
historical_branch_probe --local-validator GENESIS.raw INIT --signature-deployment modern
redjubjub_history --local-validator GENESIS.raw INIT --signature-deployment modern
```

| Selection | External verdicts and applicability |
|---|---|
| `.local` / `--local-validator` | None for covered validation. Send `finalize.receipts = []` even with JoinSplits. Local SHA and BLAKE, header, Script, history/auth commitment, trees, eligible recovery, Sapling, Action, Sprout proofs and JoinSplit signatures are checked afresh. |
| `.hybrid` / `--hybrid-validator` | Same entrypoints, except send exactly the original PHGR jobs (kind 3) in plan order. A positive is external evidence, not a local equation. |
| Positional reference, proof-only or comparison | The selected uncovered jobs and services remain required. Comparison is an additional check; a missing reference or disagreement is not a consensus negative. |

Supply `modern` or `legacy` explicitly. The SDK authority and the containing
era select the signature rule, not the transaction version. Legacy is
unsupported from Canopy onward; a replay cannot silently change authority.
`Sha256.Batch.localExchange` preserves the scheduled SHA/SHA256d stages and
original message bytes. No external hash envelope, subprocess availability or
recorder supplies a digest. The original size and in-process resource checks
remain. As with other compiled producers, the compiler/runtime, checked
parameters, host IO and existing accelerator and certificate boundaries
remain trusted separately from the returned source theorem.

This selects one profile for genesis, validation and retained replay through
NU7. Supply the original raw genesis file and a profile-only `INIT`: exactly
`schemaVersion`, `command` (`initialize`), `profileId`, `profileSha256`,
`consensus` and `zebraCompatible`. Do not send a genesis receipt or a block
in that object. The bytes decoded from `consensus.genesis.rawHex` must equal
the separate raw file, even when both digest fields match that file. The
configured genesis hash, threshold and profile must agree. The local header check uses the selected 200/9 or 48/5 Equihash
parameters, the original serialized input and solution, target, Merkle root
and mutation bit. Contextual difficulty and time checks still use the retained
parent. Header legacy and Script P2SH counts must fit the same 20,000 limit.

`branch_sessions.local_validator_init` projects profile-only metadata.
For fresh candidates use `local_validator_candidate` with
`standalone_signatures=True` and `standalone_phgr=True` (false for hybrid).
The older positional `--local-validator` keeps the supplied PHGR and,
unless separately selected, signature slots. Its SHA and BLAKE are now
local too. `redjubjub_history` checks one original block at a time; inspect
`receiptJobs`, `localStateJobs`, `scriptTrace`, `orchardRecovered` and
`localCoinbaseNotes`. A rejected occurrence does not advance the installed
parent. In both workers a computed internal receipt is not a provider call.

Use `historical_branch_probe` for retention, staging and fork selection.
The staged protocol keeps supplied
jobs separate from normalized completion rows; local rows come from the
original prepared block, not a second caller-selected schedule. Inspect
`verdicts`, `orchardRecovery`, the Script transcript and `orchardPlaintexts`
on the appropriate rows. The stream reader checks their order and cardinality
against the original transactions and the deployment retained at startup,
including Script versions and branches, the selected commitment, recovery
spans and every coinbase Action. With the command stream, the reader binds
entered attempts (including refusals) to the direct or staged inputs and
retained replay to the checked rank's original suffix. It retains compact
input and receipt digests for the open stage and selection book, not decoded
history. Indexed reads rely on the validated capture. The reader does not
reverify the cryptography. Reapplication uses fresh
owners and the rewound parent. A preparation or mandatory-spool failure cannot install a candidate;
after publication, report delivery can fail without rollback. Consult
`reportStatus` on the **same live worker**, not a restarted session.

#### Earlier Orchard and Ironwood are distinct

The historical authority is the pinned protocol at
`fe4349d6a619e05226c261a9b2517c86a5fe18bf` (`noteptconcept`, `orchardsend`,
`decryptovk` and transaction consensus rules), not the set of inputs an SDK
can decode. From NU5 through NU6.2 an eligible V5 Orchard coinbase uses
zero outgoing viewing key recovery and **V2** note plaintext, including the
original and fixed Action proof eras. Each Action, including dummy outputs,
must authenticate at its original ordinal. The installed recovery receipt
carries recipient, amount, version and one 564-byte plaintext per Action
(including the memo); a failed Action does not install a prefix. Funding
still uses the prescribed transparent and Sapling recipients. From NU6.3
onward Orchard Actions are forbidden in coinbase, even if a V6 bundle can
be decoded. Ironwood uses its own V3 commitment-randomness rule. Recovery
alone proves neither Action authorization nor private-witness extraction.

### Receipt-free tree and coinbase operations

The historical workers accept `--local-state-trees` and
`--local-coinbase-recovery` independently. For example:

```sh
redjubjub_history SHA BLAKE --local-sapling --local-action-authorization --local-state-trees --local-coinbase-recovery --concrete-blake-history INITIALIZE --note-tree NATIVE
pedersen_branch SHA BLAKE NATIVE INIT local --local-state-trees --local-coinbase-recovery --local-sapling --local-action-authorization
```

The tree flag removes Sprout append and anchor trace, Sapling, Orchard,
Ironwood and history append jobs (kinds 4, 7, 8, 9, 12 and 16). It computes
frontiers, roots and intermediate anchor results from the selected parent
and ordered effects. The recovery flag removes kinds 10 and 17. It executes
the zero-OVK plan on the original coinbase: V4 Sapling V1/V2 according to
the active deployment, modern Sapling V2 and V6 Ironwood V3. It cannot be
combined with the older `--local-recovery-keys` or `--local-recovery`
checks, which **still consume** supplied recovery evidence on these workers.
On the separate NU8 workers `--local-recovery` means independent Ironwood
recovery. None of these options supplies a Sprout proof or a private opening.

For Sapling V1, the [protocol's outgoing recovery rule][sapling-ovk-rule]
checks the published ephemeral key against the recovered outgoing `esk`
and the diversified generator. V1 uses the plaintext's canonical `rcm`;
it does not derive `esk` from a seed. The pinned
[SDK's generic note recovery][sapling-sdk-recovery] skips the ephemeral-key
check when no seed-derived `esk` exists, so native V1 recovery can agree on
the decrypted bytes yet report success where the protocol-based local
route refuses. The native and comparison routes keep their existing behavior.

[sapling-ovk-rule]: https://github.com/zcash/zips/blob/1c3631b99d521c45e5fac7eb2c9acb8621d2b525/protocol/protocol.tex#L9044-L9053
[sapling-sdk-recovery]: https://docs.rs/zcash_note_encryption/0.5.1/src/zcash_note_encryption/lib.rs.html#663-687

Send only the ordered residuals after *all* selected modes. `preparedJobs`
identifies the unfiltered work; `receiptJobs` is the external schedule.
On the full-local Action route an invalid proof or signature releases no
schedule or pending owner. Standalone JoinSplit signatures have no wire
slot, including on pending or replayed blocks; comparison retains that row.
`localStateJobs` and `localCoinbaseNotes` identify locally computed results,
not SDK observations. A residual reply cannot substitute for them. Replay
selects a fresh parent and recomputes them; a failed check leaves the
installed state unchanged. A source association error, unavailable provider
or exhausted resource is not a negative cryptographic verdict. Keep the
provider available for unrelated work such as Script. SHA, BLAKE, header,
Script, JoinSplit, and unselected proof or signature obligations remain
subject to their own modes and interpretation laws.

`LocalStatePublication` reads the installed caches, recovery plaintexts and
fresh retained suffix, including refusal preservation. `publishFullLocalState`
uses this installation in the secure-cut monetary statement; it does not
establish opening availability, solvency at the cut, or active Sprout
inventory conservation.

### Local authenticated recovery

Use `--local-recovery` **instead of** `--local-recovery-keys` in the same
position. The two switches are also available on `redpallas_history` with
its required Action signature mode. `recoveryKeyMode` is `complete` for
the stronger selection and `local` for the previous key-only selection.
Neither is the default.

For V5/V6 Sapling coinbase V2 and V6 Ironwood coinbase V3, the stronger
route additionally authenticates the outgoing ciphertext and the complete
note (including memo) using the derived keys, zero nonce and empty AAD. It
also computes Ironwood DiversifyHash and NoteCommit. No supplied positive
answer becomes a dependent input before agreement. A failed authentication
on a claimed success is a provider contradiction, not evidence of candidate
invalidity. A clean native negative need not supply future operations.

`RecoveryLocal.profile` selects this behavior in the typed finishers and
branch validators. These additional-check modes still require SDK receipts and
ordinary proof, signature, tree, accounting and history checks. No change
to V4 recovery, no adoption for V7, and no claim about side channels or the
security of an encryption service.

### Local JoinSplit authorization

Append `--local-joinsplit-signature legacy|modern` or
`--compare-joinsplit-signature legacy|modern` to `mixed_block_commitments_probe`,
`historical_branch_probe`, `redjubjub_history`, `redpallas_history` or
`pedersen_branch`. Without a flag the native route is unchanged. For installed
Sprout comparisons also select `--local-sprout` before the signature flag.
`legacy` selects 2.0.7 sodium 1.0.15 and refuses Canopy. `modern` selects
4.1.1 patched sodium 1.0.18 before Canopy and ZIP 215 from Canopy. Authority
comes from the deployment and prepared era, not the transaction format.

On `workCheck`, local input must omit kind 2. A successful check stores
one locally verified signature receipt per JoinSplit transaction. When
`workPublish` rechecks a retained candidate, it removes just those generated
rows from the internal input and verifies the signatures again. This does
not allow surplus signature receipts on the external input. Native and
comparison replay retain the original native rows.

Comparison input supplies the exact associated native observation. Use the SDK adapter's `compare-signatures` command for
both verdicts: the default `primitives` failure does not echo the attempted
operation and is not sufficient for comparison. An authorization refusal
precedes the recovery finisher. On success the signature check supplements,
rather than replaces, the selected pure replay from the original cursor in
concrete SHA and BLAKE modes.

One transaction with JoinSplits needs one signature, not one per description.
The local gate binds the ordered schedule and original
bytes before accepting a result. Disagreement or missing support is a provider
failure, never a fallback. Only an associated negative is a signature rejection.
Proof, public-input, anchor-trace, frontier and other jobs retain their separate
requirements. See [the proof boundaries](public-api.md#historical-joinsplit-signatures).

### Historical Sprout proof ownership

Import `Zcash.Primitives.PHGR.VerifierLaws` for `checkProof_iff_historical`
(exact original point admission, represented input sum and five separate
left/right pairing equalities). `Zcash.Primitives.PHGR.Verifier` contains
the executable checker without the proof-only curve dependencies. Use
`Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule` for original-site
checking. `Zcash.Chain.Historical.SproutPhgrInstalled` exposes
`LocalSproutPhgr.atOccurrence`. The selected key is byte-checked against the
1,449-byte production encoding (SHA-256
`4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82`).
The verifier checks canonical points, public-input packing and the five
pairing equations. The compatibility reference is Strict at
`0512e9eb00f97172346e0fac854625d59771e4f7`, not an SDK which skips PHGR.
The original component checks cover V2 and V3; editing the V2 version word
exercises effective-V2 framing only. Verification does **not** prove PHGR
knowledge, extraction or the backing of an inherited Sprout balance.

Choose **one** of `--local-sprout-groth16` and `--compare-sprout-groth16`,
or omit both for native proofs. This is separate from transaction signatures,
anchor construction and all other authorization flags. The option fixes one
key and policy before validation; replay checks each original occurrence again.
It neither permits JoinSplits after the configured freeze nor enables them in V7.

| Operation | Producer and remaining external work |
|---|---|
| V2/V3 PHGR proof (3) | `--local-sprout-phgr` omits this slot. `--compare-sprout-phgr` requires the associated Strict reply and local check. Otherwise native on positional routes. |
| V4 Sprout proof (5) | Native by default. Local removes just these jobs, rejects surplus receipts and verifies the original bytes. Compare keeps the ordered native statements **and** requires the local check. |
| JoinSplit Ed25519 (2) | One per nonempty transaction, not one per proof. Native unless the separate signature mode selects local or comparison checking. |
| Global Sprout append (4) and transaction-local trace (8) | Native unless that historical worker separately selects `--local-sprout`. Local trace roots reset between transactions. |
| Other operations | The configured hash, Script, Sapling, Action, header, recovery and state producers still own their operations. Selecting Sprout never supplies their replies. |

`Zcash.Primitives.Groth16.Sprout` selects the exact 1,828-byte key from
`zebra-consensus/src/primitives/groth16/sprout-groth16.vk` at Zebra
`534549fe6b4c851b4785515fd03380cbea9e1a23`, SHA-256
`4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc`.
The local verifier consumes a complete 192-byte proof, the occurrence's
272 public bytes and nine ordered field inputs (ten IC points). It checks
neither a ceremony nor knowledge of hidden openings. The external hash
interpretation still matters wherever a hash is not selected locally.

Use the authorization option before `INITIALIZE` on `redjubjub_history`
or after the tree mode on `pedersen_branch`. The original `finalize`
reply supplies only the indicated `receiptJobs`; `sproutGroth16Proofs`
records the proof and inputs by transaction and JoinSplit index. In the
retained worker a stale or refused pending reply cannot install a branch.
On `workCheck`, a definite local codec or equation failure is `rejected`;
provider disagreement is `blocked`. The failure detail identifies the
transaction and JoinSplit. In comparison mode an earlier terminal refusal
stops the schedule; a later proof does not replace that refusal.
`--redpallas-history` reads Action attachments at external positions only:
the local proof has no external row, while its comparison still does.

### Offline Sprout assurance

The [archived synthesis and parameter recipe](../tools/sapling-setup/README.md#sprout-joinsplit)
uses the Sprout **Groth16** circuit, not the PHGR ceremony or a Sapling
Spend/Output circuit. From `lean/`, run
`lake exe sprout_circuit_artifact "$H" "$F"` with the absolute recorder
and witness-input directories from that recipe. It compares all 1,989,095
ordered rows (including ten density rows) with the generated system,
constructs both example assignments from independent inputs and checks
all constraints and the recovered witnesses. The two examples are public
test inputs, not private openings inferred from historical transactions.

Use the [compiled Lean producer](../tools/sapling-setup/README.md#compiled-lean-sprout-certificate)
to construct `HistoricalSetup.FileCertificate` and recognize its exact
`CertifiedCircuit` before projecting original proof sites. The independent
Rust setup report is not an input. Use the same key and opening family for
installed and freshly rechecked retained inventories. No transaction worker
links the offline accelerator or repeats the ceremony scan.

The [pure circuit API](public-api.md#selected-joinsplit-circuit-and-setup)
uses a single leading one and nine scalars from the original 272 bytes.
Its common sum must be below 2^64. A zero-valued input may waive membership,
not its nullifier, authorization or MAC. These conditions do not replace
contextual money checks. Reusing an offline certificate requires the same
key, artifact, parameters and public bases. Historical capture fidelity,
compiled arithmetic, ceremony honesty and erasure, knowledge extraction,
collision resistance, cut coverage and initial backing remain distinct
from algebraic association. No new worker flag is needed.

### Local Sprout construction

On `redjubjub_history` or `redpallas_history`, add `--local-sprout` with
the early tree options, before the concrete hash and Script options. On
`pedersen_branch` put it after the tree mode. It composes with
`--local-script`. Omission retains native completion. No later era gains
an extra transaction format.

`Zcash.Pools.Sprout.NoteTree` compresses the two wire-order children
once from the SHA-256 IV, without final padding. The depth-29 reader
checks the entire frontier, root and count; a readable encoding need not
be the writer's shortest form. No JoinSplits means no rewriting of the
current cache. The mandatory append comparison still checks the native
writer's encoding, not an echo of a longer readable parent. Otherwise
both commitments at each original occurrence
extend the global tree in order. Each transaction has its own intermediate
map; a JoinSplit can branch from an eligible older or intermediate tree.
`sproutCompletion` reports the two results separately. Only the global
extension becomes current.

`Zcash.Chain.Historical.SproutProofs` covers pure and staged completion,
empty-base interpretation, retained cuts and atomic replacement.
`SproutCheckerRefines.published_fold` connects the installed balance and
ordered nullifier insertions to successful preparation of a retained edge.
Selecting an older commitment tree does not rewind the nullifier set. Both
native replies remain mandatory comparisons when applicable, not sources
of the installed tree. Disagreement or missing support is a provider
failure. The configured legacy provider constructs kind 8 separately
from global append, with a new intermediate map for each transaction.
Strict PHGR compatibility is not a knowledge-soundness claim. Repeated-root
comparison with first-insertion or external-first implementations requires
consistent tree choices; local extension does not assume injectivity.
Supplied parent fidelity, proof and signature verification, header and
other pool checks remain separate.

```sh
python3 -B tools/public_consumer.py --target SproutTree
```

The standalone `historical_worker` is a different endpoint. Its
`workerFinalize` checks job association and relies on native receipt
results, including the append root. It does not compare the JoinSplit
proof and signature observations with the source plan. The checked
history claims above require the mixed finisher; a standalone replay
alone does not establish them.

## Greatest-work selection

`historical_branch_probe` can take ownership of an already checked prefix and
compare competing descendants. It does not import candidate states. The prefix
is rank 0; the session makes no claim about arrivals before it opened.

### Source and policy

At `fe4349d6a619e05226c261a9b2517c86a5fe18bf`, `protocol.tex:4098–4102`
requires the sum of **all** blocks' work and then the first received **leaf**.
`workdef:15164–15167` gives `floor(2^256 / (target + 1))`. The prescribed
genesis contributes once. Selection uses unbounded `Nat`, not the history
MMR's modular field. A checked edge supplies a valid compact target before
any storage default can be used. Height, header time, hash ordering, verification
order and a peer's advertised score do not break ties. A positive contribution
also means a permitted descendant always beats its own ancestor.

`protocol.tex:14703–14707` makes the median-time restrictions consensus
rules. Lines 14740–14743 instead apply the two-hour bound to the validator's
**current** clock: a refusal can pass later. Freezing the clock at first
reception would contradict this clause. Keep the ordinal, not a deadline.
This decision is independent of the difficulty-window and anchor questions.

`blockchain` requires the trusted settled activation for Mainnet funds or
display. Choose a trusted height and activation hash externally: the upgrade
named in the pinned narrative is not an authenticated current deployment.
A missing required anchor permits nothing. Research mode is **not** that trust
assumption. The protocol describes a 100-block implementation bound but makes
a limit optional. At Zebra `534549fe6b4c851b4785515fd03380cbea9e1a23`,
`zebra-chain/src/parameters/constants.rs:33` uses 1,000. Neither number is
enforced as consensus invalidity. The floor is the earliest usable common
ancestor and the inclusive horizon counts removed active edges only.

Zebra's `zebra-state/src/service/non_finalized_state/chain.rs:2490–2566`
compares partial sums above a common finalized base and uses local tip
receipt stamps, with additional handling of missing/equal stamps. Here
distinct ordinals never tie. No operator preference API is modeled.
`work-zebra-observe` compares the pinned `CompactDifficulty::to_work`
on its per-block `u128` domain and records invalid targets and overflow
separately. There is no cumulative native-width equivalence claim.

ZIP 200 (lines 143–155, 188–199) leaves parent-context validation and upgrade
placement in force on every candidate, including across rollback. Unknown
parents do not justify invalidation. The inherited PoW inventory and
[partial-window decision](../decisions/historical-short-window.json) are
unchanged. The configured Canopy height 106 and NU7 height 480 do not settle
the 17+11 versus 30-header discrepancy or qualify earlier schedules. No
network discovery, durable storage, pruning performance, finality, liveness
or public-chain authentication follows.

### Offline commands

After initialization and any direct checked prefix, send `workOpen` with
`profile`, `digest`, `genesis` (display hash) and `policy`. Every work command
also needs the actor's current `generation`, `revision` (initially zero) and
boolean `observe`. `policy` contains `anchor` (`{"height":h,"block":hash}`,
`null` for missing, or `"research"`), `retainedFrom`, and `maxUndo` (natural
or `null`). No outstanding live preparation may be adopted. After opening,
direct writes and live replies cannot bypass the registry.

- `workReceive` takes `parent` (ordinal), exact `sourceHex` and `receivedAt`
  (first observation time). Receipt means a complete, exactly decoded block
  at a registered parent, even if parent checking is pending. The controller
  assigns a strictly increasing ordinal per new `(parent ordinal, complete
  original bytes)` identity, **not** by sorting timestamps. Re-observation
  with any representable time returns the same rank and unchanged book.
  No slots are forgotten until session end. `workAnnounce` with `advertised`
  creates no eligible entry.
- `workCheck` takes `rank`, `block` and an optional `budget`. In this
  frame `block.receivedAt` is the **validation attempt** time: an unsigned
  64-bit local observation no earlier than first reception. Delayed checks
  and retries need no new registration. The actor requires the same bytes,
  resolves the parent from the notice and prepares the full receipt vector
  against its checked state. It accepts neither a posted state nor a score.
  A clock-only refusal is `timeDeferred` with `failure` stage `prepare` and
  reason `local-future`. Retry at or after `nTime - localFutureSeconds`.
  Range or median failures remain `rejected` / `prepare` / `header-time`.
  Missing receipts, provider failure and exhausted budget are operational.
  Every actual attempt advances generation and revision, even on failure:
  obtain a fresh plan. Preflight refusals and duplicates do not. Successful
  edges permanently retain the attempt's time for replay, cuts, tickets and
  audit. A duplicate cannot change a certified entry. A suspended **live**
  response still requires its exact original time and independent owner.
  `workPolicy` replaces `policy` and advances the revision. With `observe:true`,
  `checked` lists *all* successes, including excluded ones, their ranks,
  work, cuts and policy statuses, alongside the full active state.
- `workPlan` returns the winning rank; retain its `[generation,revision]` as
  `owner` for `workPublish` with optional `budget`. The actor keeps the ticket itself.
  Empty eligibility yields `empty`; a disallowed incumbent with otherwise
  admissible candidates yields `activeExcluded`. Publication compares the
  current nomination and exact ticket again. A stale selection issues no work.
  Attempted scopes retire even on failure. No fallback is automatic.
- `workRewind` with `rank` is separate offline undo, **not** selection.
  It restores only a permitted checked ancestor from the current journal.
  `seedAudit` remains read-only. It does not consume a ticket or filter a path.

### Proof and execution boundary

In `Zcash.Chain.Historical.Selection`, `Managed p root s` requires a
`Registry` rooted at a certified prefix under one interpretation `p`, a
certified active history and its matching checked representative. `managed_start`
and the `Managed.after…` results cover receipt, checking, policy changes,
rewind and publication. `complete_success` records each successful install;
`complete_keeps` preserves earlier successes. `complete_attempt_binding`
connects the original notice to the exact checker call and installed edge.
`retry_after_deferral` proves readiness at a later representable time, not
success. `localFuture_mono` concerns only the local inequality; neither
the validator nor its providers are assumed monotone. A `Path` or `Book` alone is not
a certificate. `incumbent` includes a permitted active representative.
`greatest` relates `winner s = some t` to membership and permission, one
`SourceTotal t.path W`, and for **every** permitted member with source total
`w`, `w ≤ W` and `w = W → t.rank ≤ other.rank`. `reorder` holds for any
permutation with the same ranks. `stored_total` derives the score rather
than assuming it. `common_cut` and `cut_greatest` use full chronological
original occurrences, not hashes or transaction effects.

`publication` assumes `Managed`, `Branch.Refines p check` and an actual
`published` result. It gives the exact live ticket, greatest path, authorized
incumbent, successful rewind, old and fresh certified extensions of the
same cut, chronological replacement sources, successful `switchM`, fresh
generation and `Matches` (originals plus complete `ConsensusEq`).
`replay` agrees with any direct pure replay from that base. `refused`
retains the original active path, not just its hash. `provenance` lifts
original creators, histories, nullifier and anchor inventories; tree
conclusions require the corresponding initial-root agreements.

The `Id` refinement covers pure validation and staged observations under
fixed SHA-256, BLAKE2b, Sinsemilla and Pedersen interpretations. Staged
success requires exact planning, count and resource bounds and truthful
hash, history and tree exchanges. Runtime reachability and actual IO are
audited and exercised separately. `authorized` additionally requires
`FullSource` for the old history and `SourceResidual` (faithful projection
and actual provider meanings for the precise jobs) on each fresh occurrence.
Receipt association alone does not establish those premises. This source
claim is about the published path, not native certification of every rival.
`source_greatest` covers every eligible rival only with `FullSource` for the
common root and the corresponding residuals for **each** permitted suffix.
`audit_independent` preserves both selection and publication; `selected_supply`
requires actual backing on the resulting path.

Build `historical_branch_probe`, `+Tests.SelectionDependencies`,
`+Tests.SelectionTiming` and `+Tests.Preference` with Lake, the branch providers above, and
`cargo build --offline --locked --release -p zebra-oracle --bin work-zebra-observe`.
Use the same pinned Script authority:

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$OUT/work" historical-work \
  --authority "$SCRIPT_ISSUED" --expected-contract-digest "$CONTRACT"
```

The gate compares genuine configured H279 and H478 sibling sessions to
separate forward-only replays, including all map values, epoch and reserve,
and H483 continuation. It checks H1–477 at 1,795,773,201, defers H478 at
that clock, admits its sibling first, then admits the earlier leaf one
second later at equality and verifies its original sources through replay.
The future cutoff is a supplied refusal control only.
Arbitrary compact vectors and sums above `2^256` are component inputs, not
accepted chains. Faults in isolated Lean modules are challenged by unchanged
proofs, literal expectations and short original-byte actor sessions.

## Seed backing on a retained branch

Send `{"op":"seedAudit","checkpoint":279}` to an initialized branch probe.
The only input is a cut on the **current path**, from zero through its height.
The request consumes a session slot but does not publish a candidate, retire
a generation, or disturb a pending preparation. An invalid cut gives an
observer error. A negative audit never rejects a block.

The reply includes profile and deployment, generation, both tips, chronological
original occurrences and their monetary operands. For each positive height the
loss is total subsidy plus the miner's fees minus the checked complete coinbase
claim and net deferred change. Genesis contributes zero. The observer reads
the retained journal afresh, including after a switch; output size and work
scale with the history and its original bytes. Hashes label the exchange,
not a proof of ancestry.

- `backed` checks the profile's fixed seed against `checkpointLoss` at a
  pre-activation cut. `exact` additionally requires equality. A profile
  without seed parameters has no future obligation.
- `storedBound` concerns issued value plus the **stored** reserve now.
  Conservation is `issued + stored = scheduled + credit − lossTotal`.
  Before activation, zero credit says nothing about readiness.
- `logicalBound` uses the logical reserve instead. At the predecessor it
  includes the seed already; storage credits it once at activation.

`Zcash.Chain.Historical.Seed.SourceTrace.supply` and `audit_supply` consume
the checked prefix and its budget. `switch_audit` transports backing through
a common cut containing the checkpoint or a proved zero-loss suffix starting
at NU6 or later. Cutting earlier otherwise requires a new check. The configured
H279 siblings have losses of 20,001 and 20,000 against the same seed of
20,001; both can be admitted. This is not a public seed justification.

For ZIP 237's inclusive indexing, `modeled_inclusive_schedule` assigns zero
issuance to genesis and the source subsidy to every positive height.
`Trace.modeled_inclusive_conservation` includes the zero opening loss;
`Certificate.modeled_inclusive_supply` bounds the same checked ledger.
`literal_inclusive_schedule_iff` requires the unmodified function to be
zero at H0. A positive slow-start half interval suffices. The configured
zero interval instead gives 1,250,000,000 at H0: through H279 the literal sum
is 178,750,000,000 against modeled issuance of 177,500,000,000. No genesis
reward is installed.

Use the providers and Script inputs above, plus the bundled mined siblings.
The gate checks a positive-value OP_RETURN, the configured H600 reissuance
schedule, and separate research deployments with reissuance at H481 and
at activation (H480). For `coincident-reissuance`, both H480 and H481
pay 17 more zatoshis than the originals. The actor rejects the old H480,
accepts the mined pair, detaches to H479 and reapplies it. Stored reserve
goes from 0 to 19,984 to 19,967; only the activation credits the seed.
Research profiles rebind captured job contexts, not independent network
authorizations.

- `wrong-parent-at-coincidence` uses stored zero instead of the logical seed
  in activation accounting. It reverses acceptance of the two H480 payouts.
- `audit-credit-double-report` (previously `double-seed`) changes only
  `Seed.inspect`: reported credit doubles and both bound flags fail.
- `nu7-seed-double-credit` changes `nsmLogicalParentReserve` itself. On the
  original schedule the actual reserve doubles at H480 and stays doubled
  at H481. The six issued balances and reported credit do not change; the
  resulting conservation error is 20,001 zatoshis.

```sh
(cd lean && lake build +Zcash +Tests.SeedDependencies +Tests.SeedMutationWitness historical_branch_probe)
python3 -B tools/qualification.py --root "$PWD" --output "$OUT/seed" historical-seed-backing \
  --authority "$SCRIPT_ISSUED" --expected-contract-digest "$CONTRACT"
python3 -B tools/script_vm_capsule.py --gate historical-seed-backing export "$OUT/seed" "$OUT/seed.tar.gz"
```

For a review release, use the complete original distribution as `$PRIOR`
and separately export both current capsules. Do not strip binaries or
replace archives with extracted directories. `build` prints the archive pin;
send it separately. The verifier needs a separately installed copy of the
matching `tools/*.py`, Python 3.13 or later, `zstd` and a fresh destination.
It restores upstream regular sources as 0644 or 0755, checks the entire
pinned protocol/ZIP manifest (including modes), and verifies the Zebra
contents and both gates. No program from the evidence archive is executed.
Prior campaign receipts describe their original inputs only.

```sh
python3 -B tools/seed_distribution.py build --seed "$OUT/seed.tar.gz" --branch "$OUT/branch.tar.gz" \
  --upstream "$PRIOR/upstream.tar.zst" --prior "$PRIOR" --records "$OUT/records" --output "$OUT/release.tar"
python3 -B tools/seed_distribution.py verify --archive "$RELEASE" --sha256 "$PIN" --work-dir "$FRESH"
```

Send the actual `release.tar`, not just a receipt or a selection of its
files. For a retained release whose source predates the distribution reader,
install its matching capsule reader separately. Authenticate the packet,
release and reader pins independently before installing anything. From the
root of the full review packet, with `$READER` and `$FRESH` new absolute paths:

```sh
sha256sum -c SHA256SUMS
mkdir "$READER"
tar -xzf delivery/reader.tar.gz -C "$READER"
python3 -B source/tools/seed_distribution.py verify --archive delivery/release.tar \
  --sha256 "$PIN" --capsule-reader "$READER/tools" --work-dir "$FRESH"
```

The revised transport verifies the original reader's complete source inventory
and uses it in a separate process. The restored sources are in `$FRESH/upstream`;
the two complete issued trees, including raw sessions and mutation inputs, are
in `$FRESH/historical-seed-backing` and `$FRESH/historical-branch`. Reconsumption
does not reissue the original executions under the transport's source identity.

## Local Orchard and Ironwood compression

Build `redpallas_history` from `lean/`. With the same initialization and
ordered JSON lines as the RedPallas history actor, select:

```sh
lean/.lake/build/bin/redpallas_history "$SHA_BATCH" "$BLAKE_BATCH" \
  --sinsemilla-history "$INITIALIZE" --note-tree "$NATIVE" < "$REQUESTS"
```

The opt-in route uses the original commitments and checked parent frontiers.
It computes every internal node locally in both the pure and staged finishers.
The trace records those replies; it is not a second source of roots. Complete
native tree receipts must still agree. The native executable is also needed
for other operations, including Sapling compression. `--redpallas-history`
retains the original per-node native route.

`Zcash.Primitives.Sinsemilla` accepts bounded bit vectors for the selected
domains. Invalid calls are errors, not exceptional sums. Only the Merkle
consumer substitutes zero for an undefined hash. `Zcash.Primitives.Sinsemilla.Protocol`
connects these calls to the byte-level Pallas GroupHash definitions.
`Zcash.Chain.Historical.SinsemillaProtocol` gives the local exchange,
prepared-plan bound and certified history cut. The [public client](../examples/public/SinsemillaClient.lean)
selects an installed witness by transaction and Action index, not by searching
for a commitment value. This does not establish hidden note ownership,
external verifier correctness or the ancestry of a supplied snapshot.

Run the external example with
`python3 -B tools/public_consumer.py --target sinsemilla_client`.
The [qualification reader](../tools/sinsemilla/delivery.py) checks issued
comparisons and request histories without running captured binaries.
Empty updates must preserve each pool's frontier, count and root. Repeated
SDK inputs must agree even across pools. The reader also checks the selected
build target, manifest, compiler versions and vector binary architecture
against the recorded commands and identities. These are consistency checks,
not proof that an excluded binary ran. The separate `Representatives.lean`
observations exercise raw Action inputs, not the canonical validator parser.

## Historical adversarial checks

Every PR and push runs `adversarial --tier fast`: all declared curated cases,
the existing proof targets, inventory perturbations, and a small named mutation
set. The case IDs, owners, evidence levels, and roles are part of the selected
requirements contract and visible in `query --graph`. Use `--domain`, `--case`,
or `--mutant` for partial results.

Funding fixtures construct a synthetic Blossom height from the requested
first-halving phase and post-Blossom interval, then report the effective
schedule and subsidy from that consensus. Canopy and NU6 applicability come
from the loaded profile. Contradictory requests return `unsupported-input`
before invoking the tested component.
The synthetic claim, funding-match, and installation probes supply rewards,
single-height funding streams, or a Canopy installation context respectively.
They report those inputs without claiming to validate the original chain.

`verify --suite bounded` also requires the full mutation set, each generated
domain budget, and fresh pinned-source and original-byte evidence from the
configured NU6, NU6.2, and NU6.3 profiles. Native experiments replay the exact
retained Sapling and Orchard authorizations, try the old key on post-NU6.3
V5 Orchard, and try an Orchard-only anchor on Ironwood. The stale funding
cap mutant uses actual Mainnet profile-initialization inputs.
The source-only cutoff mutant makes the independent Lean statement false;
the runtime dispatch mutant only changes a worker response. Standalone
`--tier mandatory` does not replace the bounded gate. `--reference` adds the
paired Zebra pool probe.

The historical nullifier probe checks Sprout and Sapling separately from
Sapling activation; NU5 adds Orchard's namespace, including disabled-spend
actions. On provisioned Linux, build `historical-canopy-reference` using the
pinned source and run the Canopy V4 witness or the coupled regression mutant:

```sh
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference
reference="${CARGO_TARGET_DIR:-crates/offline-native/target}/release/historical-canopy-reference"
python3 -B tools/zpoon.py adversarial --case nullifier-canopy-cross-pool-same-value-separated \
  --nullifier-reference "$reference" --run-dir "$RUN/nullifier-canopy"
python3 -B tools/zpoon.py adversarial --mutant nullifier-merge-sprout-sapling-before-nu5 \
  --nullifier-reference "$reference" --run-dir "$RUN/nullifier-mutant"
```

The same synthetic V4 nullifiers reach Lean and Zebra's `spend_conflicts`.
This does not establish proof, signature, or whole-transaction validity.

`--tier extended` increases the seed-17717 budget from 16 to 256 cases per
domain. Its generated cases exercise signed pool prefixes, reduced funding
multisets, contextual upgrades, linked transparent spends, and receipt schedules.
For a generated discrepancy the signed-prefix and funding shrinkers try at
most eight smaller inputs, preserving the distinguishing stages. An unshrunk
case is still a failure and retains its exact input and generator identity.

To reproduce the native V4 Sapling previous-branch mutation on provisioned
Linux, run a fresh configured NU6 integration followed by the named operator:

```sh
python3 tools/zpoon.py verify --suite integration --profile configured-regtest-nu6 \
  --inputs "$INPUTS" --run-dir /path/to/new-nu6-run
python3 tools/zpoon.py adversarial --mutant native-v4-authorization-previous-branch \
  --nu6-observation /path/to/new-nu6-run/observations.json
```

The operator requires the exact current stage, corpus, job, and reference;
it builds only the edited candidate in a separate Cargo tree. It cannot use
the original one-off experiment as evidence.

After a fresh NU6.3 integration, run the pool-binding experiment on its original
mixed-pool transaction:

```sh
python3 tools/zpoon.py adversarial --mutant native-nu63-ironwood-uses-orchard-anchor \
  --nu63-observation "$RUN/nu63/observations.json"
```

`adversarial.json` separates compiled mutations, proof failures, observed
component verdicts, and genuine evidence controls. Compare levels before
interpreting a result: the Lean worker projections supply native receipts,
the accounting probes pair independently constructed property witnesses, and
only the configured original-byte lane and its bound native mutant execute
genuine native work. V4 component cases check absent projection fields, not
signature authorization. Linked transparent and nullifier sequences use
supplied state and explicitly identify any supplied cryptographic inputs.
The Linux limits sample the child process tree; other platforms report the
wall-clock limits without claiming a resident-memory measurement.
