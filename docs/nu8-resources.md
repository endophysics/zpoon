# Experimental NU8 validation resources

Import `Zcash.Experimental.NU8.Resources` for the pure model and
`Zcash.Runtime.NU8ExecutionWork` for the production collector refinement.
Neither changes block validity, provider deadlines, fork choice or deployment readiness.

## Capacity on the streamed workers

For local source completeness the schedule determines the selected work and
record demand, including reached unsuccessful attempts. The provisioned
vector is fixed before the reached work is priced. The selected chunks,
mode and actual issued prefix bound the typed record and journal bytes; a
successful wire result is not the input to that calculation. The host supplies
capacity coverage, identifier room, actual read/write and append turns,
reference/worker-pool service and, for batching, admitted entropy and a live
funded owner. Supply these only at reached occurrences. Neither a ready-made
positive response trace nor a successful selector frame is a resource bound.
The full local route has no external consensus-verdict jobs. Hybrid PHGR and
comparison providers have different obligations. See the
[original-session client](../examples/downstream/NU8Validator.lean).

`Zcash.Runtime.NU8ReturnedSelection` connects the recorded selector to
publication on the served worker. For the [unified selection](nu8-consumers.md#one-selection-from-genesis-through-activation),
price the original prefix, new suffix, concrete digest and proof work,
private state, owner budget, mandatory attempt spool and output. A local
SHA or BLAKE batch has no external envelope; neither local tree completion
nor local Script execution needs a provider reply. `HistoricalPrepareService.ofLocal`
uses the actual issued backend. The old wire-frame hypotheses below are for
operations that really cross that interface, not in-process calls. The raw
block and individual message limits, memory and output availability remain.

`Zcash.Experimental.NU8.Resources.RouteCapacity` separates original and
encoded input, persistent state and retained source bytes, scratch space,
request and reply extents, authorization records, observation, cancellation,
replay and logical work. Sequential peaks take a maximum; cumulative axes
add. No block-length bound pays for an arbitrary parent table, spent scripts,
branch set or observer. `Covers` is componentwise, not an exchange rate.

Use `Zcash.Runtime.NU8CapacityTransport` for source and provider delivery,
`Zcash.Runtime.NU8RouteCapacity` for replay and selected publication, and
`Zcash.Runtime.NU8CapacityMoney` for conditional monetary readback. The
[NU8Capacity client](../examples/downstream/NU8Capacity.lean) applies
`Selection.reached_source_at` to the recorded modern validator. A selected
Sapling or Action checker consumes the corresponding local occurrence
evidence. The enabled route uses `Selection.reached_batch_source_at` with
the remaining SpendAuth quota and the concrete coefficient owner. A valid
source, the matching deployment, representable original positions, available
providers implementing the indicated requests, affordable storage and the
required owner budget are distinct hypotheses. Selection is among eligible
retained contenders under the existing tie policy. An interruption may retire
an owner without installing a prefix. Spool and output availability are not
consensus predicates. A logical bound is not an allocator or latency guarantee.

`Selection.publish_recorded_source` applies the actual saved-command
and budget checks to an itinerary beginning at the checked predecessor.
It charges nomination, ticket reads, rewind and settlement even with no
new block. The replacement meter charges one historical dispatch and its
source bytes. The selected edge also reserves `HistoricalWork.edge` and the
spool row. `HistoricalWork.startup` composes those local costs over the
retained startup occurrences. The staged SHA and BLAKE schedule counts
calls, bytes, padded blocks and batch storage. Proof and signature statements
come from the original projection; Script events, resolved scripts, recovery
outputs and frontier payloads come from the selected rows. A failed dispatch
is included, not its unvisited suffix. `PublicationDispatch.budget` projects
the replacement tariff on the reached parents, not a second invocation.
Each reached modern worker is priced at its own parent. Budget
the selected native payloads (including owner information), retained typed
evidence, any parallel packet files, and each mandatory spool append.
`Selection.publish_recorded_money` joins publication with the selected
opening laws, then delivers the full report on that same installed result.
`conditional_publication_money` and `audit_publication_money` use the actual
recorded validator return (including its end world), the session's batch
owner and the replay root. `RecordedPrefix` follows the recorded selector
for both earlier checks and publications, including the mandatory append.
It admits a continuation between commands only without new reservations.
`RecordedPrefix.accounted` projects each command's ordered visits onto the
same owner charges. The native authorization client requires native ancestry;
the joint-local client uses the selected local root. Both retain reached
retirement frames and primitive laws, paid entries and cumulative debits.
`RecordedPrefix.spool_then_checked` keeps a post-charge append refusal paid
through a stale submission and fresh check. `conditional_retry` includes the stopped attempt and stale command on that
owner; stale submission visits no worker. Measurement and delivery require a stable snapshot
and the same ordered document fragments. The CLI reports public monetary
coordinates, not opened witnesses. The measured extent pays for the
actual frame sizes.

Startup uses the configured genesis and file owner. Publication starts at
the retained common ancestor, including a cut before activation. Both require fresh
rounds, reference ownership, available calls for any residuals, sufficient configured
quotas, and a working spool and sink. `Transport.local_no_send` and
`Transport.batch_no_send` separate retained typed results from native
packets. Even a nonempty all-local vector needs no native item, request
or reply capacity. Parallel retention uses the selected sends, not the
all-native plan. Deadline confirmation concerns only
the returned worker call. Conditional claims use the reached validation exit
and journal, not an earlier empty lifetime.

| Selected validation mode | Reached producers | Capacity and monetary boundary |
|---|---|---|
| Individual, serial (default) or `--parallel` | `WorkerInputs.delivered` follows the selected Script/PQ, mixed-authorization and recovery producers. Spent scripts come from the resolved parent, not the current block's byte count. | Source VM events and coordinates bound the Script primitive frames. The native tree channels use the checked compression request and its canonical echoed reply. Parallel execution needs isolated backend ownership, dispatch, joins and cleanup for issued tasks. Source VM runs and reached primitive replies determine the samples; quota accounting includes speculative rows. Individual edges contribute no conditional entries. |
| `--spend-batch audit` | `BatchWorkerInputs.delivered` uses the reached serial or pooled Script/recovery producers and the funded wire. Native authorization retains proof and Binding for eligible groups; local Action authorization uses its local proof/Binding and the selected ordered SpendAuth audit. | Uses the same tree and Script guards as individual validation. The owner needs remaining tickets and individual quota; the audit mode at reached native group starts must agree with the selection. Strict edges contribute no conditional entries. Monetary publication needs no bad-event exclusion when its retained cut and eligible contenders are also free of conditional entries. |
| `--spend-batch conditional` | Same reached batch producers and owner, with conditional positives or funded ordered fallback. | Wire admission and remaining owner credit are established before use; spent credits are not restored on failure or rewind. Monetary publication retains the bad-event qualification over the installed and eligible paths. |
| Local/native/comparison choices | Header and recovery follow their selected Lean, native or comparison arms; local Pedersen or Sinsemilla replaces its own tree exchange. Local Sapling uses its original proof rows; RedJubjub compares signatures with native evidence. The CLI RedPallas observer checks the reached comparison gate; an eligible native batch compares Binding only. Complete local Action authorization is an alternative to RedPallas comparison, not a way to skip that comparison. | Local Script ownership needs the same checked event shape but no child for the owned operation; native or comparison arms still require their reached services and agreeing primitive meanings. Unsupported selector combinations are not claimed. |

For a local Action checker, `BatchCollectorSupply.localRealize` derives the
wire result from the original slots, a funded owner and the reached services.
It does not require the caller to supply successful authorization. Native
services apply only to residual slots. A positive conditional group can spend
credit before the local proof or Binding check fails:
`NU8LocalBatch.group_residual_refused` retains the charge even on that error.

`replayTo_historical_complete` follows the startup file loop, including
parsed advances, generation checks, singleton switches, end-of-file and
cleanup. The next line is admitted only at a controller and IO world reached
by this session's earlier reads, attempts and installations. `two_line_startup`
constructs the first two services in that order. `no_substituted_coin` rules
out inserting an output at index zero of a next-block transaction.
`HistoricalPrefixFile.ofSpendable` propagates the actual UTXO inventory
and spendable-output invariant through selected receipt schedules.
`SpendableParent.vmSource` uses that inventory at the next input; local
authorization does not require a separate native execution history. `historical_delivery` uses the recorded historical checker before
activation, including its selected local trees, deadline and priced spool.
The [NU8Capacity client](../examples/downstream/NU8Capacity.lean) composes a
historical edge directly with activation and uses mixed itineraries for
installed monetary publication. Empty tails need no settlement premise:
`RetainedSettlement.matches` derives original-sequence and consensus-image
agreement from registration, the actual rewind and the same source inputs
at each rank. In the historical phase these include the selected receipt
mode, prepared scope and ordered residual receipts. A changed Sprout
frontier is a different source, even at the same bytes and time. A local
Sapling or Action tip need not have native receipts for omitted jobs.
The retained book uses the selected startup replay and journal key
uniqueness. It does not demand a second native history for the same prefix.
`omitted_startup_publication` initializes and publishes at a root with an
omitted job. Modern ranks fix the wire view and identities, header, inventory,
economic balances and reserve, fresh nullifiers and physical shielded events.
They do not fix digest or signing transcripts, issued jobs, trees or cache.
`fresh_v7_recipe` projects a V7 transaction at two different jobs; each actual
issue still needs its own `SourceHistory.Facts`. `SourceStep.determined`
derives tree and cache agreement from the common parent and those events.

Every entered modern tariff carries the actual resolver projection. A
refusal following resolution still reserves the prepared candidate and a
header exchange. Only a failed resolver may use the unresolved allowance;
unvisited suffixes need no preparation. This is a reserve, not measured IO.

The historical path uses the original commitment preflight and selected
receipt policy. `HistoricalPrepare.Inputs.prepare` derives preparation from
wire framing, commitment identities, the deployed policy, cache geometry,
coinbase and block predicates, the ordered per-transaction UTXO and pool
fold, and checked subsidy values. It constructs the canonical jobs on the
same resolved contexts. A candidate UTXO table alone is not a source.
`HistoricalLocalCandidateSource` indexes the finish by the actual produced
and materialized rows. Width is required for the allocated job, not every
natural number. The selected receipt fold, original VM evaluations, local proof equations,
represented note trees and history, header and payout rules, and preflight
limits establish the guarded reference finish.

`HistoricalNormalizationSource.ofProjection` constructs the Sprout schedule
from prepared occurrences and original wire rows, not a successful normalizer
premise. Native keeps the selected rows. Standalone Groth16 or JoinSplit
signatures omit only their own jobs; comparison keeps the native observations
and needs the matching local equations. Signature deployment selects the era
adapter. PHGR is a native slot on compatibility and hybrid routes, and an
original-site equation on the local route. `HistoricalAuthorizeTurns.ofSource` uses that same
inventory at capture and replay. The public `NU8Capacity` consumer fixes
native Sapling, comparison Groth16 and modern signature comparison through
returned publication and monetary readback.

Sapling authorization and Script signing are distinct. Legacy SHA256d,
ZIP 143/243 and hSig demands follow from the admitted transaction and exact
occurrences. V5/V6 Sapling signing also accounts for resolved previous-output
scripts, which can exceed one 16 MiB primitive input. The selected NU8 hash
actor computes the staged exchange directly, including the untagged
JoinSplit batches: no external JSON envelope is constructed for local
hashing. The conservative `modern_script_preimage` upper bound for resolved
scripts is 487,946,340 bytes, not a required allocation on every request.
In the native hash configuration
a wide Sapling frontier uses ordered bounded batches and incremental BLAKE
pieces, not a local fallback. `NativeScriptCapacity` separately uses the
checked parent UTXO history and actual Script VM event. These are source and
transport bounds, not guarantees of provider truth, termination, available
heap, representable coordinates, exclusive capture ownership, spool space,
output delivery or conditional-batch quota and bad-event assumptions.


| Control | Effect on the live route |
|---|---|
| `--frame-bytes`, default 32 MiB | Caller-selected per-command record limit. Stage switches; budget a single encoded record including hex and framing. An undersized frame is operational. |
| 4,096 payload bytes, 16,384 physical reader bytes | Each output fragment is hex encoded with an offset and invocation. The reader limit applies to one envelope, not the logical snapshot. |
| 16 MiB per invocation and 8 MiB diagnostic accumulation | Optional detail only. Inspect omission metadata. Attempt identity, refusal, charges and mandatory authorization evidence are separate. |
| SpendAuth cap 1,024; width 1–16 | Conditional security policy, not transport capacity. A chunk is not an extra coefficient draw. No refund on failure, cancellation or rewind. |
| Native ABI and provider formats | Session/site coordinates must be representable. Each mixed vector count is below 65,536. `SupportedSource.native_of_coordinates` derives V7 counts from checked allocations. For older jobs `Transport.OldCoordinates.of_windows` uses the actual counted component and an enclosing wire window within the original block (at most 2,000,000 bytes). This is a source-coordinate obligation, not a premise about a JSON packet fitting. |
| Historical Script primitive interface | The shared 40 MiB frame counts LF; replies reserve the raw echoed request. Source hash operands are at most 520 bytes, reached programs at most 10,000 bytes, and source-bound verify requests carry the 32-byte digest. The local V5/V6 signing route evaluates the original digest tree without sending its spent-script preimage through this event channel. The separate historical BLAKE route uses ordered byte/count partitioning and streams a large preimage into one personalized hash. Its 16 MiB per-input guard applies to each transported input, not to the total streamed preimage. |
| Native tree primitive interface | The 16 KiB limit covers both directions, including LF, for the full native array limit of sixteen canonical rows. A dependent worker round sends one row; its actual typed frame and echoed node or null fit without a provider-size premise. Finite job/round coordinates and active owner checks still apply; late, truncated and malformed replies are not a successful tree round. |
| Provider deadlines and diagnostics | Time and process availability remain host obligations. Budget the reply echo plus the selected proof or signature result and all retained records. A short reply or a dead provider cannot authorize the next operation. |
| Legacy 64 MiB response / 256 MiB session | Archived single-frame reader only. The streamed reader requires spool space for retained logical bytes, not a session-sized string. |

`tools/nu8_stream_growth.py` reads measured frame peaks and checks the
installed projection. In a retained-prefix run a 1,980,005-byte output was
correctly **skipped** at H603, not stored as a spendable coin. The refused
aggregate input and the healthy staged submission shared one worker. The
largest reached output frame was 8,278 bytes, with a 4,096-byte payload.
The separate supplied-state client reached 2,011,920 bytes of spent-script
preimages in 202 successful signing and Script jobs. A supplied-state report
with twelve 1 MiB scripts delivered 75,568,540 logical bytes with a peak
8,279-byte frame. Neither supplied case establishes accepted ancestry.

In `tools/nu8_local_action_routes.py --role selection-action --session-growth`,
the failed H600–H603 suffix paid tickets 2 and 3. A stale ticket did no new
work. Fresh publication paid tickets 4 and 5, then 203 complete observations
of the installed H603 snapshot returned 269,050,922 logical bytes including
LF (peak physical frame 8,280 bytes). This crosses the former **cumulative**
256 MiB limit, not a single-frame limit. Independently, the supplied-parent
V5 signing control reached a 16,792,562-byte preimage in a 69,248-byte
transaction and rejected a different parent vector on replay.

The provider caller also sent and checked 520 ordered records (33,818,610
request bytes and 33,824,850 reply bytes). Its reached request and reply
record peaks were 65,036 and 65,048 bytes. This is a transport fixture,
not another accepted block. The ordinary and speculative collectors have
different live sets: budget retained parallel replies cumulatively, including
work already dispatched when an earlier occurrence fails.
The serial native batch holds request descriptors, then retains all
associated replies through its completion barrier. `packets_inventory`
counts those records and bounds their canonical bytes including line
terminators. The barrier precedes any coefficient attempt.

See the [stream and publication contract](nu8-consumers.md#streamed-worker-reports).

## Opt-in SpendAuth budget

`nu8_acceptance` and `nu8_selection` use the [same limits](nu8-consumers.md#opt-in-ironwood-spendauth-batching).
One ticket covers one chunk, not one block. Up to 16 coefficients of 16 bytes
are requested per chunk. The cap of 1,024 includes failed attempts, competing
branches and discarded suffixes. It is not a limit on all worker memory or
on the number of blocks a process may validate. Width and quota are distinct:
width 1, quota 1 can fund the first negative singleton, but a second negative
must refuse operationally, even after an individual rejection. No prefix is
published. Count fresh sessions separately in a lifetime bound.

## Earlier single-frame measurements and component proofs

The tables and reproduction steps below describe the earlier measured
program and its fixed-budget models. They are retained for interpreting
archived evidence, **not** as limits or timings for the streamed workers.
In particular the former generated-C process probes are tied to the
original worker binaries. Use the live high-water records above for the
new transport.

**The local work bound is not a universal capacity guarantee.** The collector
proof starts at a reached demand and follows the actual IO calls. It does not
assume a pass roster. A valid block can still be too expensive to report again
in one session. An observer stop is not a consensus verdict.

| Claim | What is established | Boundary |
|---|---|---|
| Counted execution | `NU8ExecutionWork.attempt_bound` and `replacement_bound` give the unchanged result, the prior reservation inequality and **existence** of a bounded local run. Includes preparation errors, a refused or interrupted driver, failed checks and the failed final private edge. | `Linked` identifies the `Id` observation with the actual collector at its initial IO token, plus build identity and primitive reply association. No assumed local trace, successful verdict or resource bound. |
| Reservations | Keep `Attempt`'s inventory, bulk-copy, comparison, root and publication tariffs distinct. The local bounds instead use reached owners and source schedules. | A selected old digest tree is charged in full on interruption. No claim about every decoder operation, intermediate buffer, allocation, or peak live memory. |
| Local capacities | `NU8ResourceTransport.sufficient` constructs canonical source witnesses, derives four guard deliveries under `Selected`, and yields the same prescribed state and bounded logical walks. | Printable, escape-free source schemas; not every valid block or chain state. Child replies, publication, diagnostic buffers and deadlines remain separate. |
| Measured only | 14 acceptance/selection launches and 16 ancestry launches; check session identity before normalization, and serial wall intervals through shutdown for paired runs. | Recorded identity detects reuse, not fabrication. CPU and internal stages overlap the measured wall interval. |
| Trust and unexecuted gates | Demand-local provider availability and primitive meanings; Lean kernel, compiler, host, supervisor and linked native libraries. | No public-mainnet replay, exhaustive density search, physical memory theorem, fresh mining or new component campaign. |

### Proved

`Resources.Attempt.attempt_bound d` gives both equality to `Acceptance.validateM`
over `Id` and a pointwise inequality on `spent`, for success *or* failure.
`d` fixes digest dispatch, agreement of any successful economic projection
with the supplied source rows, alignment of returned collections (including
false trials and failed prefixes) and tree reply semantics. `source_projection`
discharges the conditional projection from `PreparedSource`; no eventual
success, final cost, full shielded plan or receipt count is a premise. The
budget uses the actual partial policy and source interpretation, not a cheap
length-only decoder. On collector error it reserves the full inventory, not
an invented successful dispatch count. `Attempt.erases`, `ResolutionRoute`,
`TreeRoute` and `HistoryRoute` connect the metering to the maintained owners.

`Resources.Replacement.replacement_bound` erases to `Selection.publishM`.
`Host` connects each modern validation to the attempt meter. `Sources` and
`Evolves` relate the selected original suffix to the rebased controller, then
to each successful private installation. No assumption that the last or the
next edge succeeds. Stale nominations, failed unwind, retirement and publication
are covered without replacing the existing atomicity proof.

`NU8ExecutionWork` adds a second vector without changing those results or
hypotheses. `preparation` follows admission and `Economics.plan` before
`PreparationWork.run`'s policy stages. `demand` uses the actual opening
result. `LinkedSuffix` requests the collector observation only at reached
modern or activation demands, indexed by session and the rebased scope.
A failed rewind or stale ticket enters no validator; a failed check counts
that edge's reached prefix and does not request the next observation.
The proof is for the `Id` validator and selector with those observations,
not a simulation of OS processes, arbitrary `Backend IO` code or the complete
session supervisor.

- **Preflight.** `PreflightWork.bound` preserves `Policy.preflight`.
  The raw-size guard precedes the decoder. Count a decoder entry even on
  malformed input, then format, preparation, projection and admission
  callbacks through the first failure and successful `mapM` elements.
  Each list total is at most four times the count budget. `payload_eq`
  identifies old admission and unlocking bytes with the reached `SourceWalk`
  payloads. Sigop instruction-decoder entries include a malformed last step.
  `PreflightSchedule` counts V7 decode and old admission entries, and literal
  fragments and bytes in constructed plans **before** the fit decision.
  Rejection of an old identity prevents construction of its authorization
  tree. The budget permits both. These are logical occurrences, not primitive
  calls. `Block.prepare` constructs plans and checks fit; transaction root
  evaluation in `Block.Staged.build` is gated on successful preflight and
  parent context. Failed preflight therefore has no such evaluation, not
  zero source work. Work internal to a failed decoder, unrelated callback
  arithmetic and every individual fit-test node are not priced here.
- **Resolution and signing.** `BlockRoots.build_prefix` uses the whole
  projected plan as the transaction-root ceiling. `FrameRoots` accounts
  separately for resolver inspection and coin-walk rereads of the original
  occurrences. V7 uses the attempted input journal, old direct identity uses
  child-first evaluation, and each entered old staged tree reserves its full
  schedule. `LookupWork` measures key width per visited comparator in parent
  duplicate tests, the two identity guards and spends; it does not count
  balancing or update traversals. `SigningWork` follows `Coins.sign` through
  the first error. A failed fit still counts constructed literals. A successful
  cached signing counts only the new trace tail, with both operands of each
  signing-root concatenation. `JobSlices` bounds eager V7 legacy/PQ unlock
  extraction at each enabled driver or scan by the original backing per site.
  These projections do not cover every copy of a source or old script.
- **Production collection.** `NU8DriverWork.collect_erases` and `post_erases`
  recover the maintained collector and its authorization continuation. IO
  binds thread the returned value and world, including thrown exceptions and
  the failure slot. `NU8ScriptDrive`, `NU8LegacyWork`, `NU8PQDrive` and
  `NU8PQWork` count VM advances, event slots and attempted dispatches,
  including the final unanswered request. An old pending verify includes its
  signing tree. PQ parse failure has no VM advances; a diagnosed failure also
  charges the replay and diagnostic loop. `NU8LegacyRetention` and
  `NU8PQRetention` count each tested record, including the first refusal,
  records actually retained and their event slots even if later discarded.
  These are not encoded byte sizes. The primitive premise constrains only
  successful historical hash/verify response association and hash width.
- **Replay.** `NU8DriverReplies.post_bound` derives replayable records from
  the collectors. `ReplayWork` follows the legacy, PQ and old scan guards,
  including semantic errors, and the reached old signing-message checker.
  A replay event is not a new provider call. The collection pre-check and
  final authorization are separate sites: each has ceiling one even for
  empty jobs, and final authorization is entered **exactly** once on a
  successful collection and zero times otherwise. `LocalRoute` remains the
  abstract trace interface, not the premise of the production bound.

Let `B` be backing bytes, `U` parent coins, `T` transactions, `I/O` inputs
and outputs per transaction. `S = Attempt.stateSize` includes scripts, retained
headers and prefix, frontier and MMR geometry, anchors, nullifiers, chain-work
bits and founder, stream, recipient and disbursement tables. `N` is the
coin/identity budget below. These are separate axes, not summable times.

| Scope and domain | Unit | Source ceiling | Runtime limit | Observation | Owner | Conditions and residual |
|---|---|---|---|---|---|---|
| Whole-route: attempt, coin and identity | walk operations | `4U + 3T + Σ(2I + O)` on resolved prefix | no operation counter | 1,285 parents, 10,001 creations in growth attempt | `ResolutionRoute`, `WalkCoins`, `WalkIdentity`, `WalkConsume` | Logical lookup, collision and update paths; not balanced-tree instructions |
| Whole-route: attempt, scans and copies | reserved bit visits; bytes | `N(S+B)(288+workBits+log₂(job)+log₂(receipt))`; `64B²+(S+B)(N+1)` | no such fuel | 120,046 extracts / 167,885 returned bytes at growth admission | `Opening`, `Vector`, `nu8_resource_schedule.fields` | Tariff, not a refinement of all indexing, materialization, key comparison, arithmetic or allocation |
| Whole-route: ordered pools | probes | anchors + twice new nullifier sites, stopping on failure | no fuel | two anchor and three nullifier visits on large H603 | `WalkInventory`, `Attempt.probes` | Ordered source, no constant-time map assumption |
| Whole-route: trees and history | tree sites; MMR hash calls | `32(3+sapling)+32(5+orchard+ironwood)`; `3·parentPeaks+1` | no single site cap | empty 160/288; two Ironwood leaves 195/352 then 193/352; four leaves 227/416 | `TreeRoute.source_bound`, `HistoryRoute.bound` | Truthful associated replies; site count includes local empty/import work, not just child RPCs |
| Whole-route: transparent replay | event visits | collection/check ≤ `2·old + 2·legacy + 4·PQ`, authorization adds one inventory | per-VM and transcript guards, not one joint cap | 120 PQ advances on success, 160 on late failure; 20 verifies each | `Attempt.collectionBudget`, `OldScript`, `Legacy`, `PQ`, `vm_schedule` | VM advances, event entries, nested primitives and wrapper dispatch are different units |
| Component: old signing | calls, input bytes, BLAKE blocks | sum of per-job source schedules over trial budgets, up to three visits | workspace and batches below | 46 / 2,568 / 52 in one construction pass | `OldDigest.sourceBudget`, `nu8_resource_old` | Includes candidate failures. Two further model passes on good, one on bad, not extra child processes |
| Whole-route: replacement | path comparisons, ticket elements, handles, cleanup, publications, attempt vectors | `2ΣpathLengths + tips + 2·activeLength`; key lengths; active length; suffix length + 1; one observation; sum by evolving parent | selected path policy and individual guards | failed third edge after parents of 1,282 → 1,284 → 1,285 entries | `Nomination.sound`, `Replacement.ceiling` | Historical validator charged by calls and source bytes, not its internals. Publication is an event, not free serialization |
| Measurement-only: accepted cold ancestry | replay + startup wall seconds | no latency theorem | observed completion, unchanged deadlines | H100 2.87–3.97; H300 9.03–9.39; H480 16.31–16.46; H599 20.33–21.34 | `nu8_resource_growth.readback` | Two standard plus two probed at each cut; figures standard only, OS cache uncontrolled |

The local vector is a staged logical envelope. Its ceilings may require
decoding, projecting transactions, resolving source rows or evaluating a
guard; they are not a constant-time allocation precheck. Do not add these
units to the older reservations or treat the original zero `rootReservation`
on preflight failure as a zero-cost result. Cold historical internals,
provider implementations, compiled list traversal, bigint code, GC, peak
RSS and IO scheduling are outside the bound.

### Representation subset

For a compact value use `E = fixed + 2·hexBytes + 6·otherTextBytes +
decimalWidths`. Count quotes, keys, literal tokens, commas, colons and
delimiters, including empty arrays. Add one LF per line, not per retained item.
Use the maximum for independent frames and the sum for a shared budget; charge
each echo, source span, previous coin and repeated backing buffer in its own
job. For post-render guards include the **first refused item** in constructed
work. `nu8_resource_frames` independently checks concrete exchanges.

The Lean selector is more specific. `project` constructs the unencoded
mixed schema and largest checked vector from each original job, before any
capacity test. The retention selectors use ordered source Script executions,
including event data, not a count of signatures or a block-size guess. This
requires constructing the typed schemas (including each hex expansion);
it is not a preallocation bound. `NU8Compact.width` walks them to depth 128,
charges the actual decimal formatter, quotes, delimiters and key widths,
and allows one spare comma per nonempty container. Printable ASCII without
escapes uses the fast path; other strings and keys use the actual JSON
string encoder for both quoting and width. A deeper record falls back to
the standard renderer. There is no universal canonical-equivalence theorem
for `Json.compress`.

`Selected.mono` allows larger vector, request and retention capacities with
the same jobs and provider behavior. `deliver` covers `NU8Framing.pack`
and all prefixes of the three `retain` accumulators. The `Available.collect`
contract only demands delivery **after** these local guards are discharged.
It still requires truthful available services and all other operational
conditions. The Lean witness checked 13 batches from accepted commands
against the reference printer at exact capacity and one byte short. Examples
(actual / selected bytes): old 4,874 / 4,884; V7 legacy 1,952 / 1,958;
PQ20 632,351 / 632,373; two mixed requests 65,777 / 65,798 including LF.
These are schema witnesses from the measured runs, not machine-checked
source-admission derivations for the raw blocks.

The following measurements and limits describe the **archived single-frame
workers**, not today's streamed defaults. See [live controls](#capacity-on-the-streamed-workers)
for current behavior.

| Scope and interface | Unit | Required capacity | Runtime limit | Maximum observed or reconstructed | Owner | Conditions and residual |
|---|---|---|---|---|---|---|
| Component: native header | LF bytes | `E+1` each way | 64 MiB out | 3,009 / 3,034 | `headerRequest/Response` | Exact header, associated native-mode or comparison answer; zero for local-only |
| Component: old/V7 Script | LF bytes | batch `E+1`; ≤1,024 requests | 40 MiB less 256 KiB in, 40 MiB out | 1,065 / 1,092; old local signing 2,486 per batch | `ScriptBackend`, `signing_frames` | Local signing widths reconstructed by ready frontier; each message ≤16 MiB and batch payload ≤(40 MiB−512 KiB)/2; 64-bit coordinates |
| Component: retained Script | bytes without LF | sum of encoded event arrays or job records per family | 16 MiB each | old 4,887; V7 legacy 1,952; PQ 632,404 | `attempt_frames`, `aggregate` | Per attempt, not a session-wide logger budget |
| Component: native PQ | LF bytes | each binding includes `2B` for the whole backing, selected coin, span, key, signature and echo | 32 MiB each direction | 336,948 / 336,977 per call | `pq_exchanges` | Ordered full diagnostic bytes checked; local verify does not spawn this provider |
| Component: mixed proof jobs | LF bytes | sum `E+1` by direction; price all job values before guard | 32/64 MiB; each vector <65,536 | 65,777 / 86,400; independent envelopes 68,442 / 91,980 | `NU8ResourceTransport.deliver`, `attempt_frames` | External answer association and extent; not maximal action density |
| Component: recovery and tree | LF bytes | `E+1` per exchange, including singleton arrays for trees | 64 MiB each recovery direction; 16 KiB tree | 3,426 / 18,236; 647 / 735 | `attempt_frames`, `trees` | Associated primitive behavior, no deadline conclusion |
| Measurement-only: command, publication and logs | bytes | body excludes LF; count LF in each response and session sum | 32 MiB in, 64 MiB reply, 256 MiB stdout, 16 MiB stderr | growth reply 12,634,708; selection stdout 69,944,431; interrupted diagnostics 16,848,665 | `bonsai_session`, `nu8_resource_closure.over_cap` | Observer can stop independently of consensus; no verdict inferred for interrupted command |
| Supplied-state: observation | array bytes | `1 + 262144·257` before enclosing response | 64 MiB frame | 67,371,009 | `supplied_state_volume` | Width witness only, no claim of ancestry |

## Component proof

`Resources.sufficient` applies `SourceHistory.Facts.admitted` and
`Acceptance.scoped_complete`, giving the canonical construction and the same
prescribed progress for both validator paths for every realizing `Backend Id`
with the specified build. The operational subset is explicit:

With `--local-equihash`, a reached header decision has no external header
request or response. The retained `localEquihash` observation is part of the
ordinary worker report, not a provider frame. It includes the selected profile
and executed indices, bits, leaf hashes, BLAKE compressions, XOR bits,
duplicate comparisons, and order comparisons. The existing profile bounds
reserve up to 512 leaves for `(200,9)` or 32 for `(48,5)`. Leaves hash 144
bytes (original 140 bytes and the specified counter), using 50- or 60-byte
BLAKE output respectively. Failed subtrees can stop before visiting all the
leaves. Strict comparison additionally pays the native transport cost.
These bounds are not elapsed-time, physical-memory, or cancellation claims.

- `Domain` requires a configured in-window deployment, exact header window and
  parent history, bounded receipt time, original policy and wire relations,
  ordered old/V7 projections, hash meanings, header and commitment relations,
  distinct identity, typed spend, economic, coinbase, payout, fresh-effect and
  checked-cache obligations. `ResolutionCost.Read` and `Signing` use the
  original intervals, selected coins and eligible signing sites.
- Digest workspace for each plan must fit 2,000,000 bytes. Reserve all literals
  plus 32 bytes per child link recursively, sum old-tree child reserves, take
  maxima over roots and items, and include `129 + suffix length` per signing
  use. This conservative simultaneous reserve is **not** a consensus rule.
  The block cap alone does not establish it, especially with large spent scripts.
- Economic preparation uses exact integer V7 map sums and physical turnover.
  There is no extra aggregate release/deposit limit. The transaction wire
  is unchanged. For `n` contributing operands of magnitude at most `M`,
  allow magnitude `n*M`, plus sign where signed. In worker diagnostics
  `TypedCoinReport` emits decimal strings for physical `flows`, `grossIn`
  and `grossOut`: budget up to `digits(n*M)` for **each** nonnegative sum
  (one digit for zero), counting all contributing pools for gross totals.
  Five transparent operands of `M = 2100000000000000` per side need 17
  digits instead of 16 for four totals even at zero net. `Attempts.record`
  measures the actual optional document; if it exceeds the remaining budget
  the attempt summary carries `diagnosticsOmitted: limit`. A spool failure
  still requires the separate delivery conditions. This is not a compiled
  memory bound or a new capacity run.
- Source replies (including existing source authorization and resource rules),
  configuration, activation, generation below 2^64, prior fidelity, initial
  tree agreements and local-time eligibility remain premises. Realization
  includes available, associated answers. No premise says the validator,
  preflight or a measured trace succeeded. No theorem guarantees a reply,
  bounded native latency, compiled heap usage or absence of OS exhaustion.

For original extent `B` and interpreted items `I`, `Capacity.select` chooses
`(B / 10, max B (arena I))` with floor division. `Domain.selected` derives
coverage by the maintained `(2000000, 2000000)` scope, not a new command-line
knob. `Frame.monotone` preserves the flight under larger budgets with the
transport condition fixed. The counted loops distinguish impossible counts and
truncated fields from genuine capacity refusals, for prefix and exact readers.
The selector consumes a coherent source interpretation, not a worker summary;
it is not a cheap replacement for decoding.

## Counts versus implementation

`--local-script-hashes`, `--local-ecdsa` and `--local-script` change
who answers the pending VM event. Event counts include attempts and
locally answered trials; they are not counts of native requests.
`Zcash.Runtime.NU8ScriptReadbackWork.source_bound` bounds the additional
selected readback by the old and legacy event budgets on aligned work.
A mismatch can stop that pass early. This is a count of primitive
evaluations, not a time bound or a new consensus limit.

`Resources.select` keeps sizes and work as separate coordinates. These are
per occurrence or interpreted pass unless noted. Maxima below are observations,
not universal bounds. The expired 28-command lane reaches 33 attempts, including
15 rejections, with H600 activation through H604, competing siblings, one
failed switch after a successful private edge, retries and a five-edge replay.
The largest accepted block in that earlier lane is 18,721 bytes; the genuine **20,000 sigop**
block is 2,570 bytes. Its 20,001 neighbor stops at sigops before header dispatch.

| Domain and proved unit | Selector or capability | Observed work / issue |
| --- | --- | --- |
| Ordered block and V7 maps | `T ≤ B/10`; delta entries need ≥10 bytes, effect/auth entries ≥3, lengths must fit the remaining interval | H601: 4 transaction reads, 8 frame reads. Across attempts: up to 393 source extracts, 245,905 returned bytes; not an allocation measurement. |
| Hash work | Sum ordered message lengths; SHA blocks per call `⌊(m+72)/64⌋`, BLAKE `max(1,⌈m/w⌉)` with `w=64` or `128`. Double SHA has a separate 32-byte call. Checked exchanges include the failing batch. | H601: 9 SHA calls / 12,982 bytes / 209 blocks; 167 BLAKE2b-256 calls / 34,223 bytes / 391 blocks. 47 V7 child edges including four per signing suffix. |
| Transparent jobs | Legacy ≤40 events per byte of unlock, lock and up to 10,000 redeem bytes; search ≤2 events per key. PQ ≤10,000 events/job and ≤`min(B/7812,20J)` verifies for `J` disjoint jobs, including stopped runs. | Bad H601: one hash, candidate and false verify; collection and replay visit that candidate twice. H602 pays 7,858 distinct script bytes for one verify. No primitive for skipped operations. |
| Bonsai, one supplied signature | ≤650 BLAKE2s calls / 73,020 bytes / 1,300 blocks; ≤6 BLAKE2b-512 / `4306+m+c` / `35+⌈(62+m+c)/128⌉` for message/context lengths `m,c` | Local planned stage at `32,6` reaches both ceilings (4,344 long bytes, 36 blocks). Failed first counter: `199/24654/398` and `3/714/6`. No signer search. Do not add a separate opaque verify cost to its internal hashes. |
| Shielded and recovery | Sapling `S+O` proofs and `S+1` signatures; each active action pool one aggregate and `A+1` signatures, including dummy records. Recovery ≤12 sites/action; five local messages total 491 bytes excluding personalization. | H603 V7: 4 proofs and 5 signatures. H602: 2 recovery actions, 982 local message bytes per complete replay. Failed authorization may still collect all jobs. |
| State and history | `2U+2I+O` coin-map slots for the load/consume/install passes, plus anchor queries, twice new nullifiers and 3 registrations. Checked peak reads ≤layout length; next MMR plan ≤`2P+1` hash requests, `P=0` on reset. | H601: 1,282 parent visits, 3 spends, 5 creations. Up to 1,287 parent visits; H600 imports four peaks and writes one. These are traversal counts, not constant-time map or state copies. |
| Depth-32 tree plans | Per pool ≤`32(3+L)` compressions for `L` leaves, including carries; empty next roots can be skipped. Shared action empty roots paid once physically. | No update: 160 calls. H601: 195/352, H602: 193/352, H603: 227/416. Channel byte counters cover both trees; `treeExchanges` is the action wrapper only. |
| Publication | At most `K` handle visits and `N` checks for the original replacement, input bytes ≤sum of submitted lengths, private installs and cleanup ≤`N`. Selection derives replay capacity from the actual replacement. | 0 edges blocks a one-edge publication; 1 permits it. Two private checks before the three-edge retry; failed path did not publish. The separate 76-command session includes stale tickets and detached/rebuilt histories. |

`sign_unshared` proves equality to the previous expression on all inputs,
including errors. With the same sources and local backend, H601 admission
changed from 4 to 2 spent-vector constructions, 4 to 2 plans and 10 to 5 suffix
builds; H602 from 4/4/8 to 2/2/4. Both retain two cached signing executions.
The reuse key is the same occurrence, view, ordered spent coins, branch and
selected sites inside one call, never just a TxID. No timing speedup is inferred.

## SpendAuth publication budgets

`--spend-batch conditional CAP WIDTH QUOTA` and the `audit` variant add
an explicit session budget, not a throughput guarantee. Each eligible
post-NU6.3 Ironwood V7 group is bound to the prepared candidate, including
the ordered sites and their distinct messages. The conditional route can
save the individual calls on a positive aggregate. Audit and negative
fallback still need individual work. Before entering an audit group, the
owner requires remaining `CAP` for every chunk and `QUOTA` for every member.
A failed preflight consumes neither. Conditional groups instead reserve as
they go; a later refusal does not undo earlier charges. Neither route removes proof, Binding,
other authorization, economic, tree, recovery or header checks.

A reservation stays charged across failed candidates, retirement, rollback
and retry. Switching modes does not upgrade the assurance of a retained
edge. For the selected experiment the per-session upper bound is
`min(1, CAP × (2^-128 + δ + μtransport))`. Sum the applicable caps across
sessions, capped at one; a process restart does not reset a lifetime claim.
This assumes conditional coupling given the full past, faithful transport,
a live owner and the compiled implementation. It is not a claim about OS
entropy quality, network-wide selection, durable commits or concurrent
linearizability.

## Operational accounting

The historical start has 1,281 UTXOs, 113 header-work entries, a 600-element
prefix, 17-bit accumulated work, 113/16/7 Sapling, Orchard and Ironwood anchors,
48 founders, seven streams (30/30/30/3/1/20/1 recipients; 40 instead of 20
in the funded deployment) and ten disbursements. Price linear scans by entries
visited, repeated list indexing by the sum of indices, tree-map work by nodes
visited times key comparison cost, and persistent updates by paths rebuilt.
Charge arithmetic by operand bits (linear scans for add/compare, products and
reductions separately), not one unit per arbitrary-precision operation. No
machine-instruction bound is asserted. `materialized_bound` charges `B` per
extract; `append_bound` charges the message reserve per concatenation. Repeated
appends can be quadratic. A replay sums per-parent work, including cold origin,
retained paths and failed prefixes; persistent sharing does not remove JSON copies.

Hex costs two characters per byte plus JSON scaffolding, decimal fields and LF.
The reader checks actual serialized requests, replies and complete output sizes.
In the archived campaign mixed shielded demand peaked at 65,767 in /
86,391 out against 32/64 MiB, with fewer than 65,536 items per checked
vector. PQ observation retention was 16 MiB; native bindings repeat source
data. The old harness limited one LF reply to 64 MiB and a session to
256 MiB stdout / 16 MiB stderr. Largest mixed reply:
6,872,361 bytes. **Supplied serialization witness only:** replacing the first
H599 typed entry's 64-digit hash with distinct fixed-width values for 262,144
entries already costs 67,371,009 array bytes, before the enclosing state. This
exceeds the harness frame. It is not a reachable-history claim or a rejection by
consensus. Size admission, provider response limits and availability are separate.

## Reproduction and review

From the repository root, use fresh directories. Build `nu8_acceptance` and
`nu8_selection` in `lean/`; `python3 -B tools/nu8_resource_audit.py OUT` checks
the exact downstream theorem application, private runtime paths, substitutions
and the axiom allowlist. `tools/nu8_resource_instrument.py OUT` recompiles only
the selected generated C with the Lake trace commands into separate workers.
It counts operations without changing receipts or provider choices. The proof
is about the Lean algorithms, not equivalence of a compiler transformation.

Use `python3 -B tools/nu8_resource_campaign.py INPUTS PROVIDERS RUN --probe OUT
--mode native --origin expired --samples 2 --concurrency DESCRIPTION
--release-shielded` with the supplied original layout and identified providers.
Repeat with `local`, or origins `selection`, `funded`, `signing`. Read via
`tools/nu8_resource_readback.py RUN INPUTS OUT/sites.json REPORT --controls`
(controls on limits, expired regression and selection). The reader challenges lost/doubled visits,
failed trials, overlapping intervals, dropped stages, wrong input/pool, stale
signing, omitted output and candidate-selected capacity.

Use `python3 -B tools/nu8_resource_closure.py read SCOPE FRESH ARCHIVE --manifest SHA256`
for `limits`, `history` and `checks`. The earlier capsules use
`tools/nu8_resource_review.py` with the same arguments. These readers check
retained observations, not a fresh kernel or native run. See the delivery
index for exact identities and commands.
