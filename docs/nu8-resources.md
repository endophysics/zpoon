# Experimental NU8 validation resources

Import `Zcash.Experimental.NU8.Resources` explicitly. This package does not
change block validity, provider deadlines, fork choice or deployment readiness.

## Capacity decision for the maintained routes

The whole-route theorems below constrain **logical charges**, not all physical
operations. Keep unconditional resource sufficiency open. In particular a
successful block can be too expensive to **report** again in the same session.
There is no reason to interpret a full diagnostic buffer as an invalid block.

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
| Measurement-only: accepted cold ancestry | replay + startup wall seconds | no latency theorem | observed completion, unchanged deadlines | H100 3.13–3.14; H300 9.81–9.84; H480 16.29–16.37; H599 21.04–21.77 | `nu8_resource_growth.readback` | Two standard plus two probed at each cut; figures standard only, OS cache uncontrolled |

The old identity and authorization root reservations are selected after
preflight, and later signing reserves after preparation. They are **not** a
bound on every instruction or partially computed hash inside a failed
preflight. The VM, copying and observation reservations do not by themselves
bound compiled list traversal, tree balancing, bigint code, GC, peak RSS,
or all early malformed-input paths. Cold historical internals, provider
implementations and IO scheduling are not covered by the composed theorem.

### Representation subset

For a compact value use `E = fixed + 2·hexBytes + 6·otherTextBytes +
decimalWidths`. Count quotes, keys, literal tokens, commas, colons and
delimiters, including empty arrays. Add one LF per line, not per retained item.
Use the maximum for independent frames and the sum for a shared budget; charge
each echo, source span, previous coin and repeated backing buffer in its own
job. For post-render guards include the **first refused item** in constructed
work. `Transport.completed_result_mono` preserves completed encoding under an
increase with the same inputs and behavior. `NU8ResourceTransport` connects
the mixed envelope and retention guards; `nu8_resource_frames` reconstructs
local widths and compares emitted frames. This is not a universal proof of
`Json.compress`, nor of external response size, availability or timeliness.

| Scope and interface | Unit | Required capacity | Runtime limit | Maximum observed or reconstructed | Owner | Conditions and residual |
|---|---|---|---|---|---|---|
| Component: header | LF bytes | `E+1` each way | 64 MiB out | 3,009 / 3,034 | `headerRequest/Response` | Fixed header, associated provider answer |
| Component: old/V7 Script | LF bytes | batch `E+1`; ≤1,024 requests | 40 MiB less 256 KiB in, 40 MiB out | 1,065 / 1,092; old local signing 2,486 per batch | `ScriptBackend`, `signing_frames` | Local signing widths reconstructed by ready frontier; each message ≤16 MiB and batch payload ≤(40 MiB−512 KiB)/2; 64-bit coordinates |
| Component: retained Script | bytes without LF | sum of encoded event arrays or job records per family | 16 MiB each | old 4,887; V7 legacy 1,952; PQ 632,404 | `attempt_frames`, `aggregate` | Per attempt, not a session-wide logger budget |
| Component: native PQ | LF bytes | each binding includes `2B` for the whole backing, selected coin, span, key, signature and echo | 32 MiB each direction | 336,948 / 336,977 per call | `pq_exchanges` | Ordered full diagnostic bytes checked; local verify does not spawn this provider |
| Component: mixed proof jobs | LF bytes | sum `E+1` by direction; price all job values before guard | 32/64 MiB; each vector <65,536 | 65,777 / 86,400; source envelopes 68,442 / 91,980 | `mixed_extent_capacity`, `attempt_frames` | External answer association and extent; not maximal action density |
| Component: recovery and tree | LF bytes | `E+1` per exchange, including singleton arrays for trees | 64 MiB each recovery direction; 16 KiB tree | 3,426 / 18,236; 647 / 735 | `attempt_frames`, `trees` | Associated primitive behavior, no deadline conclusion |
| Measurement-only: command, publication and logs | bytes | body excludes LF; count LF in each response and session sum | 32 MiB in, 64 MiB reply, 256 MiB stdout, 16 MiB stderr | growth reply 12,634,708; selection stdout 69,944,431; interrupted diagnostics 16,848,665 | `bonsai_session`, `nu8_resource_closure.over_cap` | Observer can stop independently of consensus; no verdict inferred for interrupted command |
| Supplied-state: observation | array bytes | `1 + 262144·257` before enclosing response | 64 MiB frame | 67,371,009 | `supplied_state_volume` | Width witness only, no claim of ancestry |

## Component proof

`Resources.sufficient` applies `SourceHistory.Facts.admitted` and
`Acceptance.scoped_complete`, giving the canonical construction and the same
prescribed progress for both validator paths for every realizing `Backend Id`
with the specified build. The operational subset is explicit:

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
Mixed shielded demand peaked at 65,767 in / 86,391 out against 32/64 MiB,
with fewer than 65,536 items per checked vector. PQ observation retention is
16 MiB; native bindings repeat source data. The harness limits one LF reply to
64 MiB and a session to 256 MiB stdout / 16 MiB stderr. Largest mixed reply:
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
(controls on native expired only). The reader challenges lost/doubled visits,
failed trials, overlapping intervals, dropped stages, wrong input/pool, stale
signing, omitted output and candidate-selected capacity.

Use `python3 -B tools/nu8_resource_closure.py read SCOPE FRESH ARCHIVE --manifest SHA256`
for `limits`, `history` and `checks`. The earlier capsules use
`tools/nu8_resource_review.py` with the same arguments. These readers check
retained observations, not a fresh kernel or native run. See the delivery
index for exact identities and commands.
