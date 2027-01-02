# Consensus architecture and contributor workflow

## Ownership and trust

`Types` owns the 256-bit identity and 32-bit output index. Display hex is
most-significant-byte first; uint256 wire encoding is little-endian. Invalid
lengths and syntax are rejected before conversion. `Encoding` owns canonical
field parsers; signed raw amounts can represent values that validation rejects.

`Network` describes genesis, parameters and schedule; `Upgrades` picks
policies and activation effects. Header, Transaction, Pools, Accounting, and
Commitments own the constituent rules. Validation composes their preparation
and completion; Chain owns reachability or an explicit imported parent
contract. Runtime owns worker transport and process entry points. The
elaborated import graph forbids transport in pure modules and executable
validators under `Zcash.Spec`, conventional specifications, and the actual
elaborated owner of every registered specification and operation definition.
Independent admission, completion, invariants, and source ancestry are public;
execution reachability and connecting theorems remain above that API.
Per-operation contracts consume lower-level projected data, contexts, and
receipt identities. Composed preparation, full scheduling, coverage, and worker
state stay in validation or runtime; the import audit follows actual transitive
module edges, including through intermediates.

Historical, seeded, standalone layout, and offline paths use the same
bounded `OutPoint`. Historical decoding checks the wire index and carries an
erased bound on the output list; installation proves that each ordinal fits
before converting it to `UInt32`. Unspendable outputs still advance the
ordinal. No input or state key wraps.

| Execution mode | Parent-state premise | Source comparison |
|---|---|---|
| Historical Sprout–NU6.1 | Configured genesis and actual accepted ancestry | zcashd 2.0.7 for PHGR/early behavior, zcashd 4.1.1 through Canopy, and pinned Zebra `534549fe6b4c` from Canopy on compatible deployments |
| Historical NU6.3 legacy boundary | Configured genesis and actual accepted ancestry through H479; NU7 is scheduled without an opt-in parameter object | Pinned Zebra through the retained pre-NU7 interval; H480 refusal is a capability control only |
| Historical NU7 opt-in | Configured genesis-derived continuation, complete retained header context, and the logical/stored NSM interpretation | Pinned Zebra full commits and granular providers under named parser, cryptographic, tree, history, and projection premises |
| Seeded transparent | Explicit finite footprint; parent identity and generation | Pinned script backend, source rules, and an independent state model; no complete UTXO claim |
| Configured NU7 offline | Declared trusted full parent seed, not authenticated history | Actual Zebra full-Commit and granular providers; some native libraries are shared |
| Layout and supplied context | Exact projected layout or supplied rule context | Standalone pinned SDK behavior; not full-block consensus |

Historical validation resolves one candidate policy: transaction encoding,
size and expiry; Sprout proof and deposit rules; Sapling activation, coinbase
and plaintext rules; DigiShield spacing; subsidy and recipient schedules; and
the header-root choice with history growth, branch, and reset. State effects
consume resolved rules, not upgrade names scattered in checkers. Seeded
transparent takes a maturity policy selected by the seeded composition. The
offline profile is a fixed supported deployment, not a free-form configuration.
Before generating fixtures, its selected worker names and network parameters
must agree with the instantiated Zebra network and the protected Lean probe.
Edit `profiles/offline-deployment.json` for selected values and exchange fields,
or `profiles/offline-provenance.json` for source/capability metadata. Worker
executable names come from their Lake targets. Run
`python3 tools/zpoon.py config generate` and review the resulting source,
profile, and [interface reference](offline-configuration.md). Update independent
boundary fixtures only after reviewing their expectations. The observers read
actual runtime values; generated expected data is not runtime evidence.

The historical transaction projection retains the original lower-31-bit
version field and its separate Overwinter flag. Layout interpretation is not
era admission: unflagged raw `1` uses V1 layout, and unflagged raw versions
`2` and above use V2 layout without rewriting the header, transaction ID,
or signature preimage. The pre-Overwinter consensus version check requires a
positive, representable field; relay standardness is separate. An unflagged
raw `4`, `5`, or `6` is not a modern Sapling or branch-bound encoding.
Flagged versions still require the exact era and group, and only flagged
V6 can carry Ironwood. The scoped format and branch equivalences do not prove
complete transaction admission or the correctness of native byte parsing.
The pinned protocol reserves raw `0x7fffffff` and group `0xffffffff` for
private experiments and prohibits them on public Mainnet and Testnet. The
pinned early zcashd gates do not enforce a distinct public raw-version
reservation. Both adapters preserve the legacy framing of the unsigned raw
maximum and reject the reserved group as an unknown flagged format. That
does not establish a public block verdict or a relay rule. The open authority
boundary is tracked as `obligation:transaction:public-experimental-reservation`;
the network-independent format component adds no rejection for it.

Canopy checks the candidate commitment against the previous history root
before storing the reset epoch. The configured full-PoW test exercises both
sides of the handoff. The earlier short-history configuration is unsupported.
On Mainnet, Zebra checkpoint admission materializes the reference parent;
the historical candidate and zcashd validate the bootstrap prefix independently.

The historical compact-target decoder checks that the unsigned `nBits` field
represents a positive target below `2^256`. Exponents 33 and 34 can fit
when the mantissa is small enough. Header admission also requires canonical
encoding, the profile target limit, and contextual expected bits. A decoded
alias or its mathematical work is not evidence of header admission.

At Zebra-backed transitions, Lean checks the signed transparent, Sprout,
Sapling, Orchard, and (from NU6.3) Ironwood deltas after each complete
transaction contribution, including coinbase first. Zebra folds the opposite
sign; the range is symmetric. Deferred funding is applied once at installation,
where each active amount and the aggregate are checked. These are inherited
pinned implementation checks, not ZIP 256 activation. The zcashd-only
intervals keep their existing rules, including the ZIP-209 Sprout checkpoint
exception. The synthetic accounting differential invokes both implementations'
accounting code; it does not exercise shielded verification or accepted ancestry.

ZIP 207 funding uses one first-halving height for both the current height
and the stream start. Late Blossom leaves a halving already reached in
place; explicit NU7 stretches remaining progress without resetting a partial
period. Periods stay signed until they are subtracted for the recipient index.
The refinement assumes coherent spacing and intervals, not just a checked
deployment, and does not establish stream activity or payment validity.

NU5 keeps the same ancestry and starts using Orchard. The authorization
commitment uses the accepted parent history and the current authorization
root; activation resets only the history append input. NU6.2 fixes the
Orchard circuit. From NU6.3, V4/V5 remain valid, V6 activates, and both
Orchard-family pools use `PostNu6_3`. Orchard permits only exits, including
in V5, and is absent from coinbase. Ironwood has a separate frontier, root,
nullifier/anchor sets, balance, and native work. Each present bundle must
have `2720 + 2272 × actions` actual proof bytes; disabled actions still
count. History V3 binds the post-block roots and numbers of transactions
containing shielded bundles. V6 moves anchors from transaction identity
into authorization; proof validation still binds them.

Historical accounting derives subsidy, transaction fees, and active coinbase
output obligations. The admission proof retains the checked `C - L` trace
and the operand and result bounds for signed `Q + (C - L)` and nonnegative
`B + F`. The claim permits historical underclaims before NU6 and requires
equality thereafter; equality alone cannot discharge the amount checks.
The checked delta is installed once. Fixed payout occurrences at NU6.1
share one output multiset with direct funding. An accepted payout transfers
previously accrued value; it does not issue value.
The accepted-history proof composes signed deferred changes and subsidy less
pre-NU6 underclaim loss. Tracked value includes unspendable transparent outputs.

ZIP 271 requires the predecessor reserve to cover the payout before
adding the block's contribution. Pinned Zebra instead checks the installed
balance; the native component case `D=9, L=10, C=1` distinguishes the two.
The source condition remains explicit. On an interpreted history over the
published Mainnet or Testnet schedule, the reserve theorem derives
`D = L = 7,875,000,000,000` zatoshi at activation, including retained accrual
through the Testnet funding gap.

Public parameter probes compare activation, halving, payout, restriction,
and recipient selections and checked `miner_fees_are_valid` outcomes.
Revision 2 and the pinned later funding tables agree in the supported
interval; their different future endpoints are not execution claims.
The public probes do not exercise accepted ancestry.

Importing a snapshot never proves reachability. Completion links actual
preparation of the same block and parent to exact jobs and receipt bindings.
Per-operation native meanings are premises, not validity flags. The exact
runtime I/O loops in the toolchain lock are audited separately.

## Adding a rule or revision

1. Pin its source. Add exact atomic source provisions and their rule owners
   in `requirements/model.json`; record unresolved neighbors explicitly.
   Protocol headings and ZIP documents are navigation containers, not the
   completeness denominator. Use `query --source`, `--obligation`,
   `--domain`, `--upgrade`, `--affected`, or `--missing`.
2. Add the domain predicate, executable, and scoped claim. Keep transport
   out of pure imports. Specify independent outcomes and required test families.
3. Compose the rule in `Zcash.Upgrades`; check the deployment separately
   from provider capability. Specify transition ordering and what state survives.
4. Add any native projection or primitive contract. Exercise before/at/after,
   rejected inputs, nonmutation, and the applicable reference implementation.
5. Start with the [edit loop](development.md#edit-loop), then run the
   [affected integration checkpoint](development.md#integration-checkpoint).
   Follow [network upgrade qualification](qualification.md) to select the
   contract, retain review evidence and run the applicable registered gates.

Lean owns the public upgrade identities, labels, and order. `Genesis` is
height zero only; `Sprout` denotes the positive pre-Overwinter interval, not
a named network upgrade. NU6.3 selects its active branch. A profile that
schedules NU7 without its explicit `Nu7Parameters` object remains a legacy
capability boundary; an opt-in profile with valid parameters selects NU7 at the
parent-derived successor. Public profiles declare real boundaries, but
parameter probes and configured histories do not establish public ancestry.
Minimum protocol versions in coverage are deployment metadata, not a P2P
handshake.

The legacy cutoff is restricted to profiles without NU7 opt-in. Opt-in
historical admission independently derives the selected era, applies spacing,
budgets, V4 retirement, funding, and NSM state from the accepted parent, and
fails closed when its profile, reserve interpretation, or native bindings are
absent. Projected and raw transitions and genesis-derived histories inherit
that requirement; a worker result cannot select a policy.
When changing the Lean identity source, use
`python3 tools/zpoon.py config generate --refresh-upgrades` to refresh the
checked-in projection from Lean. Normal verification compares it against the
actual constructors and evaluated identities; source-only checking binds the
projection to its source bytes.

The test-only maturity policy accepts an age-100 spend before candidate height
200 and requires age 101 starting at 200. A further fixture composes a
102-confirmation revision at 201 without changing the transparent validator.
Neither is a real network upgrade or a Zebra support claim.

## Integrity and observations

With the pinned dependencies built, run
`python3 -B tools/zpoon.py diagnostics --output NEW_DIRECTORY` to compare
saved-source Lean CLI diagnostics with the settled language server and
exercise a warning, its repair, warm replay and an infrastructure failure.
For the maintained build inventory use
`python3 -B tools/lean_diagnostics.py inventory BUILD_LOG --lean-root lean --require-explained`
on the corresponding checkout. Replayed warnings are not fresh elaborations.
The inventory separates vendor messages, pinned port syntax, required private
audit imports and named public parameters from new first-party warnings.

The selected contract binds source dispositions, atomic provision digests,
scoped operations, execution obligations, configuration source and output
identities, and elaborated claim types, premises, axioms, compiler trust,
and definition dependencies. A changed predicate can invalidate a claim even
when the theorem prints the same. The check detects drift, not which claim is
stronger. `ZPOON_EXPECTED_CONTRACT_SHA256` lets a caller supply an independent
expectation. A local editor who controls the verifier and baseline can change both.

`requirements/current-contract.json` keeps full declaration names searchable.
Compact v2 shares declaration metadata, home modules and identical forbidden
import lists. Definition digest pairs follow the `defn` and `opaque` declarations
in binding order. Use `tools/integrity.py`'s `read_contract` to obtain the
expanded, verified contract from either compact version or an expanded archive.
Its `digest` covers the expanded content, not the storage encoding. Repacking
changes the file and source inventory hashes, so it does not transfer an earlier
run's evidence to a new checkout.

An observation binds the selected contract, sources, toolchains, profile,
actual executable/input identities, and receipts. Failed, blocked, zero,
stale, or unobserved work is not a pass. `docs --observations REPORT` checks
current identities before rendering a local observation; `docs` itself never
reads an archive or copies a pass flag. A historical result belongs only to
the exact binary and inputs that ran.

Configured test profiles, request hashes, offline seed IDs, and seeded
database schemas have their own domain names and versions. Use historical
corpora bound to the selected profiles and a fresh seeded database rather
than reopening or rewriting an old one. These changes do not rebind any
prior report or affect the sealed Mainnet run.

Complete bounded qualification requires positive receipts from the supported
profiles and separate control gates selected in [`profiles/execution.json`](../profiles/execution.json).
The short historical NU5 lane requires raw mixed-format projections, bound Orchard and V4/V5 Sapling
receipts, and the pinned original-proof wrong-Orchard-key test. The
supplementary lane independently replays a real pre-Canopy mature Sprout
deposit and positive NU5 V4 withdrawal with bound proof, authorization,
anchor and state evidence. Wrong coinbase heights reject at contextual
preparation. NU6 and NU6.1 are separate lanes, through H295 and H411
respectively. NU6.1 binds genuine V4/V5 authorization and Orchard restriction
controls to retained transitions. The NU6.2 lane extends the checked NU6.1
prefix, accepts a fixed proof at H412 and spends a pre-restriction note in
the new epoch. It compares full state, distinguishes raw-byte parser
rejections from contextual checks, and ends at H419 without re-labeling the
original, source-bound NU6.3 capability evidence. The NU6.3 lane retains
H0–419 byte-for-byte, targets separate Orchard and Ironwood action work and
coinbase recovery, and keeps the H480 capability controls only for its
non-opt-in profile.

The primary configured NU7 lane retains H0–479 and continues with explicit
NU7 parameters through activation, delayed reissuance, the configured
halving, and a complete post-activation difficulty window. The separate live
funding lane proves payment, recipient rotation, and exclusive end without
altering the primary prefix. Both require genuine branch-bound V5/V6 work,
complete state comparison, rejection/repair, and cold replay. Public and
extreme vectors are supplied-parameter/context checks. Configured ancestry is
not public ancestry; digest-only evidence cannot qualify an integration lane.
Retention compares full and compact output for fast, Canopy, NU6, NU6.3, and
the NU7 exported header/reserve context, and injects a handoff mismatch.
Mainnet in this suite is genesis only; its adapter fixture controls check close
and EOF behavior, not real Mainnet checkpoint admission. Investigative and
unselected cases remain visible without qualifying as passes.

`requirements/vendor-zebra.json` pins actual Zebra source-file names and bytes
(including link targets). Git metadata never participates in source closure.
A usable Git checkout adds a revision check; an extraction with the same source
bytes can query the catalog without Git. Changing relevant source bytes fails
the pin even without a checkout.

## Next semantics boundaries

Follow the catalog's [dependency-ordered semantic backlog](consensus-coverage.md#remaining-semantic-work-dependency-order)
or query it with `python3 -B tools/zpoon.py query --semantics --missing`.
Persistence and networking are host concerns, not prerequisites for the
remaining pure consensus semantics.
