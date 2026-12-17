module

public import Zcash.Validation.Historical.CompletionSpec
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical.PoolStateEffects

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical

/-- The serialized modern-pool events in transaction and action order.  This
keeps nullifiers from disabled spends and commitments from disabled outputs: a
wire action is an event regardless of either enable flag. -/
structure SourcePoolEvents where
  nullifiers : List Hash32
  commitments : List Hash32

/-- One original transaction occurrence's ordered public pool events.  The
transaction index prevents an equal payload in another occurrence from being
substituted. -/
structure SourcePoolOccurrenceEvents where
  transactionIndex : Nat
  sproutNullifiers : List Hash32
  sproutCommitments : List Hash32
  saplingNullifiers : List Hash32
  saplingCommitments : List Hash32
  orchardNullifiers : List Hash32
  orchardCommitments : List Hash32
  ironwoodNullifiers : List Hash32
  ironwoodCommitments : List Hash32

/-- Pure source readback of every serialized pool event from its original
transaction occurrence. Sprout retains both fields of every JoinSplit in
wire order; Sapling retains spend and output-commitment order; the two modern
pools each retain every serialized Action regardless of enable flags. -/
def sourcePoolOccurrences : Nat → List Transaction → List SourcePoolOccurrenceEvents
  | _, [] => []
  | transactionIndex, transaction :: transactions =>
      {
        transactionIndex
        sproutNullifiers := transaction.joinSplits.flatMap
          (fun split => [split.nullifiers.1, split.nullifiers.2])
        sproutCommitments := transaction.joinSplits.flatMap
          (fun split => [split.commitments.1, split.commitments.2])
        saplingNullifiers := transaction.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier
        saplingCommitments := transaction.saplingCommitments
        orchardNullifiers := SourceOrchardNullifiers transaction.orchard
        orchardCommitments := match transaction.orchard with
          | none => []
          | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment
        ironwoodNullifiers := SourceOrchardNullifiers transaction.ironwood
        ironwoodCommitments := match transaction.ironwood with
          | none => []
          | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment
      } :: sourcePoolOccurrences (transactionIndex + 1) transactions

/-- C1 occurrence-level source readback. This is a pure field projection, not
a claim that a tree algorithm or native verifier has accepted those events. -/
def SourcePoolEventReadback (prepared : Prepared)
    (events : List SourcePoolOccurrenceEvents) : Prop :=
  events = sourcePoolOccurrences 0 prepared.block.transactions

/-- Orchard's events use only the Orchard bundle at every transaction
occurrence. -/
def SourceOrchardEvents (prepared : Prepared) (events : SourcePoolEvents) : Prop :=
  events.nullifiers = prepared.block.transactions.flatMap
      (fun transaction => SourceOrchardNullifiers transaction.orchard) ∧
    events.commitments = prepared.block.transactions.flatMap (fun transaction =>
      match transaction.orchard with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment)

/-- Ironwood has the same serialized Action shape, but reads its independently
owned bundle at every transaction occurrence. -/
def SourceIronwoodEvents (prepared : Prepared) (events : SourcePoolEvents) : Prop :=
  events.nullifiers = prepared.block.transactions.flatMap
      (fun transaction => SourceOrchardNullifiers transaction.ironwood) ∧
    events.commitments = prepared.block.transactions.flatMap (fun transaction =>
      match transaction.ironwood with
      | none => []
      | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.commitment)

/-- Every supplied modern bundle, including an output-only bundle, reads its
anchor in the owning parent pool. -/
def SourceOrchardParentAnchors (prepared : Prepared) : Prop :=
  ∀ transaction ∈ prepared.block.transactions,
    SourceOrchardBundleAnchor prepared.before transaction.orchard

def SourceIronwoodParentAnchors (prepared : Prepared) : Prop :=
  ∀ transaction ∈ prepared.block.transactions,
    SourceIronwoodBundleAnchor prepared.before transaction.ironwood

/-- The coupled job and receipt occur together in their exact plan order.
The receipt's named fields are the ones read into the owning completion tree. -/
def SourceOrchardAppendOwner (prepared : Prepared) (completion : Completion)
    (receipts : List Receipt) : Prop :=
  ∃ job receipt, (job, receipt) ∈ prepared.jobs.zip receipts ∧
    job.kind = .orchardAppend ∧ BoundNativeJob prepared job ∧
    job.orchardFrontier = prepared.before.orchard.current.frontier ∧
    SourceReceiptShape prepared job receipt ∧ receipt.orchardRoot = some completion.orchard.root ∧
      receipt.orchardFrontier = some completion.orchard.frontier

/-- Equal payloads do not change which plan entry supplies Ironwood's tree. -/
def SourceIronwoodAppendOwner (prepared : Prepared) (completion : Completion)
    (receipts : List Receipt) : Prop :=
  ∃ job receipt, (job, receipt) ∈ prepared.jobs.zip receipts ∧
    job.kind = .ironwoodAppend ∧ BoundNativeJob prepared job ∧
    job.ironwoodFrontier = prepared.before.ironwood.current.frontier ∧
    SourceReceiptShape prepared job receipt ∧ receipt.ironwoodRoot = some completion.ironwood.root ∧
      receipt.ironwoodFrontier = some completion.ironwood.frontier

/-- The Orchard-local source relation binds original ordered events, freshness,
parent-anchor lookup, the independently selected append result, and the exact
installed Orchard slice.  It does not interpret the tree append
cryptographically. -/
structure SourceOrchardInstalledSlice (prepared : Prepared) (completion : Completion)
    (receipts : List Receipt) (after : State) (events : SourcePoolEvents) : Prop where
  readback : SourceOrchardEvents prepared events
  fresh : SourceFreshEntries prepared.before.orchard.nullifiers events.nullifiers
    prepared.candidateOrchardNullifiers
  parentAnchors : SourceOrchardParentAnchors prepared
  appendOwner : prepared.era.hasOrchard = true →
    SourceOrchardAppendOwner prepared completion receipts
  treeCount : completion.orchard.leafCount =
    prepared.before.orchard.current.leafCount + events.commitments.length
  installed : SourceOrchardEffects prepared completion after

/-- The corresponding Ironwood-local relation intentionally repeats the owner
fields so a shared Action payload cannot swap namespaces, parent anchors, or
append results. -/
structure SourceIronwoodInstalledSlice (prepared : Prepared) (completion : Completion)
    (receipts : List Receipt) (after : State) (events : SourcePoolEvents) : Prop where
  readback : SourceIronwoodEvents prepared events
  fresh : SourceFreshEntries prepared.before.ironwood.nullifiers events.nullifiers
    prepared.candidateIronwoodNullifiers
  parentAnchors : SourceIronwoodParentAnchors prepared
  appendOwner : prepared.era.hasIronwood = true →
    SourceIronwoodAppendOwner prepared completion receipts
  treeCount : completion.ironwood.leafCount =
    prepared.before.ironwood.current.leafCount + events.commitments.length
  installed : SourceIronwoodEffects prepared completion after

/-- The explicit shared portion of installation.  Pool-local relations do not
claim ownership of these coordinates. -/
structure SourceSharedInstallation (prepared : Prepared) (completion : Completion)
    (after : State) : Prop where
  effects : SourceCompletionEffects prepared completion after
  sprout : SourceSproutCompletion prepared completion
  sapling : SourceSaplingEmptyAppend prepared completion
  history : SourceHistoryHandoff prepared after
  canopyEpoch : SourceCanopyOldRootBeforeReset prepared after
  orchardEpoch : SourceOrchardEpochCommitmentBeforeReset prepared completion after

/-- The accepted state effect for the exact prepared plan and exact aligned
receipt sequence. The completion witness is receipt-derived; no pool root,
frontier, or candidate index is caller-supplied independently of that
sequence. -/
def SourceInstalledPoolEffects (prepared : Prepared) (receipts : List Receipt)
    (after : State) : Prop :=
  ∃ completion occurrences orchardEvents ironwoodEvents,
    SourcePoolEventReadback prepared occurrences ∧
      SourceReceiptCompletion prepared prepared.jobs receipts 0 completion ∧
        ExactNativeReceiptShapes prepared prepared.jobs receipts ∧
          SourcePreparedFold prepared.before prepared.block prepared ∧
            SourceCompletionRules prepared completion after ∧
              SourceOrchardInstalledSlice prepared completion receipts after orchardEvents ∧
                SourceIronwoodInstalledSlice prepared completion receipts after ironwoodEvents ∧
                  SourceSharedInstallation prepared completion after

/-- A local update used only to state frame laws.  It is not a second
consensus transition: all shared coordinates are fixed by the caller. -/
def State.withOrchard (state : State) (orchard : NotePoolState) : State :=
  { state with orchard }

def State.withIronwood (state : State) (ironwood : NotePoolState) : State :=
  { state with ironwood }

/-- Equality of every coordinate other than the named Orchard slice. -/
def State.SameOutsideOrchard (left right : State) : Prop :=
  left.profile = right.profile ∧ left.height = right.height ∧ left.tip = right.tip ∧
    left.chainWork = right.chainWork ∧ left.headers = right.headers ∧ left.utxos = right.utxos ∧
      left.sprout = right.sprout ∧ left.sapling = right.sapling ∧ left.ironwood = right.ironwood ∧
        left.history = right.history ∧ left.transparentValueBalance = right.transparentValueBalance ∧
          left.deferredValueBalance = right.deferredValueBalance ∧
            left.nsmValueBalance = right.nsmValueBalance ∧ left.prefix = right.prefix

/-- Equality of every coordinate other than the named Ironwood slice. -/
def State.SameOutsideIronwood (left right : State) : Prop :=
  left.profile = right.profile ∧ left.height = right.height ∧ left.tip = right.tip ∧
    left.chainWork = right.chainWork ∧ left.headers = right.headers ∧ left.utxos = right.utxos ∧
      left.sprout = right.sprout ∧ left.sapling = right.sapling ∧ left.orchard = right.orchard ∧
        left.history = right.history ∧ left.transparentValueBalance = right.transparentValueBalance ∧
          left.deferredValueBalance = right.deferredValueBalance ∧
            left.nsmValueBalance = right.nsmValueBalance ∧ left.prefix = right.prefix

/-- Orchard's local operation is applied to a state whose shared inputs are
held fixed. -/
def SourceOrchardLocalInstall (prepared : Prepared) (completion : Completion)
    (orchard : NotePoolState) : Prop :=
  SourceOrchardEffects prepared completion (State.withOrchard prepared.before orchard)

/-- Ironwood's local operation is applied to a state whose shared inputs are
held fixed. -/
def SourceIronwoodLocalInstall (prepared : Prepared) (completion : Completion)
    (ironwood : NotePoolState) : Prop :=
  SourceIronwoodEffects prepared completion (State.withIronwood prepared.before ironwood)

end Zcash.Validation.Historical.PoolStateEffects
