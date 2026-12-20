module

public import Zcash.Chain.Historical.SeedCheckpointSpec
public import Zcash.Chain.Historical.BranchSpec

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical Branch

def entry (edge : Edge) : Entry :=
  ⟨edge.source.raw, edge.source.receivedAt, edge.before, edge.result.commitments.projection.block,
    edge.result.prepared, edge.result.receipts, edge.after⟩

/-- Chronological readback, retaining even equal occurrences. No discarded suffix,
caller-provided total or controller-global accumulator is consulted. -/
def entries (path : Path) : List Entry := path.records.reverse.map entry

def activation (c : Consensus) : Option Nat :=
  if c.nu7.isSome then c.activations.nu7 else none

def eligible (c : Consensus) (k : Nat) : Bool :=
  c.nu7.isNone || c.activations.nu7.any (fun a => k < a)

/-- An observation of a cut, not an admission result or a serialized certificate
that could be replayed against a different path. -/
structure Report where
  checkpointTip : Hash32
  checkpointLoss : Int
  lossTotal : Int
  scheduled : Int
  issued : Int
  stored : Int
  logical : Int
  credit : Int
  backed : Bool
  exact : Bool
  storedBound : Bool
  logicalBound : Bool

def inspect (path : Path) (k : Nat) : Report :=
  let s := path.state
  let c := s.profile.consensus
  let xs := entries path
  let checkpointLoss := (losses (xs.take k)).sum
  let lossTotal := (losses xs).sum
  let credit := storedNsmSeedCredit c s.height
  let backed := decide (k ≤ xs.length) && eligible c k && decide (seed c ≤ checkpointLoss)
  { checkpointTip := (xs[k]?.map (·.before.tip)).getD s.tip
    checkpointLoss, lossTotal, credit, backed
    scheduled := scheduledTotal (sourceBlockSubsidy c) s.height
    issued := trackedLedgerValue s
    stored := s.nsmValueBalance
    logical := s.logicalNsmValueBalance
    exact := backed && decide (seed c = checkpointLoss)
    storedBound := decide (credit ≤ lossTotal)
    logicalBound := decide (credit + s.logicalNsmValueBalance - s.nsmValueBalance ≤ lossTotal) }

/-- The observer has no provider, pending-plan or journal write capability. -/
def audit (c : Controller) (k : Nat) : Controller × Report := (c, inspect c.active k)

end Zcash.Chain.Historical.Seed
