module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Validation.Historical.HistoryExec
public import Zcash.Validation.Historical.HistoryStaged
public import Zcash.Primitives.Blake2b256.Model

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.History

open Zcash.Types Zcash.Commitments.History
open Zcash.Validation.Historical.CheckedHistory

/-- The selected NU8 MMR uses V3 metadata with the configured NU8 branch. -/
def epoch : Epoch := ⟨.v3, Zcash.Network.NU8.branchId⟩

/-- An event counts only physical descriptions, once per transaction and pool. -/
def activity (row : ShieldedState.Events) : Activity :=
  let sap := row.sapling.any fun b => !b.nullifiers.isEmpty || !b.commitments.isEmpty
  let orchard := row.orchard.any fun b => !b.nullifiers.isEmpty || !b.commitments.isEmpty
  let ironwood := row.ironwood.any fun b => !b.nullifiers.isEmpty || !b.commitments.isEmpty
  ⟨sap, orchard, ironwood⟩

/-- Bind every event to its exact block occurrence; consumers must separately
establish that these events were extracted from the corresponding resolved row. -/
def associated : List Block.Row → List ShieldedState.Events → Bool
  | [], [] => true
  | b :: bs, r :: rs =>
    b.ordinal == r.ordinal && decide (b.source = r.source) && associated bs rs
  | _, _ => false

def fields (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : LeafInput :=
  let counts := countActivities activity rows
  { blockHash := b.headerId, time := b.view.header.time.toNat,
    bits := b.view.header.nBits.toNat, height := s.height + 1,
    sapling := ⟨roots.sapling, counts.sapling⟩,
    orchard := some ⟨roots.orchard, counts.orchard⟩,
    ironwood := some ⟨roots.ironwood, counts.ironwood⟩ }

/-- The predecessor is reconstructed under its own window, including on the
activation step. A missing or ambiguous historical window is not guessed. -/
def parentWindow (s : State) (start : Nat) : Option Window :=
  if start ≤ s.height then some ⟨epoch, start⟩
  else windowAt s.profile.consensus s.height

structure Prepared where
  start : Nat
  old : Window
  parent : Zcash.Commitments.Historical.History
  leaf : Node

/-- Check the header against the retained root before creating a reset plan. -/
def prepare (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : Except Failure Prepared := do
  let some start := s.profile.consensus.activations.nu8
    | throw (.unsupported "NU8 activation is not configured")
  if start = 0 || s.height + 1 < start then
    throw (.unsupported "outside configured NU8 history interval")
  let some old := parentWindow s start
    | throw (.unsupported "missing predecessor history window")
  let some parent := s.history
    | throw (.context .pending)
  let ctx := Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root
  let _ ← (Block.check Zcash.Primitives.Blake2b256.Model.hash ctx.block b).mapError
    (fun cause => Failure.rejected (.history (.commitment cause)))
  if !associated b.rows rows then throw (.operation .association "history event occurrences")
  if !cacheCapacity (s.height + 1 - start + 1) then
    throw (.quota {resource := .checkerBudget})
  let leaf ← (makeLeaf .v3 (fields s b rows roots)).mapError
    (fun cause => Failure.rejected (.history (.leaf cause)))
  return ⟨start, old, parent, leaf⟩

/-- Cache geometry and byte width are selected directly by the checked epoch
format, not inferred from the historical branch registry. -/
def importCache (e : Epoch) (start height : Nat)
    (h : Zcash.Commitments.Historical.History) : Except Zcash.Commitments.History.Error Frontier :=
  if h.branchId ≠ e.branch.toNat then .error .branch
  else if h.leafCount = 0 then .error .empty
  else if 0xffffffff < h.nodeCount then .error .capacity
  else if h.nodeCount < h.leafCount then .error .geometry
  else if ¬CacheRange start height h.leafCount then .error .range
  else if h.nodeCount ≠ persistentNodes h.leafCount then .error .geometry
  else do
    let peaks ← Cache.readPeaks e.format start h.peaks (peakLayout h.leafCount) 0
    pure ⟨h.leafCount, h.nodeCount, peaks⟩

def exportCache (e : Epoch) (frontier : Frontier) (root : Hash32) :
    Except Zcash.Commitments.History.Error Zcash.Commitments.Historical.History :=
  if frontier.leafCount = 0 then .error .empty
  else if 0xffffffff < frontier.nodeCount then .error .capacity
  else if frontier.nodeCount < frontier.leafCount then .error .geometry
  else if frontier.nodeCount ≠ persistentNodes frontier.leafCount then .error .geometry
  else
    match frontier.peaks.head? with
    | none => .error .geometry
    | some first => do
      let peaks ← Cache.writePeaks e.format first.node.firstHeight
        (peakLayout frontier.leafCount) frontier.peaks #[]
      pure ⟨e.branch.toNat, frontier.leafCount, frontier.nodeCount, root, peaks⟩

/-- Phase one authenticates canonical parent cache shape and claimed root.
The separately required parent ancestry is not inferred from its hash. -/
def parentPlan (s : State) (p : Prepared) : Plan Frontier := do
  let frontier ← Plan.ofExcept (importCache p.old.epoch p.old.start s.height p.parent)
  let root ← rootPlan p.old.epoch frontier
  if root = p.parent.root then pure frontier else .fail .rootMismatch

/-- Only after the old plan and header check may the epoch reset occur. -/
def childPlan (s : State) (p : Prepared) (retained : Frontier) :
    Plan Zcash.Commitments.Historical.History := do
  let base := if p.start = s.height + 1 then Frontier.empty else retained
  let next ← appendPlan epoch base p.leaf
  let root ← rootPlan epoch next
  Plan.ofExcept (exportCache epoch next root)

/-- Deterministic local interpretation; no whole-append provider is trusted. -/
def construct (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : Except Failure Zcash.Commitments.Historical.History := do
  let p ← prepare s b rows roots
  let retained ← (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (parentPlan s p)).mapError
    (fun cause => Failure.operation .association ("parent history cache: " ++ reprStr cause))
  (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (childPlan s p retained)).mapError
    (fun cause => Failure.operation .association ("child history construction: " ++ reprStr cause))

/-- An optional native answer is only a comparison, never the constructed value. -/
def compare (built reported : Zcash.Commitments.Historical.History) : Except Failure
    Zcash.Commitments.Historical.History :=
  if built = reported then .ok built else .error (.provider "history comparison disagreement")

/-- Each phase uses the existing checked per-hash transport. The local model
is the authority: even well-shaped provider replies must reproduce its entire
constructed history before this endpoint returns it. -/
def constructStaged
    (exchange : HashCall → Zcash.Primitives.Blake2b256.Batch.Request →
      Id (Except Zcash.Validation.Historical.HistoryStaged.Error
        (List Zcash.Primitives.Blake2b256.Batch.Reply)))
    (job : Nat) (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : Except Failure Zcash.Commitments.Historical.History := do
  let p ← prepare s b rows roots
  let retained ← (Zcash.Validation.Historical.HistoryStaged.run exchange job .parent
    (parentPlan s p)).mapError (fun _ => Failure.provider "parent history hash exchange")
  let reported ← (Zcash.Validation.Historical.HistoryStaged.run exchange job .next
    (childPlan s p retained)).mapError (fun _ => Failure.provider "child history hash exchange")
  let built ← construct s b rows roots
  compare built reported

end Zcash.Experimental.NU8.Acceptance.History
