module

public import Zcash.Chain.Historical.SinsemillaAcceptance
public import Zcash.Chain.Historical.Witness.Proofs
public import Zcash.Primitives.Sinsemilla.EmptyRoot

@[expose] public section

namespace Zcash.Chain.Historical.Sinsemilla

open Zcash.Primitives.Historical
open Zcash.Primitives.Sinsemilla (tree initialRoot)
open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Pools.Orchard.Statement (encodeBase)
open ActionAuthorization (Pool)
open ShieldedHistory (events poolState)

/-- At the same retained cut: interpreted history MMR, fixed compression,
exact pool inventories and the constructed trees. The prescribed empty root
is proved for this interpretation, not supplied by a caller. -/
theorem History.acceptedCut {sha hash pedersen path} (history : History sha hash pedersen path) :
    CheckedHistory.HistoryOf hash (Branch.occurrences path) path.state ∧
    FixedNoteHistory sha hash tree (Branch.occurrences path) path.state ∧
    ∀ pool, ShieldedHistory.Inventory pool (Branch.occurrences path) path.state ∧
      CheckedTree tree pool (Branch.occurrences path) path.state := by
  have fixed := Branch.BranchHistory.note history
  exact ⟨(fixed.mixed.poolHistory).2.1, fixed, (fixed.acceptedCut initialRoot).2⟩

/-- The selected original Action has a path at its precise global position in
the owning pool, to the root installed by the same locally compressed step. -/
theorem actionPath {sha hash pedersen} {parent : Branch.Path} {issued input result}
    (history : History sha hash pedersen parent)
    (step : Observed sha hash pedersen ⟨issued, input, parent.state, result⟩) (pool : Pool)
    {txIndex actionIndex : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[txIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action) :
    let next : Branch.Path := ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩
    let scope := Witness.current tree pool next
    let index := (events pool (Branch.occurrences parent)).length + Witness.candidatePosition pool
      (parent.state.height + 1) result.commitments.projection.block txIndex actionIndex
    ActionHistoryAt sha hash (Branch.occurrences parent) parent.state input.raw result pool
      txIndex actionIndex tx bundle action ∧
    ∃ t, Witness.track scope index = some t ∧
      t.witness.event = ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩ ∧
      Witness.Canonical scope index t.witness ∧
      encodeBase t.witness.path.root = (poolState pool result.after).current.root ∧
      (poolState pool result.after).anchors[encodeBase t.witness.path.root]? = some (encodeBase t.witness.path.root) :=
  Witness.action_path (p := interpreters sha hash pedersen) history step initialRoot pool atTx selected atAction

/-- Refresh an existing witness using the exact accepted edge. Its owning
pool, original occurrence and position are preserved. -/
theorem updateWitness {sha hash pedersen} {parent : Branch.Path} {issued input result}
    {pool : Pool} {i : Nat} {t : Witness.Tracked tree}
    (history : History sha hash pedersen parent)
    (step : Observed sha hash pedersen ⟨issued, input, parent.state, result⟩)
    (tracked : Witness.track (Witness.current tree pool parent) i = some t) :
    let e : Branch.Edge := ⟨issued, input, parent.state, result⟩
    let child : Branch.Path := ⟨result.after, e :: parent.records⟩
    ∃ updated, t.update [Branch.occurrence e] = some updated ∧
      Witness.track (Witness.current tree pool child) i = some updated ∧
      updated.witness.event = t.witness.event ∧ updated.witness.path.index = i ∧
      encodeBase updated.witness.path.root = (poolState pool result.after).current.root :=
  Witness.update_checked (p := interpreters sha hash pedersen) history step initialRoot tracked

end Zcash.Chain.Historical.Sinsemilla
