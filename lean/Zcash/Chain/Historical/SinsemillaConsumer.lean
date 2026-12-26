module

public import Zcash.Chain.Historical.SinsemillaProofs

@[expose] public section

namespace Zcash.Chain.Historical.Sinsemilla

open Zcash.Primitives.Historical
open Zcash.Primitives.Sinsemilla (tree)
open Zcash.Validation.Historical
open Zcash.Pools.Orchard.Statement (encodeBase)
open ActionAuthorization (Pool)
open ShieldedHistory (events poolState)

/-- Read a witness leaf and the installed anchor by original transaction and
Action ordinals. Equal commitment bytes do not select a different occurrence. -/
theorem indexedLeafAtInstalledAnchor {sha hash pedersen} {parent : Branch.Path} {issued input result}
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
    ∃ t, Witness.track scope index = some t ∧ t.witness.path.index = index ∧
      encodeBase t.witness.path.leaf = action.commitment ∧
      encodeBase t.witness.path.root = (poolState pool result.after).current.root ∧
      (poolState pool result.after).anchors[(poolState pool result.after).current.root]? =
        some (poolState pool result.after).current.root := by
  obtain ⟨_, t, tracked, event, canonical, root, anchor⟩ := actionPath history step pool atTx selected atAction
  obtain ⟨_, _, included⟩ := canonical.2.2
  exact ⟨t, tracked, included.index, by rw [canonical.2.1, event], root, by simpa only [root] using anchor⟩

end Zcash.Chain.Historical.Sinsemilla
