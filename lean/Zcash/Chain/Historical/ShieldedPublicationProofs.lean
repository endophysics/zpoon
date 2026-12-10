import Zcash.Chain.Historical.ShieldedMixedProofs
import Zcash.Runtime.Historical.History

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Chain.Historical.ShieldedHistory
open Zcash.Runtime.Historical.History (FinalizeError publish publish_failure)
open CheckedHistory (PoolRoots)

/-- The checked worker publication gate preserves the same certified prefix
on failure, even when it retains a pending plan for receipt retry. A later
successful mixed observation is indexed by the retained parent and extends
that prefix by its own occurrence alone. This is a statement about the gate,
not execution evidence that a replacement block was accepted. -/
theorem MixedExecutionHistory.checkedPublication_refusal {sha hash blocks before}
    (history : MixedExecutionHistory sha hash blocks before) (failed : Prepared) (error : FinalizeError) :
    match (publish before failed (.error error)).1 with
    | .ready retained _ =>
        retained = before ∧ (∀ pool, Zcash.Chain.Historical.ShieldedHistory.Inventory pool blocks retained) ∧
          ∀ {raw receivedAt result}, MixedStepObservation sha hash retained raw receivedAt result →
            SourceHistory sha hash (blocks ++ [⟨raw, result.commitments.projection.block,
              retained.height + 1, PoolRoots.ofState result.after⟩]) result.after
    | _ => False := by
  rw [publish_failure]
  refine ⟨rfl, history.shieldedInventories, ?_⟩
  intro raw receivedAt result observed
  exact (MixedExecutionHistory.step history observed).sourceShieldedHistory

end Zcash.Validation.Historical.UtxoProvenance
