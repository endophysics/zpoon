module

public import Zcash.Chain.Historical.ShieldedCheckedTreeProofs
public import Zcash.Runtime.Historical.History

public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Chain.Historical.ShieldedHistory
open CheckedHistory (PoolRoots)
open Zcash.Runtime.Historical.History (FinalizeError publish publish_failure)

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

/-- Refusal retains the same fixed-interpretation checked trees; any later
successful fixed step extends that very prefix. -/
theorem FixedNoteHistory.checkedPublication_refusal {sha hash sinsemilla blocks before}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (initial : NoteTreeValidation.InitialRootAgreement sinsemilla)
    (failed : Prepared) (error : FinalizeError) :
    match (publish before failed (.error error)).1 with
    | .ready retained _ =>
        retained = before ∧ (∀ pool, CheckedTree sinsemilla pool blocks retained) ∧
          ∀ {raw receivedAt result}, FixedNoteStep sha hash sinsemilla retained raw receivedAt result →
            FixedNoteHistory sha hash sinsemilla
              (blocks ++ [⟨raw, result.commitments.projection.block,
                retained.height + 1, PoolRoots.ofState result.after⟩]) result.after
    | _ => False := by
  rw [publish_failure]
  exact ⟨rfl, history.checkedTrees initial, fun observed => .step history observed⟩

end Zcash.Validation.Historical.UtxoProvenance
