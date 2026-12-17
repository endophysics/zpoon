module

public import Zcash.Chain.Seeded.Spec
public import Zcash.Validation.Seeded.Exec

@[expose] public section

namespace Zcash.Chain.Seeded

open Zcash.Types Zcash.Pools.Transparent Zcash.Validation.Seeded

/-- Revalidation plus a full immutable parent identity comparison protects commit from stale relabeling. -/
def checkCommit (current : ParentId) (input : PreparationInput) (transition : AcceptedTransition) :
    Except KernelError CommitRecord := do
  let canonical ← finalize input transition.plan transition.results
  if transition = canonical then
    if current = transition.plan.binding.parent then
      letI : Decidable (generationExhausted current) := by
        unfold generationExhausted
        infer_instance
      if generationExhausted current then
        .error .generationOverflow
      else
        pure
          { transition := canonical
            committed := nextParent current canonical.plan canonical.commitment }
    else
      .error .staleParent
  else
    .error .planMismatch

/-- Undo accepts a later epoch of the same committed logical view and restores a fresh epoch. -/
def checkUndo (current : ParentId) (input : PreparationInput) (record : CommitRecord) :
    Except KernelError UndoOutput := do
  let canonical ← checkCommit record.transition.plan.binding.parent input record.transition
  if record = canonical then
    letI : Decidable (SameLogicalParent current record.committed) := by
      unfold SameLogicalParent
      infer_instance
    if SameLogicalParent current record.committed then
      if record.committed.generation.toNat ≤ current.generation.toNat then
        letI : Decidable (generationExhausted current) := by
          unfold generationExhausted
          infer_instance
        if generationExhausted current then
          .error .generationOverflow
        else
          pure
            { restored :=
                { network := record.transition.plan.binding.parent.network
                  blockHash := record.transition.plan.binding.parent.blockHash
                  height := record.transition.plan.binding.parent.height
                  commitment := record.transition.plan.binding.parent.commitment
                  generation := current.generation + 1 }
              changes := reverseChanges record.transition.plan.changes }
      else
        .error .undoMismatch
    else
      .error .undoMismatch
  else
    .error .undoMismatch

end Zcash.Chain.Seeded
