module

public import Zcash.Validation.Seeded.Spec

@[expose] public section

namespace Zcash.Chain.Seeded

open Zcash.Types Zcash.Pools.Transparent Zcash.Validation.Seeded

def nextParent (current : ParentId) (plan : Plan) (commitment : Hash32) : ParentId :=
  { network := current.network
    blockHash := plan.binding.blockId
    height := plan.height
    commitment := commitment
    generation := current.generation + 1 }

def generationExhausted (parent : ParentId) : Prop :=
  parent.generation = 0xffffffffffffffff

/-- Full-parent-bound commit relation; every component of the parent identity is
significant, and the transition retains its exact package-selected maturity
policy through seeded validation. -/
def CommitSpec (admission : StatePreparation) (current : ParentId) (input : PreparationInput)
    (record : CommitRecord) : Prop :=
  SelectedAcceptedTransitionSpec admission input record.transition ∧
    current = record.transition.plan.binding.parent ∧ ¬ generationExhausted current ∧
      record.committed = nextParent current record.transition.plan record.transition.commitment

def SameLogicalParent (left right : ParentId) : Prop :=
  left.network = right.network ∧ left.blockHash = right.blockHash ∧ left.height = right.height ∧
    left.commitment = right.commitment

/-- An undo record remains eligible at a later storage epoch of the same logical committed view. -/
def UndoEpochEligible (current : ParentId) (record : CommitRecord) : Prop :=
  SameLogicalParent current record.committed ∧
    record.committed.generation.toNat ≤ current.generation.toNat

/-- Undo restores the logical parent while deliberately allocating a fresh storage generation. -/
def UndoSpec (admission : StatePreparation) (current : ParentId) (input : PreparationInput) (record : CommitRecord)
    (output : UndoOutput) : Prop :=
  CommitSpec admission record.transition.plan.binding.parent input record ∧ UndoEpochEligible current record ∧
    ¬ generationExhausted current ∧ output.changes = reverseChanges record.transition.plan.changes ∧
      output.restored =
        { network := record.transition.plan.binding.parent.network
          blockHash := record.transition.plan.binding.parent.blockHash
          height := record.transition.plan.binding.parent.height
          commitment := record.transition.plan.binding.parent.commitment
          generation := current.generation + 1 }

end Zcash.Chain.Seeded
