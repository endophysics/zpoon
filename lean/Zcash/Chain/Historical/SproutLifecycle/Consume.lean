module

public import Zcash.Chain.Historical.SproutLifecycle.Creator
public import Zcash.Chain.Historical.SproutLifecycle.Effects
public import Zcash.Chain.Historical.SproutLifecycle.Fresh

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation
open Zcash.Pools.Sprout.Statement

variable {native : HistoricalPrimitives} {circuit : JoinSplitPlan.CircuitModel}
  {sha512 : Ed25519.Sha512} {p : Interpreters} {script : ScriptLocal.Profile} {path : Path}

theorem SproutAssignment.insertion {blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) (slot : Slot) :
    SproutNullifierInsertion selected.call.edge.before selected.call.edge.result
      (SproutNullifiers.index rowIndex slot) (nullifierAt selected.call.row.input.inputs slot) := by
  rw [selected.call.checked.source.2.1, ← SproutNullifiers.atSlot_logicalInputs]
  exact (selected.call.source history).nullifier_insertion
    (history.edgeBeforeInvariant selected.call.retained) selected.call.rowAt slot

/-- The selected old slot has its original path outcome, live freshness,
installed nullifier and its own JoinSplit's hidden and public accounting.
All of these use the same assignment, including on the zero-value branch. -/
theorem SproutAssignment.consume {blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) (slot : Slot) :
    ∃ lineage : SelectedLineage path blockIndex selected.call.edge rowIndex selected.call.row.site,
      (SproutOrigin lineage (selected.witness.old slot) ∨ SproutPathWaiver (selected.witness.old slot)) ∧
      SproutOldSlotEffects selected slot ∧
      SproutNullifierInsertion selected.call.edge.before selected.call.edge.result
        (SproutNullifiers.index rowIndex slot) (nullifierAt selected.call.row.input.inputs slot) ∧
      SproutAssignmentEffects selected := by
  obtain ⟨lineage⟩ := history.selectedLineage selected.call.edgeAt selected.call.rowAt
  exact ⟨lineage, selected.originOrWaiver lineage slot, selected.oldSlot slot,
    selected.insertion history slot, selected.effects history⟩

/-- Equal selected public nullifiers can only be the same original old-slot
coordinate on this connected path. Slot, JoinSplit, transaction and block
boundaries use the same deterministic inventory result. -/
theorem SproutAssignment.slot_eq_of_nullifier {i j k l}
    (first : SproutAssignment native circuit sha512 p.blake path i j)
    (second : SproutAssignment native circuit sha512 p.blake path k l)
    (history : SproutHistory p script path) (a b : Slot)
    (same : nullifierAt first.call.row.input.inputs a = nullifierAt second.call.row.input.inputs b) :
    (i, j, a) = (k, l, b) := by
  rw [first.call.checked.source.2.1, second.call.checked.source.2.1,
    ← SproutNullifiers.atSlot_logicalInputs first.call.row.site first.call.row.hSig a,
    ← SproutNullifiers.atSlot_logicalInputs second.call.row.site second.call.row.hSig b] at same
  exact history.nullifier_coordinate_eq first.call.edgeAt first.call.rowAt a
    second.call.edgeAt second.call.rowAt b same

/-- Deterministic duplicate exclusion, not PRF injectivity. This needs both
concrete preimage components and does not compare mutually exclusive forks. -/
theorem SproutAssignment.no_repeat {i j k l}
    (first : SproutAssignment native circuit sha512 p.blake path i j)
    (second : SproutAssignment native circuit sha512 p.blake path k l)
    (history : SproutHistory p script path) (a b : Slot) (distinct : (i, j, a) ≠ (k, l, b))
    (secret : (first.witness.old a).secret = (second.witness.old b).secret)
    (rho : (first.witness.old a).note.rho = (second.witness.old b).note.rho) : False :=
  distinct (first.slot_eq_of_nullifier second history a b (first.holds.nullifier_eq_of_preimage second.holds a b secret rho))

/-- With two tagged origins at one original output, the one selected creator
assignment supplies both comparisons. At distinct old slots, the collision
with that creator opening or the address-PRF event is necessary: otherwise
opening and spend-authority agreement force an impossible repeat. -/
theorem SproutAssignments.same_creator_collision
    (assignments : SproutAssignments native circuit sha512 p.blake path)
    (history : SproutHistory p script path) {i j k l a b tag}
    (left : SproutOriginalAt path i j) (right : SproutOriginalAt path k l)
    {leftLineage : SelectedLineage path i (assignments i j left).call.edge j (assignments i j left).call.row.site}
    {rightLineage : SelectedLineage path k (assignments k l right).call.edge l (assignments k l right).call.row.site}
    (firstOrigin : SproutCreatorAt leftLineage ((assignments i j left).witness.old a) tag)
    (secondOrigin : SproutCreatorAt rightLineage ((assignments k l right).witness.old b) tag)
    (distinct : (i, j, a) ≠ (k, l, b)) :
    ∃ (u v : Nat) (original : SproutOriginalAt path u v),
      let creator := assignments u v original
      SproutCreatorAssignment tag creator ∧ SameCreatorCollision ((assignments i j left).witness.old a)
        ((assignments k l right).witness.old b) (creator.witness.new tag.slot) := by
  let first := assignments i j left
  let second := assignments k l right
  obtain ⟨u, v, original, atCreator⟩ := firstOrigin.created.assignmentAt assignments
  let creator := assignments u v original
  rcases first.holds.same_creator_or_collision second.holds creator.holds a b tag.slot
    (firstOrigin.commitment.trans atCreator.commitment.symm)
    (secondOrigin.commitment.trans atCreator.commitment.symm) with agree | event
  · exact (first.no_repeat second history a b distinct agree.sameSecret
      (congrArg Note.rho (agree.firstOpening.trans agree.secondOpening.symm))).elim
  · exact ⟨u, v, original, atCreator, event⟩

/-- Often the caller has opening and key consistency instead of collision
exclusions. The common creator fixes rho, but supplies no spending secret;
the key-consistency premise is explicit. -/
theorem SproutCreatorAssignment.no_consistent_repeat {i j k l u v tag}
    {first : SproutAssignment native circuit sha512 p.blake path i j}
    {second : SproutAssignment native circuit sha512 p.blake path k l}
    {creator : SproutAssignment native circuit sha512 p.blake path u v}
    (_atCreator : SproutCreatorAssignment tag creator)
    (history : SproutHistory p script path) (a b : Slot) (distinct : (i, j, a) ≠ (k, l, b))
    (agreement : SameCreatorAgreement (first.witness.old a) (second.witness.old b)
      (creator.witness.new tag.slot)) : False :=
  first.no_repeat second history a b distinct agreement.sameSecret
    (congrArg Note.rho (agreement.firstOpening.trans agreement.secondOpening.symm))

end Zcash.Chain.Historical.Branch
