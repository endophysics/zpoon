module

public import Zcash.Chain.Historical.SproutLifecycle.Assignment
public import Zcash.Chain.Historical.SproutLifecycle.Lineage
public import Zcash.Pools.Sprout.Statement.Agreement
public import Zcash.Pools.Sprout.Statement.Path

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical
open Zcash.Pools.Sprout Zcash.Pools.Sprout.Statement

/-- The selected leaf at the authentication path's local position, not a
search for equal commitment bytes. Its tag carries a distinct global index. -/
structure SproutCreatorAt {path blockIndex edge rowIndex site}
    (lineage : SelectedLineage path blockIndex edge rowIndex site)
    (old : OldNote) (tag : TaggedLeaf) : Prop where
  position : lineage.tags[old.path.position.val]? = some tag
  commitment : old.note.commitment = tag.commitment

theorem SproutCreatorAt.created {path blockIndex edge rowIndex site lineage old tag}
    (creator : @SproutCreatorAt path blockIndex edge rowIndex site lineage old tag) : tag.Created path :=
  lineage.created creator.position

/-- An enforced old path either names the tagged creator at its indexed
position or exhibits the precise compression or zero-leaf event. -/
inductive SproutOrigin {path blockIndex edge rowIndex site}
    (lineage : SelectedLineage path blockIndex edge rowIndex site)
    (old : OldNote) : Prop where
  | creator {tag : TaggedLeaf} (atPosition : SproutCreatorAt lineage old tag)
  | collision (event : PathCollision old.path old.note.commitment (lineage.tags.map TaggedLeaf.commitment))
  | unfilled (absent : lineage.tags[old.path.position.val]? = none)
      (preimage : old.note.commitment = NoteTree.uncommitted)

def SproutPathWaiver (old : OldNote) : Prop := old.note.value = 0 ∧ old.enforcePath = false

theorem SproutAssignment.origin {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex)
    (lineage : SelectedLineage path blockIndex selected.call.edge rowIndex selected.call.row.site)
    (slot : Slot) (enforced : (selected.witness.old slot).enforcePath = true) :
    SproutOrigin lineage (selected.witness.old slot) := by
  have interp := lineage.interprets
  change NoteTree.Interprets lineage.row.input.state.root lineage.row.input.state.frontier
    lineage.row.input.state.leafCount (lineage.tags.map TaggedLeaf.commitment) at interp
  rw [lineage.root] at interp
  have anchor : selected.call.row.input.inputs.anchor = selected.call.row.site.description.scalars.anchor :=
    congrArg JoinSplitPlan.PublicInputs.anchor selected.call.checked.source.2.1
  rw [← anchor] at interp
  cases selected.holds.pathOutcome slot interp enforced with
  | indexed atPosition =>
    obtain ⟨_, indexed, commitment, _, _⟩ := lineage.creatorAt atPosition
    exact .creator ⟨indexed, commitment.symm⟩
  | collision event => exact .collision event
  | unfilled absent preimage =>
    rw [List.getElem?_map] at absent
    cases indexed : lineage.tags[(selected.witness.old slot).path.position.val]? with
    | none => exact .unfilled indexed preimage
    | some tag => simp [indexed] at absent

theorem SproutAssignment.originOrWaiver {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex)
    (lineage : SelectedLineage path blockIndex selected.call.edge rowIndex selected.call.row.site) (slot : Slot) :
    SproutOrigin lineage (selected.witness.old slot) ∨ SproutPathWaiver (selected.witness.old slot) := by
  cases enforced : (selected.witness.old slot).enforcePath with
  | true => exact .inl (selected.origin lineage slot enforced)
  | false =>
    refine .inr ⟨?_, enforced⟩
    by_contra valued
    have must := selected.holds.enforcement slot valued
    rw [enforced] at must
    cases must

/-- No creator or membership conclusion is assumed by these exclusions:
only the named compression event and the uncommitted-leaf preimage are
ruled out. Optional enforcement at zero value uses the same theorem. -/
theorem SproutAssignment.creator {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex)
    (lineage : SelectedLineage path blockIndex selected.call.edge rowIndex selected.call.row.site)
    (slot : Slot) (enforced : (selected.witness.old slot).enforcePath = true)
    (noCollision : ¬ PathCollision (selected.witness.old slot).path
      (selected.witness.old slot).note.commitment (lineage.tags.map TaggedLeaf.commitment))
    (notUncommitted : (selected.witness.old slot).note.commitment ≠ NoteTree.uncommitted) :
    ∃ tag, SproutCreatorAt lineage (selected.witness.old slot) tag := by
  cases selected.origin lineage slot enforced with
  | creator found => exact ⟨_, found⟩
  | collision event => exact (noCollision event).elim
  | unfilled _ preimage => exact (notUncommitted preimage).elim

/-- The originally tagged slot of the exact selected creator proof. The
creator may have a different proof revision and signature adapter. -/
structure SproutCreatorAssignment {native circuit sha512 blake path blockIndex rowIndex}
    (tag : TaggedLeaf) (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex) : Prop where
  edge : selected.call.edge = tag.edge
  site : selected.call.row.site = tag.site

theorem SproutCreatorAssignment.commitment {native circuit sha512 blake path blockIndex rowIndex}
    {tag : TaggedLeaf} {selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex}
    (atCreator : SproutCreatorAssignment tag selected) :
    commitmentAt selected.call.row.input.inputs tag.slot = tag.commitment := by
  rw [selected.call.checked.source.2.1, atCreator.site]
  rfl

theorem SproutCreatorAssignment.opening {native circuit sha512 blake path blockIndex rowIndex}
    {tag : TaggedLeaf} {selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex}
    (atCreator : SproutCreatorAssignment tag selected) {old : Note} (same : old.commitment = tag.commitment) :
    old = selected.witness.new tag.slot ∨ old.CommitmentCollision (selected.witness.new tag.slot) :=
  selected.holds.opening_eq_or_collision tag.slot old (same.trans atCreator.commitment.symm)

/-- Edge and row equality follow from the indexed lookups, not from a root,
digest or commitment comparison. -/
theorem SproutAssignments.creatorAt {native circuit sha512 blake path i j} {tag : TaggedLeaf}
    (assignments : SproutAssignments native circuit sha512 blake path)
    (edgeAt : path.records.reverse[i]? = some tag.edge)
    (rowAt : (SproutSource.fromOriginal tag.edge.result.commitments.projection)[j]? = some tag.site) :
    SproutCreatorAssignment tag (assignments i j ⟨tag.edge, tag.site, edgeAt, rowAt⟩) := by
  let selected := assignments i j ⟨tag.edge, tag.site, edgeAt, rowAt⟩
  have edge : selected.call.edge = tag.edge := Option.some.inj (selected.call.edgeAt.symm.trans edgeAt)
  have indexed := selected.call.rowAt
  rw [edge] at indexed
  exact ⟨edge, Option.some.inj (indexed.symm.trans rowAt)⟩

/-- Read the original creator coordinate and use the same branch-wide
assignment function as the spend. -/
theorem TaggedLeaf.Created.assignmentAt {native circuit sha512 blake path} {tag : TaggedLeaf}
    (created : tag.Created path) (assignments : SproutAssignments native circuit sha512 blake path) :
    ∃ (i j : Nat) (original : SproutOriginalAt path i j), SproutCreatorAssignment tag (assignments i j original) := by
  obtain ⟨i, j, edgeAt, rowAt, _⟩ := created.original
  exact ⟨i, j, _, assignments.creatorAt edgeAt rowAt⟩

theorem SproutCreatorAt.opening {native circuit sha512 blake path blockIndex edge rowIndex site lineage old tag}
    (creator : @SproutCreatorAt path blockIndex edge rowIndex site lineage old tag)
    (assignments : SproutAssignments native circuit sha512 blake path) :
    ∃ (i j : Nat) (original : SproutOriginalAt path i j),
      let selected := assignments i j original
      SproutCreatorAssignment tag selected ∧
        (old.note = selected.witness.new tag.slot ∨ old.note.CommitmentCollision (selected.witness.new tag.slot)) := by
  obtain ⟨i, j, original, atCreator⟩ := creator.created.assignmentAt assignments
  exact ⟨i, j, original, atCreator, atCreator.opening creator.commitment⟩

/-- Select the creator proof in the actual earlier block or earlier row of
this transaction. A same-block input cannot use a different transaction's
private intermediate, a later row, or its own outputs. -/
theorem SproutCreatorAt.openingSource {native circuit sha512 blake path blockIndex edge rowIndex site lineage old tag}
    (creator : @SproutCreatorAt path blockIndex edge rowIndex site lineage old tag)
    (assignments : SproutAssignments native circuit sha512 blake path) :
    ∃ (i j : Nat) (original : SproutOriginalAt path i j),
      let selected := assignments i j original
      (i < blockIndex ∨ (i = blockIndex ∧ j < rowIndex ∧
        tag.site.txIndex = site.txIndex ∧ tag.site.joinSplitIndex < site.joinSplitIndex)) ∧
      SproutCreatorAssignment tag selected ∧
        (old.note = selected.witness.new tag.slot ∨ old.note.CommitmentCollision (selected.witness.new tag.slot)) := by
  rcases lineage.creatorSource creator.position with ⟨i, earlier, atEdge⟩ |
    ⟨j, earlier, sameEdge, atRow, sameTx, earlierJoinSplit⟩
  · obtain ⟨_, j, _, atRow, _⟩ := creator.created.original
    have selected := assignments.creatorAt atEdge atRow
    exact ⟨i, j, _, .inl earlier, selected, selected.opening creator.commitment⟩
  · have atEdge : path.records.reverse[blockIndex]? = some tag.edge := sameEdge.symm ▸ lineage.edgeAt
    have atRow : (SproutSource.fromOriginal tag.edge.result.commitments.projection)[j]? = some tag.site :=
      sameEdge ▸ atRow
    have selected := assignments.creatorAt atEdge atRow
    exact ⟨blockIndex, j, _, .inr ⟨rfl, earlier, sameTx, earlierJoinSplit⟩,
      selected, selected.opening creator.commitment⟩

end Zcash.Chain.Historical.Branch
