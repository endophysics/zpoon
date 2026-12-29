module

public import Zcash.Chain.Historical.SproutLifecycle

@[expose] public section

namespace Downstream.SproutLifecycle

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Pools.Sprout.Statement

/-- Read one original old slot, including the zero-value waiver branch. A
second slot on the same retained path cannot insert the same concrete
preimage. The conservation and installed accounting come from the very
witness whose path and insertion were examined. -/
theorem oldSlot {p script native circuit sha512 path i j k l}
    (ctx : SproutLifecycle p script native circuit sha512 path)
    (original : SproutOriginalAt path i j) (another : SproutOriginalAt path k l)
    (slot otherSlot : Slot) (distinct : (i, j, slot) ≠ (k, l, otherSlot)) :
    let selected := ctx.assignments i j original
    let other := ctx.assignments k l another
    ∃ lineage : SelectedLineage path i selected.call.edge j selected.call.row.site,
      (SproutOrigin lineage (selected.witness.old slot) ∨ SproutPathWaiver (selected.witness.old slot)) ∧
      SproutOldSlotEffects selected slot ∧
      SproutNullifierInsertion selected.call.edge.before selected.call.edge.result
        (SproutNullifiers.index j slot) (nullifierAt selected.call.row.input.inputs slot) ∧
      SproutAssignmentEffects selected ∧
      ((selected.witness.old slot).secret, (selected.witness.old slot).note.rho) ≠
        ((other.witness.old otherSlot).secret, (other.witness.old otherSlot).note.rho) := by
  let selected := ctx.assignments i j original
  let other := ctx.assignments k l another
  obtain ⟨lineage, origin, old, insertion, economics⟩ := selected.consume ctx.history slot
  refine ⟨lineage, origin, old, insertion, economics, ?_⟩
  intro same
  exact selected.no_repeat other ctx.history slot otherSlot distinct (congrArg Prod.fst same) (congrArg Prod.snd same)

/-- The locally checked signature specialization needs no native signature
meaning. Its proof-only provider and circuit assumptions still belong to
this exact call, including when it selects a historical proof revision. -/
theorem localOldSlot {p script native circuit deployment path i j}
    (history : SproutHistory p script path) (call : SproutProofAt p.blake path i j)
    (provider : JoinSplitProofProvider native call.edge.before call.edge.source.raw call.edge.result)
    (localChecked : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (extraction : call.row.Extracts native circuit) (correspondence : call.row.CircuitCorrespondence circuit)
    (slot : Slot) :
    ∃ selected : SproutAssignment native circuit Ed25519.concreteSha512 p.blake path i j,
      selected.call = call ∧ selected.adapter = deployment.adapter call.edge.result.prepared.era ∧
      ∃ lineage : SelectedLineage path i selected.call.edge j selected.call.row.site,
        (SproutOrigin lineage (selected.witness.old slot) ∨ SproutPathWaiver (selected.witness.old slot)) ∧
        SproutAssignmentEffects selected := by
  obtain ⟨selected, exactCall, profile⟩ :=
    call.assignFromLocal history provider localChecked extraction correspondence
  obtain ⟨lineage, origin, _, _, effects⟩ := selected.consume history slot
  exact ⟨selected, exactCall, profile, lineage, origin, effects⟩

/-- On the successful origin branch of an enforced path through an owning
parent anchor, use the older proof's own hidden assignment, without treating
an accepted spender as a proof of historical creator extraction. -/
theorem olderOpening {p script native circuit sha512 path i j slot tag}
    (ctx : SproutLifecycle p script native circuit sha512 path) (original : SproutOriginalAt path i j)
    {lineage : SelectedLineage path i (ctx.assignments i j original).call.edge j
      (ctx.assignments i j original).call.row.site}
    (parentAnchor : lineage.row.origin = .parent)
    (creator : SproutCreatorAt lineage ((ctx.assignments i j original).witness.old slot) tag) :
    tag.globalIndex = ((ctx.assignments i j original).witness.old slot).path.position.val ∧
      ∃ (older row : Nat) (created : SproutOriginalAt path older row),
        let note := ((ctx.assignments i j original).witness.old slot).note
        let assigned := ctx.assignments older row created
        older < i ∧ SproutCreatorAssignment tag assigned ∧
          (note = assigned.witness.new tag.slot ∨ note.CommitmentCollision (assigned.witness.new tag.slot)) := by
  obtain ⟨position, older, strictlyOlder, edgeAt⟩ := lineage.parentCreatorAt ctx.history parentAnchor creator.position
  obtain ⟨_, row, _, rowAt, _⟩ := creator.created.original
  have assigned := ctx.assignments.creatorAt edgeAt rowAt
  exact ⟨position, older, row, _, strictlyOlder, assigned, assigned.opening creator.commitment⟩

end Downstream.SproutLifecycle
