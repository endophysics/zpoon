module

public import Zcash.Chain.Historical.SproutLifecycle

@[expose] public section

namespace Downstream.SproutLifecycle

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical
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

/-- Use the checked original proof, not a native positive. Neither the
verifying key nor the endpoint supplies an opening or circuit theorem. -/
theorem localGroth16Slot {p script native circuit deployment path i j}
    (history : SproutHistory p script path) (call : SproutProofAt p.blake path i j)
    (key : Zcash.Primitives.Groth16.SelectedSproutKey)
    (ok : call.row.checkGroth16 key = .ok ())
    (signature : LocalJoinSplitAuthorization deployment p.blake call.edge.result)
    (extraction : call.row.LocalExtracts circuit) (correct : call.row.CircuitCorrespondence circuit)
    (slot : Slot) :
    ∃ selected : SproutAssignment native circuit Ed25519.concreteSha512 p.blake path i j,
      selected.call = call ∧
      call.row.proofSpan = JoinSplitPlan.Description.proofSpan call.row.site.description ∧
      ∃ lineage : SelectedLineage path i selected.call.edge j selected.call.row.site,
        (SproutOrigin lineage (selected.witness.old slot) ∨ SproutPathWaiver (selected.witness.old slot)) ∧
        SproutAssignmentEffects selected := by
  have verified := JoinSplitPlan.ProofCall.localGroth16_of_check ok
  have original := call.originalGroth16 history verified
  obtain ⟨selected, same, _⟩ := call.assignFromLocalGroth16 verified signature extraction correct
  obtain ⟨lineage, origin, _, _, effects⟩ := selected.consume history slot
  exact ⟨selected, same, original.proofSpan, lineage, origin, effects⟩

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

private theorem retainedOriginal {prior tip : Path} {edge : Edge} {i j}
    (extended : tip.records = edge :: prior.records) (old : SproutOriginalAt prior i j) :
    SproutOriginalAt tip i j := by
  obtain ⟨earlier, site, atEdge, atRow⟩ := old
  refine ⟨earlier, site, ?_, atRow⟩
  rw [extended, List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atEdge).1]
  exact atEdge

private theorem noNewCall {blake} {prior tip : Path} {edge : Edge} {i j}
    (extended : tip.records = edge :: prior.records)
    (empty : SproutSource.fromOriginal edge.result.commitments.projection = [])
    (fresh : tip.records.reverse.length - 1 ≤ i)
    (call : SproutProofAt blake tip i j) : False := by
  have atEdge := call.edgeAt
  rw [extended, List.reverse_cons] at atEdge fresh
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at fresh
  rw [List.getElem?_append_right fresh] at atEdge
  have same : call.edge = edge := List.mem_singleton.mp (List.mem_of_getElem? atEdge)
  have atRow := call.rowAt
  rw [same, empty, List.getElem?_nil] at atRow
  contradiction

/-- An actual proof in the retained history does not require an extraction
supplier when the one newly installed block contains no JoinSplits. -/
theorem extendWithoutJoinSplits {p script native circuit sha512 check c block edge i j}
    (sound : SproutCheckerRefines p script check)
    (ctx : SproutLifecycle p script native circuit sha512 c.active)
    (old : SproutOriginalAt c.active i j)
    (done : (switchM check c [] [block]).failure = none)
    (extended : (switchM check c [] [block]).published.active.records = edge :: c.active.records)
    (empty : SproutSource.fromOriginal edge.result.commitments.projection = []) :
    let tip := (switchM check c [] [block]).published.active
    Nonempty (SproutLifecycle p script native circuit sha512 tip) ∧ SproutOriginalAt tip i j := by
  obtain ⟨_, _, _, _, _, _, next, _⟩ := sound.publishLifecycle ctx done
    (fun fresh call => (noNewCall (prior := c.active) extended empty fresh call).elim)
  exact ⟨⟨next⟩, retainedOriginal extended old⟩

/-- The same empty-suffix obligation suffices after a failed switch retired
the old handles. The prior proof is still present at the original ordinal. -/
theorem recoverWithoutJoinSplits {p script native circuit sha512 check c badKeys badBlocks block edge i j}
    (sound : SproutCheckerRefines p script check)
    (ctx : SproutLifecycle p script native circuit sha512 c.active)
    (old : SproutOriginalAt c.active i j)
    (failed : (switchM check c badKeys badBlocks).failure ≠ none)
    (done : (switchM check (switchM check c badKeys badBlocks).published [] [block]).failure = none)
    (extended : (switchM check (switchM check c badKeys badBlocks).published [] [block]).published.active.records =
      edge :: c.active.records)
    (empty : SproutSource.fromOriginal edge.result.commitments.projection = []) :
    let recovered := (switchM check c badKeys badBlocks).published
    let tip := (switchM check recovered [] [block]).published.active
    c.generation < recovered.generation ∧ Nonempty (SproutLifecycle p script native circuit sha512 tip) ∧
      SproutOriginalAt tip i j := by
  obtain ⟨_, retired, next⟩ := sound.lifecycleAfterRecovery ctx failed done
    (fun fresh call => (noNewCall (prior := c.active) extended empty fresh call).elim)
  exact ⟨retired, next, retainedOriginal extended old⟩

end Downstream.SproutLifecycle
