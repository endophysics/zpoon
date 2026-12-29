module

public import Zcash.Chain.Historical.SproutLifecycle.Assignment
public import Zcash.Chain.Historical.SproutLifecycle.History

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation
open Zcash.Pools.Sprout.Statement
open SproutConstruction (PlanSource Result TraceRow TreeExtension)

/-- The selected contribution to the block's installed monetary and state
fold. Conservation includes both old slots, both new slots, both public
terms, and the bound on their common sum. The exact trace row is selected by
its flat source ordinal, while the global append remains in `installed.fold`. -/
structure SproutAssignmentEffects {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex) : Prop where
  installed : JoinSplitEffects selected.call.edge.before selected.call.edge.result selected.call.row.site
  balance : Balance selected.call.row.input.inputs selected.witness
  hiddenDelta : selected.witness.hiddenDelta = selected.call.row.site.description.fields.vpubOld -
    selected.call.row.site.description.fields.vpubNew
  commitments : selected.call.row.site.leaves =
    [(selected.witness.new 0).commitment, (selected.witness.new 1).commitment]
  indexedTrace : ∃ (built : Result) (row : TraceRow),
    PlanSource selected.call.edge.result.checked.scope built ∧
      selected.call.edge.result.after.sprout.current = built.current ∧
      selected.call.edge.result.completion.trace = built.trace ∧
      built.rows[rowIndex]? = some row ∧ row.source = selected.call.row.site ∧
      TreeExtension row.input selected.call.row.site.leaves row.output

theorem SproutAssignment.effects {native circuit sha512 p script path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) : SproutAssignmentEffects selected := by
  have source := selected.call.source history
  have exactInputs := selected.call.checked.source.2.1
  have effects := source.joinSplitEffects (history.edgeBeforeInvariant selected.call.retained)
    (List.mem_of_getElem? selected.call.rowAt)
  have hidden := selected.holds.balance.hiddenDelta
  rw [exactInputs, effects.publicDelta] at hidden
  have first := selected.holds.newCommitment 0
  have second := selected.holds.newCommitment 1
  rw [exactInputs] at first second
  refine ⟨effects, selected.holds.balance, hidden, ?_, ?_⟩
  · change [selected.call.row.site.description.scalars.commitments.1,
      selected.call.row.site.description.scalars.commitments.2] = _
    rw [show selected.call.row.site.description.scalars.commitments.1 = _ from first,
      show selected.call.row.site.description.scalars.commitments.2 = _ from second]
  · obtain ⟨built, modeled, current, trace, _⟩ := source.trace
    have indexed := selected.call.rowAt
    change (SproutSource.fromOriginal selected.call.edge.result.checked.scope.commitments.projection)[rowIndex]? =
      some selected.call.row.site at indexed
    rw [← modeled.rows_sources, List.getElem?_map] at indexed
    cases atRow : built.rows[rowIndex]? with
    | none => simp [atRow] at indexed
    | some row =>
      have same : row.source = selected.call.row.site := Option.some.inj (by simpa only [atRow, Option.map_some] using indexed)
      exact ⟨built, row, modeled, current, trace, atRow, same,
        same ▸ modeled.trace.each_extension (List.mem_of_getElem? atRow)⟩

/-- Installation of either exact new slot, at the global index computed from
the occurrence's actual parent current tree. The original raw commitment
interval and the same assignment's new note identify those installed bytes. -/
theorem SproutAssignment.installedOutput {native circuit sha512 p script path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 p.blake path blockIndex rowIndex)
    (history : SproutHistory p script path) (slot : Slot) :
    path.sproutLeaves[selected.call.edge.before.sprout.current.leafCount + 2 * rowIndex + slot.val]? =
      some (selected.witness.new slot).commitment ∧
    (selected.call.row.site.description.commitmentSpan slot).extract selected.call.edge.source.raw =
      (selected.witness.new slot).commitment.toWireBytes := by
  let tag : TaggedLeaf := ⟨selected.call.edge, selected.call.row.site, slot,
    selected.call.edge.before.sprout.current.leafCount + 2 * rowIndex + slot.val⟩
  have created : tag.Created path := history.createdTag selected.call.edgeAt selected.call.rowAt slot
  have commitment := selected.holds.newCommitment slot
  rw [selected.call.checked.source.2.1] at commitment
  change tag.commitment = (selected.witness.new slot).commitment at commitment
  exact ⟨created.installedCommitment.trans (congrArg some commitment),
    (created.commitmentBytes history).trans (congrArg _ commitment)⟩

/-- Waiving a zero-value membership clause does not waive any public
nullifier, address authority or MAC clause of the same original proof. -/
structure SproutOldSlotEffects {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex) (slot : Slot) : Prop where
  enforcement : (selected.witness.old slot).note.value ≠ 0 →
    (selected.witness.old slot).enforcePath = true
  nullifier : nullifierAt selected.call.row.input.inputs slot =
    prfNf (selected.witness.old slot).secret (selected.witness.old slot).note.rho
  authority : (selected.witness.old slot).note.addressKey = prfAddr (selected.witness.old slot).secret 0
  mac : macAt selected.call.row.input.inputs slot =
    prfMac (selected.witness.old slot).secret slot selected.call.row.input.inputs.hSig

theorem SproutAssignment.oldSlot {native circuit sha512 blake path blockIndex rowIndex}
    (selected : SproutAssignment native circuit sha512 blake path blockIndex rowIndex) (slot : Slot) :
    SproutOldSlotEffects selected slot :=
  ⟨selected.holds.enforcement slot, selected.holds.nullifierIntegrity slot,
    selected.holds.spendAuthority slot, selected.holds.nonMalleability slot⟩

end Zcash.Chain.Historical.Branch
