module

public import Zcash.Chain.Historical.SproutLifecycle

@[expose] public section

namespace Downstream.SproutInterstitial

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

/-- Consume an indexed creator of a selected old slot. The interstitial case
follows the earlier original row of the same transaction, opens its actual
assignment, and distinguishes the input path's local position from the
installed output's global ordinal. The earlier row need not be adjacent. -/
theorem interstitialOpening {p script native circuit sha512 path i j slot tag}
    (ctx : SproutLifecycle p script native circuit sha512 path) (original : SproutOriginalAt path i j)
    {lineage : SelectedLineage path i (ctx.assignments i j original).call.edge j
      (ctx.assignments i j original).call.row.site}
    (creator : SproutCreatorAt lineage ((ctx.assignments i j original).witness.old slot) tag) :
    let spender := ctx.assignments i j original
    let old := spender.witness.old slot
    (∃ earlier, earlier < i ∧ path.records.reverse[earlier]? = some tag.edge) ∨
    ∃ (producer : Nat) (producerAt : SproutOriginalAt path i producer),
      let assigned := ctx.assignments i producer producerAt
      producer < j ∧ tag.site.txIndex = spender.call.row.site.txIndex ∧
      tag.site.joinSplitIndex < spender.call.row.site.joinSplitIndex ∧
      SproutCreatorAssignment tag assigned ∧
      lineage.tags[old.path.position.val]? = some tag ∧
      path.sproutLeaves[tag.globalIndex]? = some (assigned.witness.new tag.slot).commitment ∧
      (old.note = assigned.witness.new tag.slot ∨ old.note.CommitmentCollision (assigned.witness.new tag.slot)) := by
  let spender := ctx.assignments i j original
  rcases lineage.creatorSource creator.position with earlier | ⟨producer, earlier, edge, rowAt, tx, row⟩
  · exact .inl earlier
  · have edgeAt : path.records.reverse[i]? = some tag.edge := edge.symm ▸ spender.call.edgeAt
    have rowAtTag : (SproutSource.fromOriginal tag.edge.result.commitments.projection)[producer]? = some tag.site :=
      edge ▸ rowAt
    let producerAt : SproutOriginalAt path i producer := ⟨tag.edge, tag.site, edgeAt, rowAtTag⟩
    have assigned := ctx.assignments.creatorAt edgeAt rowAtTag
    have leaf := assigned.commitment.symm.trans ((ctx.assignments i producer producerAt).holds.newCommitment tag.slot)
    exact .inr ⟨producer, producerAt, earlier, tx, row, assigned, creator.position,
      creator.created.installedCommitment.trans (congrArg some leaf), assigned.opening creator.commitment⟩

end Downstream.SproutInterstitial
