module

public import Zcash.Chain.Historical.SproutLifecycle.Anchor
public import Zcash.Chain.Historical.SproutJoinSplit

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open MixedBlockValidation (CheckedJoinSplit JoinSplitEffects)

/-- Use the cache found at the indexed edge's own parent. Neither the tip's
anchor map nor an unrelated path is supplied as provenance. -/
theorem SproutHistory.edgeAnchorLineage {p script path} (prior : SproutHistory p script path)
    {i : Nat} {edge : Edge} (edgeAt : path.records.reverse[i]? = some edge)
    {root : Hash32} {tree : TreeState} (found : edge.before.sprout.anchors[root]? = some tree) :
    ∃ (parent : Path) (tags : List TaggedLeaf), SproutHistory p script parent ∧ parent.state = edge.before ∧
      parent.records.reverse = path.records.reverse.take i ∧ AnchorLineage parent tree tags := by
  obtain ⟨parent, history, state, cut⟩ := prior.edgeParentAt edgeAt
  obtain ⟨tags, lineage⟩ := history.anchorLineage (state.symm ▸ found)
  exact ⟨parent, tags, history, state, cut, lineage⟩

/-- An original creator in this chronological cut remains at the same global
and block indices on the full path, strictly before the cut boundary. -/
theorem TaggedLeaf.Created.liftBefore {tag : TaggedLeaf} {parent path : Path} {limit : Nat}
    (created : tag.Created parent) (cut : parent.records.reverse = path.records.reverse.take limit) :
    tag.Created path ∧ ∃ (edgeIndex siteIndex : Nat), edgeIndex < limit ∧
      path.records.reverse[edgeIndex]? = some tag.edge ∧ tag.edge.sproutSites[siteIndex]? = some tag.site := by
  obtain ⟨indexed, i, j, edgeAt, siteAt, coordinate⟩ := created
  have records : path.records.reverse = parent.records.reverse ++ path.records.reverse.drop limit := by
    rw [cut, List.take_append_drop]
  have tags : path.sproutTags = parent.sproutTags ++ (path.records.reverse.drop limit).flatMap Edge.sproutTags := by
    unfold Path.sproutTags
    conv_lhs => rw [records, List.flatMap_append]
  have within := (List.getElem?_eq_some_iff.mp edgeAt).1
  have atEdge : path.records.reverse[i]? = some tag.edge := by
    conv_lhs => rw [records, List.getElem?_append_left within]
    exact edgeAt
  have earlier : i < limit := by
    rw [cut, List.length_take] at within
    omega
  refine ⟨⟨?_, i, j, atEdge, siteAt, coordinate⟩, i, j, earlier, atEdge, siteAt⟩
  rw [tags, List.getElem?_append_left (List.getElem?_eq_some_iff.mp indexed).1]
  exact indexed

theorem TaggedLeaf.Created.installedCommitment {path : Path} {tag : TaggedLeaf}
    (created : tag.Created path) : path.sproutLeaves[tag.globalIndex]? = some tag.commitment := by
  rw [← path.sproutTags_commitments, List.getElem?_map, created.indexed]
  rfl

/-- That tag's commitment is the exact original block's slot interval; it
is not taken from a provider output or a purported opening. -/
theorem TaggedLeaf.Created.commitmentBytes {p script path} {tag : TaggedLeaf}
    (created : tag.Created path) (prior : SproutHistory p script path) :
    (tag.site.description.commitmentSpan tag.slot).extract tag.edge.source.raw = tag.commitment.toWireBytes := by
  obtain ⟨_, j, edgeAt, siteAt, _⟩ := created.original
  have source := (prior.edgeSource (List.mem_reverse.mp (List.mem_of_getElem? edgeAt))).1
  obtain ⟨cm₀, cm₁, at₀, at₁, bytes₀, bytes₁⟩ :=
    SproutSource.mixed_leaf_bytes_at source.prepared.commitments.projection siteAt
  have leaves := SproutSource.leaves_at siteAt
  have first := Option.some.inj (at₀.symm.trans leaves.1)
  have second := Option.some.inj (at₁.symm.trans leaves.2)
  have slot : tag.slot = 0 ∨ tag.slot = 1 := by
    have bound := tag.slot.isLt
    rcases (show tag.slot.val = 0 ∨ tag.slot.val = 1 by omega) with zero | one
    · exact .inl (Fin.ext zero)
    · exact .inr (Fin.ext one)
  rcases slot with zero | one
  · simpa [TaggedLeaf.commitment, zero, first] using bytes₀
  · simpa [TaggedLeaf.commitment, one, second] using bytes₁

/-- Resolve the original creator's accepted inventory and effects without an
extraction premise. Opening that original proof is a separate step. -/
theorem TaggedLeaf.Created.checkedJoinSplit {p script path} {tag : TaggedLeaf}
    (created : tag.Created path) (prior : SproutHistory p script path) :
    ∃ tx row, row.site = tag.site ∧ CheckedJoinSplit p.blake tag.edge.result tx row ∧
      JoinSplitEffects tag.edge.before tag.edge.result tag.site := by
  obtain ⟨_, _, edgeAt, siteAt, _⟩ := created.original
  exact prior.checkedJoinSplit (List.mem_reverse.mp (List.mem_of_getElem? edgeAt)) (List.mem_of_getElem? siteAt)

end Zcash.Chain.Historical.Branch
