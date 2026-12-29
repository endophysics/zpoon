module

public import Zcash.Chain.Historical.SproutLifecycle.Tag

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical
open SproutConstruction (TreeInterprets)

/-- The block segment uses this very occurrence's parent count. -/
def Edge.sproutTags (edge : Edge) : List TaggedLeaf :=
  tagOutputs edge edge.before.sprout.current.leafCount edge.sproutSites

/-- All original outputs in installation order, including repeated bytes. -/
def Path.sproutTags (path : Path) : List TaggedLeaf :=
  path.records.reverse.flatMap Edge.sproutTags

@[simp] theorem Edge.sproutTags_commitments (edge : Edge) :
    edge.sproutTags.map TaggedLeaf.commitment = edge.result.sproutLeaves :=
  tagOutputs_commitments _ _ _

@[simp] theorem Path.sproutTags_commitments (path : Path) :
    path.sproutTags.map TaggedLeaf.commitment = path.sproutLeaves := by
  simp [Path.sproutTags, Path.sproutLeaves, List.map_flatMap]

theorem Path.sproutTags_step (parent : Path) (edge : Edge) :
    (Path.mk edge.after (edge :: parent.records)).sproutTags = parent.sproutTags ++ edge.sproutTags := by
  simp [Path.sproutTags, List.flatMap_append]

theorem SproutHistory.currentTagLineage {p script path} (prior : SproutHistory p script path) :
    TreeInterprets path.state.sprout.current (path.sproutTags.map TaggedLeaf.commitment) := by
  rw [path.sproutTags_commitments]
  exact prior.interprets.current

theorem SproutHistory.sproutTags_count {p script path} (prior : SproutHistory p script path) :
    path.state.sprout.current.leafCount = path.sproutTags.length := by
  obtain ⟨_, _, _, _, count⟩ := prior.currentTagLineage
  simpa only [List.length_map] using count

/-- Split at an original chronological index. The earlier records belong to
the actual parent of the indexed edge, not to another state with equal roots. -/
theorem SproutHistory.edgeCutAt {p script path} (prior : SproutHistory p script path)
    {i : Nat} {edge : Edge} (indexed : path.records.reverse[i]? = some edge) :
    ∃ (parent : Path) (later : List Edge), SproutHistory p script parent ∧ parent.state = edge.before ∧
      path.records.reverse = parent.records.reverse ++ edge :: later ∧ parent.records.reverse.length = i := by
  induction prior with
  | genesis => simp at indexed
  | @step parent issued source result older _ _ ih =>
    simp only [List.reverse_cons] at indexed ⊢
    by_cases inParent : i < parent.records.reverse.length
    · rw [List.getElem?_append_left inParent] at indexed
      obtain ⟨base, later, history, state, records, length⟩ := ih indexed
      exact ⟨base, later ++ [⟨issued, source, parent.state, result⟩], history, state,
        by rw [records, List.append_assoc, List.cons_append], length⟩
    · have bound := (List.getElem?_eq_some_iff.mp indexed).1
      simp only [List.length_append, List.length_cons, List.length_nil] at bound
      have last : i = parent.records.reverse.length := by omega
      subst i
      have eq := Option.some.inj (List.getElem?_concat_length.symm.trans indexed)
      subst edge
      exact ⟨parent, [], older, rfl, rfl, rfl⟩

theorem SproutHistory.edgeParentAt {p script path} (prior : SproutHistory p script path)
    {i : Nat} {edge : Edge} (indexed : path.records.reverse[i]? = some edge) :
    ∃ parent, SproutHistory p script parent ∧ parent.state = edge.before ∧
      parent.records.reverse = path.records.reverse.take i := by
  obtain ⟨parent, later, history, state, records, length⟩ := prior.edgeCutAt indexed
  exact ⟨parent, history, state, by rw [records, ← length, List.take_left]⟩

/-- The leaf at the tagged global index belongs to the original row of the
indexed chronological edge. Both indices are branch-relative. -/
structure TaggedLeaf.Created (tag : TaggedLeaf) (path : Path) : Prop where
  indexed : path.sproutTags[tag.globalIndex]? = some tag
  original : ∃ (edgeIndex siteIndex : Nat),
    path.records.reverse[edgeIndex]? = some tag.edge ∧
    tag.edge.sproutSites[siteIndex]? = some tag.site ∧
    tag.globalIndex = tag.edge.before.sprout.current.leafCount + 2 * siteIndex + tag.slot.val

theorem SproutHistory.createdTag {p script path} (prior : SproutHistory p script path)
    {i j : Nat} {edge : Edge} {site : SproutSource.Occurrence}
    (edgeAt : path.records.reverse[i]? = some edge) (siteAt : edge.sproutSites[j]? = some site)
    (slot : Fin 2) :
    (TaggedLeaf.mk edge site slot (edge.before.sprout.current.leafCount + 2 * j + slot.val)).Created path := by
  refine ⟨?_, i, j, edgeAt, siteAt, rfl⟩
  obtain ⟨parent, later, history, state, records, _⟩ := prior.edgeCutAt edgeAt
  have offset : parent.sproutTags.length = edge.before.sprout.current.leafCount :=
    history.sproutTags_count.symm.trans (congrArg (fun s => s.sprout.current.leafCount) state)
  change path.sproutTags[edge.before.sprout.current.leafCount + 2 * j + slot.val]? = _
  simp only [Path.sproutTags, records, List.flatMap_append, List.flatMap_cons]
  have within : 2 * j + slot.val < edge.sproutTags.length :=
    (List.getElem?_eq_some_iff.mp (tagOutputs_get (edge := edge)
      (start := edge.before.sprout.current.leafCount) siteAt slot)).1
  rw [List.getElem?_append_right (by change parent.sproutTags.length ≤ _; omega)]
  have sub : edge.before.sprout.current.leafCount + 2 * j + slot.val - parent.sproutTags.length =
      2 * j + slot.val := by omega
  change (edge.sproutTags ++ later.flatMap Edge.sproutTags)[edge.before.sprout.current.leafCount +
    2 * j + slot.val - parent.sproutTags.length]? = _
  rw [sub, List.getElem?_append_left within]
  exact tagOutputs_get siteAt slot

private theorem indexed_original {p script path} (prior : SproutHistory p script path)
    {k : Nat} {tag : TaggedLeaf} (atTag : path.sproutTags[k]? = some tag) :
    k = tag.globalIndex ∧ ∃ (i j : Nat),
      path.records.reverse[i]? = some tag.edge ∧ tag.edge.sproutSites[j]? = some tag.site ∧
        tag.globalIndex = tag.edge.before.sprout.current.leafCount + 2 * j + tag.slot.val := by
  induction prior with
  | genesis => simp [Path.sproutTags] at atTag
  | @step parent issued source result older _ _ ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    change (Path.mk edge.after (edge :: parent.records)).sproutTags[k]? = some tag at atTag
    rw [Path.sproutTags_step] at atTag
    simp only [List.reverse_cons]
    by_cases earlier : k < parent.sproutTags.length
    · rw [List.getElem?_append_left earlier] at atTag
      obtain ⟨coordinate, i, j, edgeAt, siteAt, global⟩ := ih atTag
      have within := (List.getElem?_eq_some_iff.mp edgeAt).1
      exact ⟨coordinate, i, j, (List.getElem?_append_left within).trans edgeAt, siteAt, global⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at atTag
      have offset : edge.before.sprout.current.leafCount = parent.sproutTags.length := older.sproutTags_count
      obtain ⟨j, siteAt, eq, localIndex, coordinate⟩ := tagOutputs_original atTag
      refine ⟨by omega, parent.records.reverse.length, j, ?_, eq.symm ▸ siteAt, ?_⟩
      · rw [eq]
        exact List.getElem?_concat_length
      · rw [eq]
        omega

theorem SproutHistory.createdOfIndexed {p script path} (prior : SproutHistory p script path)
    {k : Nat} {tag : TaggedLeaf} (atTag : path.sproutTags[k]? = some tag) : tag.Created path := by
  obtain ⟨rfl, original⟩ := indexed_original prior atTag
  exact ⟨atTag, original⟩

theorem SproutHistory.tagIndex {p script path} (prior : SproutHistory p script path)
    {k : Nat} {tag : TaggedLeaf} (atTag : path.sproutTags[k]? = some tag) : tag.globalIndex = k :=
  (indexed_original prior atTag).1.symm

theorem Suffix.sproutChronology {base fresh tip} (suffix : Suffix base fresh tip) :
    tip.records.reverse = base.records.reverse ++ fresh := by
  induction suffix with
  | here => simp
  | next _ ih => simp [ih, List.append_assoc]

theorem Suffix.sproutTagPrefix {base fresh tip} (suffix : Suffix base fresh tip) :
    tip.sproutTags = base.sproutTags ++ fresh.flatMap Edge.sproutTags := by
  simp only [Path.sproutTags, suffix.sproutChronology, List.flatMap_append]

/-- A retained creator stays at its original index on extension of its own
cut. Two unrelated branches do not share the certificate merely by root. -/
theorem TaggedLeaf.Created.extend {tag : TaggedLeaf} {base fresh tip} (creator : tag.Created base)
    (suffix : Suffix base fresh tip) : tag.Created tip := by
  obtain ⟨indexed, i, j, edgeAt, siteAt, position⟩ := creator
  constructor
  · rw [suffix.sproutTagPrefix, List.getElem?_append_left (List.getElem?_eq_some_iff.mp indexed).1]
    exact indexed
  · refine ⟨i, j, ?_, siteAt, position⟩
    rw [suffix.sproutChronology, List.getElem?_append_left (List.getElem?_eq_some_iff.mp edgeAt).1]
    exact edgeAt

end Zcash.Chain.Historical.Branch
