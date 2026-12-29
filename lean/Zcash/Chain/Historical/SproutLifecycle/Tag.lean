module

public import Zcash.Chain.Historical.SproutProofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open SproutSource (Occurrence)

/-- The source occurrence of a leaf is independent of where an interstitial
lineage places it. `globalIndex` always counts from the branch's empty tree. -/
structure TaggedLeaf where
  edge : Edge
  site : Occurrence
  slot : Fin 2
  globalIndex : Nat

/-- Commitment bytes are read from the original occurrence, not stored a
second time on the tag. -/
def TaggedLeaf.commitment (tag : TaggedLeaf) : Hash32 :=
  if tag.slot = 0 then tag.site.description.scalars.commitments.1
  else tag.site.description.scalars.commitments.2

def Edge.sproutSites (edge : Edge) : List Occurrence :=
  SproutSource.fromOriginal edge.result.commitments.projection

def tagPair (edge : Edge) (site : Occurrence) (globalStart : Nat) : List TaggedLeaf :=
  [⟨edge, site, 0, globalStart⟩, ⟨edge, site, 1, globalStart + 1⟩]

@[simp] theorem tagPair_commitments (edge : Edge) (site : Occurrence) (globalStart : Nat) :
    (tagPair edge site globalStart).map TaggedLeaf.commitment = site.leaves := by
  simp [tagPair, TaggedLeaf.commitment, Occurrence.leaves]

/-- Use the global count at the start of this segment, even if a trace
processes a row using an older anchor or an interstitial tree. -/
def tagOutputs (edge : Edge) : Nat → List Occurrence → List TaggedLeaf
  | _, [] => []
  | start, site :: rest => tagPair edge site start ++ tagOutputs edge (start + 2) rest

@[simp] theorem tagOutputs_commitments (edge : Edge) (start : Nat) (sites : List Occurrence) :
    (tagOutputs edge start sites).map TaggedLeaf.commitment = SproutSource.leaves sites := by
  induction sites generalizing start with
  | nil => rfl
  | cons site rest ih => simp [tagOutputs, ih, Occurrence.leaves, SproutSource.leaves]

theorem tagOutputs_get {edge : Edge} {start j : Nat} {sites : List Occurrence} {site : Occurrence}
    (siteAt : sites[j]? = some site) (slot : Fin 2) :
    (tagOutputs edge start sites)[2 * j + slot.val]? =
      some ⟨edge, site, slot, start + 2 * j + slot.val⟩ := by
  induction sites generalizing start j with
  | nil => simp at siteAt
  | cons head rest ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at siteAt
      subst site
      refine Fin.cases rfl (fun tail => ?_) slot
      have zero : tail = 0 := Subsingleton.elim _ _
      subst tail
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at siteAt
      have index : 2 * (j + 1) + slot.val = (2 * j + slot.val) + 2 := by omega
      have coordinate : start + 2 * (j + 1) + slot.val = (start + 2) + 2 * j + slot.val := by omega
      simp only [index, coordinate, tagOutputs, tagPair, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      exact ih siteAt

/-- An indexed leaf of a block segment names an original row and either its
first or its second slot; this does not use equality of commitments. -/
theorem tagOutputs_original {edge : Edge} {start k : Nat} {sites : List Occurrence} {tag : TaggedLeaf}
    (indexed : (tagOutputs edge start sites)[k]? = some tag) :
    ∃ j, sites[j]? = some tag.site ∧ tag.edge = edge ∧ k = 2 * j + tag.slot.val ∧
      tag.globalIndex = start + k := by
  induction sites generalizing start k with
  | nil => simp [tagOutputs] at indexed
  | cons site rest ih =>
    cases k with
    | zero =>
      simp [tagOutputs, tagPair] at indexed
      subst tag
      exact ⟨0, rfl, rfl, rfl, by simp⟩
    | succ k =>
      cases k with
      | zero =>
        simp [tagOutputs, tagPair] at indexed
        subst tag
        exact ⟨0, rfl, rfl, rfl, rfl⟩
      | succ k =>
        have old := ih (start := start + 2) (k := k) (by simpa [tagOutputs, tagPair] using indexed)
        obtain ⟨j, siteAt, source, pos, coord⟩ := old
        exact ⟨j + 1, siteAt, source, by omega, by omega⟩

end Zcash.Chain.Historical.Branch
