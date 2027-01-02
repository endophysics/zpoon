import Ironwood.Snark.Keygen.CertificatePermutationRowsReplay

/-! A literal ordered tree for the replay certificate's sparse image witness. Its lookups
use the tree directly, rather than rebuilding an insertion-based map for each kernel check. -/

namespace Zcash.Snark.Keygen.PermutationRowsWitness

open PermutationRowsReplay

inductive Tree where
  | empty
  | node (key : ℕ) (value : Address) (left right : Tree)

/-- The ordered entries checked against the replayed assembly. -/
def Tree.entries : Tree → List (ℕ × Address)
  | .empty => []
  | .node k v left right => left.entries ++ (k, v) :: right.entries

/-- Every stored key is in the interval; each node strictly separates its children. -/
def Tree.ordered (lo hi : ℕ) : Tree → Bool
  | .empty => true
  | .node k _ left right =>
    decide (lo ≤ k ∧ k < hi) && left.ordered lo k && right.ordered (k + 1) hi

/-- Binary search of the literal sparse table. -/
def Tree.lookup (key : ℕ) : Tree → Option Address
  | .empty => none
  | .node k v left right =>
    if key < k then left.lookup key else if key = k then some v else right.lookup key

private theorem Tree.mem_bounds {tree : Tree} {lo hi : ℕ} (h : tree.ordered lo hi)
    {p : ℕ × Address} (hp : p ∈ tree.entries) : lo ≤ p.1 ∧ p.1 < hi := by
  induction tree generalizing lo hi with
  | empty => simp [entries] at hp
  | node k v left right ihl ihr =>
      simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [entries, List.mem_append, List.mem_cons] at hp
      rcases hp with hl | rfl | hr
      · have hb := ihl h.1.2 hl
        exact ⟨hb.1, hb.2.trans h.1.1.2⟩
      · exact h.1.1
      · have hb := ihr h.2 hr
        exact ⟨h.1.1.1.trans (Nat.le_succ k) |>.trans hb.1, hb.2⟩

private theorem Tree.find_none {tree : Tree} {lo hi i : ℕ} (h : tree.ordered lo hi)
    (hout : i < lo ∨ hi ≤ i) : tree.entries.find? (fun p => p.1 == i) = none := by
  apply List.find?_eq_none.mpr
  intro p hp
  have hb := Tree.mem_bounds h hp
  have hn : p.1 ≠ i := by omega
  simp [hn]

private theorem Tree.lookup_eq {tree : Tree} {lo hi : ℕ} (h : tree.ordered lo hi) (i : ℕ) :
    tree.lookup i = (tree.entries.find? (fun p => p.1 == i)).map Prod.snd := by
  induction tree generalizing lo hi with
  | empty => rfl
  | node k v left right ihl ihr =>
      simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [lookup, entries, List.find?_append, List.find?_cons]
      rcases lt_trichotomy i k with hl | rfl | hr
      · have hkey : (k == i) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [ite_eq_left hl, ihl h.1.2, Tree.find_none h.2 (Or.inl (by omega))]
        simp [hkey]
      · rw [Tree.find_none h.1.2 (Or.inr (Nat.le_refl i))]
        simp
      · have hkey : (k == i) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [Tree.find_none h.1.2 (Or.inr hr.le), ite_eq_right (by omega),
          ite_eq_right (by omega), ihr h.2]
        simp [hkey]

/-- A checked in-order traversal identifies the literal tree's lookup with the assembly map. -/
theorem Tree.lookup_eq_map {tree : Tree} {lo hi : ℕ} (h : tree.ordered lo hi)
    (m : Std.TreeMap ℕ Address) (hm : m.toList = tree.entries) (i : ℕ) :
    tree.lookup i = m[i]? := by
  rw [Tree.lookup_eq h, ← hm]
  have heq : (fun p : ℕ × Address => p.1 == i) = (fun p => compare p.1 i == .eq) := by
    funext p
    simp
  rw [heq]
  cases hf : m.toList.find? (fun p => compare p.1 i == .eq) with
  | none =>
      have hn := Std.TreeMap.find?_toList_eq_none_iff_not_mem.mp hf
      simp [Std.TreeMap.getElem?_eq_none hn]
  | some p =>
      exact (Std.TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp hf).2.symm

end Zcash.Snark.Keygen.PermutationRowsWitness
