module

public import Zcash.Experimental.NU8.Acceptance.State

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkCompare

/-- Logical constructor and element equality tests in an ordered list
comparison. Element comparisons are not assumed to be constant cost. -/
structure Run where
  equal : Bool
  constructors : Nat
  elements : Nat

def compare [DecidableEq α] : List α → List α → Run
  | [], [] => ⟨true, 1, 0⟩
  | [], _ :: _ => ⟨false, 1, 0⟩
  | _ :: _, [] => ⟨false, 1, 0⟩
  | a :: as, b :: bs =>
    if a = b then
      let r := compare as bs
      ⟨r.equal, r.constructors + 1, r.elements + 1⟩
    else ⟨false, 1, 1⟩

theorem compare_result [DecidableEq α] (a b : List α) :
    (compare a b).equal = decide (a = b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [compare, ih]
      · simp [compare, h]

theorem compare_bounds [DecidableEq α] (a b : List α) :
    (compare a b).constructors ≤ a.length + 1 ∧
    (compare a b).constructors ≤ b.length + 1 ∧
    (compare a b).elements ≤ a.length ∧
    (compare a b).elements ≤ b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [compare]
  | cons x xs ih =>
    cases b with
    | nil => simp [compare]
    | cons y ys =>
      simp only [compare, List.length_cons]
      split
      · have h := ih ys
        simp only at h ⊢
        omega
      · simp

/-- The entry-list coordinate of the production state comparison, including
unequal-length and late-mismatch prefixes. Other state coordinates and the
cost of comparing individual coins are intentionally separate. -/
theorem entries_result (a b : Zcash.Experimental.NU8.Acceptance.State) :
    (compare a.entries b.entries).equal = decide (a.entries = b.entries) :=
  compare_result _ _

end Zcash.Experimental.NU8.Resources.WalkCompare
