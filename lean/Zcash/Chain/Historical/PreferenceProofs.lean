module

public import Zcash.Chain.Historical.PreferenceExec

@[expose] public section

namespace Zcash.Chain.Historical.Selection

variable {α : Type} {work rank : α → Nat}

theorem dominates_refl (a : α) : Dominates work rank a a := by
  exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem dominates_trans {a b c : α} (ab : Dominates work rank a b)
    (bc : Dominates work rank b c) : Dominates work rank a c := by
  rcases ab with ⟨hab, rab⟩
  rcases bc with ⟨hbc, rbc⟩
  constructor
  · omega
  · intro eq
    have eab : work b = work a := by omega
    have ebc : work c = work b := by omega
    exact Nat.le_trans (rab eab) (rbc ebc)

theorem dominates_total (a b : α) : Dominates work rank a b ∨ Dominates work rank b a := by
  unfold Dominates
  by_cases h : work a = work b
  · by_cases r : rank a ≤ rank b
    · left; constructor <;> omega
    · right; constructor <;> omega
  · by_cases w : work b ≤ work a
    · left; constructor <;> omega
    · right; constructor <;> omega

theorem dominates_antisymm_rank {a b : α} (ab : Dominates work rank a b)
    (ba : Dominates work rank b a) : rank a = rank b := by
  have eq : work b = work a := Nat.le_antisymm ab.1 ba.1
  exact Nat.le_antisymm (ab.2 eq) (ba.2 eq.symm)

theorem choose_none {xs : List α} : choose work rank xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [choose]
  | cons x xs =>
    cases h : choose work rank xs with
    | none => simp [choose, h]
    | some y => simp [choose, h]; split <;> simp

theorem choose_best {xs : List α} {a : α}
    (h : choose work rank xs = some a) : Best work rank xs a := by
  induction xs generalizing a with
  | nil => simp [choose] at h
  | cons x xs ih =>
    cases hy : choose work rank xs with
    | none =>
      have empty := (choose_none (work := work) (rank := rank)).mp hy
      subst xs
      simp [choose] at h
      subst a
      simp [Best, dominates_refl]
    | some y =>
      have byest : Best work rank xs y := ih hy
      by_cases d : Dominates work rank x y
      · have : x = a := by simpa [choose, hy, d] using h
        subst a
        constructor
        · simp
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact dominates_refl _
          · exact dominates_trans d (byest.2 b hb)
      · have : y = a := by simpa [choose, hy, d] using h
        subst a
        have dyx : Dominates work rank y x := (dominates_total x y).resolve_left d
        constructor
        · exact List.mem_cons_of_mem _ byest.1
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact dyx
          · exact byest.2 b hb

theorem best_unique {xs : List α} {a b : α}
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, rank a = rank b → a = b)
    (ha : Best work rank xs a) (hb : Best work rank xs b) : a = b :=
  unique a ha.1 b hb.1 (dominates_antisymm_rank (ha.2 b hb.1) (hb.2 a ha.1))

/-- This characterization of the specification does not mention `choose`. -/
theorem best_iff_eq {xs : List α} {a b : α}
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, rank a = rank b → a = b)
    (best : Best work rank xs b) : Best work rank xs a ↔ a = b := by
  constructor
  · intro ha
    exact best_unique unique ha best
  · intro eq
    subst a
    exact best

theorem best_work_ge {xs : List α} {a b : α}
    (best : Best work rank xs a) (member : b ∈ xs) : work b ≤ work a :=
  (best.2 b member).1

theorem best_earlier_on_tie {xs : List α} {a b : α}
    (best : Best work rank xs a) (member : b ∈ xs)
    (tie : work b = work a) : rank a ≤ rank b :=
  (best.2 b member).2 tie

theorem best_iff_choose {xs : List α} {a : α}
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, rank a = rank b → a = b) :
    Best work rank xs a ↔ choose work rank xs = some a := by
  constructor
  · intro best
    cases h : choose work rank xs with
    | none =>
      have empty := (choose_none (work := work) (rank := rank)).mp h
      subst xs
      simp [Best] at best
    | some b =>
      have eq := best_unique unique (choose_best h) best
      simp [eq]
  · exact choose_best

theorem choose_perm {xs ys : List α} (perm : xs.Perm ys)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, rank a = rank b → a = b) :
    choose work rank xs = choose work rank ys := by
  cases hx : choose work rank xs with
  | none =>
    have ex := (choose_none (work := work) (rank := rank)).mp hx
    have ey : ys = [] := by simpa [ex] using perm.symm
    simp [ey, choose]
  | some a =>
    have best := choose_best hx
    have besty : Best work rank ys a := by
      constructor
      · exact perm.mem_iff.mp best.1
      · intro b hb
        exact best.2 b (perm.mem_iff.mpr hb)
    have uniquey : ∀ a ∈ ys, ∀ b ∈ ys, rank a = rank b → a = b := by
      intro a ha b hb eq
      exact unique a (perm.mem_iff.mpr ha) b (perm.mem_iff.mpr hb) eq
    exact ((best_iff_choose uniquey).mp besty).symm

end Zcash.Chain.Historical.Selection
