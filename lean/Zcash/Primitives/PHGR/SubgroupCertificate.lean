module

public import Zcash.Primitives.PHGR.GroupLaws

/-! An inversion-free checker for affine scalar-multiplication traces. Witnesses
supply the slope and resulting point. The checker verifies the exact affine
operation, including both identity operands and vertical chords/tangents. -/

@[expose] public section

namespace Zcash.Primitives.PHGR.SubgroupCertificate

structure Addition where
  slope : Fq2
  result : G2

def checkSlope (n d : Fq2) (pointMatches : Bool) (w : Addition) : Bool :=
  pointMatches && decide (d ≠ 0) && decide (w.slope * d = n)

/-- The selected slope must solve the chord or tangent equation over Fq2,
with nonzero denominator. For a vertical line only infinity can pass. -/
def checkAdd : G2 → G2 → Addition → Bool
  | .infinity, p, w | p, .infinity, w => decide (p = w.result)
  | .point x y, .point u v, w =>
    if x = u then
      if y = -v then decide (.infinity = w.result)
      else
        let t := x * x
        checkSlope (t + t + t) (y + y) (decide (Affine.addAtSlope x y u w.slope = w.result)) w
    else
      checkSlope (v - y) (u - x) (decide (Affine.addAtSlope x y u w.slope = w.result)) w

private theorem checkedSlope {n d : Fq2} {b : Bool} {w : Addition}
    (ok : checkSlope n d b w = true) : b = true ∧ w.slope = n * d⁻¹ := by
  simp only [checkSlope, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1, ((eq_div_iff ok.1.2).mpr ok.2).trans (div_eq_mul_inv _ _)⟩

private theorem checkAdd_sound {p s : G2} {w : Addition}
    (ok : checkAdd p s w = true) : G2.add p s = w.result := by
  cases p <;> cases s
  · exact of_decide_eq_true ok
  · exact of_decide_eq_true ok
  · exact of_decide_eq_true ok
  · rename_i x y u v
    by_cases hx : x = u
    · by_cases hy : y = -v
      · simp only [checkAdd, ite_eq_left hx, ite_eq_left hy, decide_eq_true_eq] at ok
        simpa only [Affine.add, Affine.slope, ite_eq_left hx, ite_eq_left hy] using ok
      · simp only [checkAdd, ite_eq_left hx, ite_eq_right hy] at ok
        obtain ⟨h, slope⟩ := checkedSlope ok
        simp only [Affine.add, Affine.slope, ite_eq_left hx, ite_eq_right hy, ← slope]
        exact of_decide_eq_true h
    · simp only [checkAdd, ite_eq_right hx] at ok
      obtain ⟨h, slope⟩ := checkedSlope ok
      simp only [Affine.add, Affine.slope, ite_eq_right hx, ← slope]
      exact of_decide_eq_true h

/-- A left-to-right binary step doubles the current multiple, then either
stops (`even`) or adds the original base (`odd`). -/
inductive Digit where
  | even (double : Addition)
  | odd (double addBase : Addition)

/-- Check a finite segment, including both its final point and exact natural
scalar. Segments compose through the verified scalar and point endpoints. -/
def check (base : G2) (endScalar : Nat) (endPoint : G2) : Nat → G2 → List Digit → Bool
  | n, p, [] => decide (n = endScalar) && decide (p = endPoint)
  | n, p, .even d :: tail =>
    checkAdd p p d && check base endScalar endPoint (2 * n) d.result tail
  | n, p, .odd d a :: tail =>
    checkAdd p p d && checkAdd base d.result a &&
      check base endScalar endPoint (2 * n + 1) a.result tail

/-- A successful segment certifies the exact scalar action, not an action by
an integer reduced modulo the subgroup order. -/
theorem checked {base : G2.Point} {n m : Nat} {p s : G2} {steps : List Digit}
    (start : Represented.coordinates (n • base) = p)
    (ok : check (Represented.coordinates base) m s n p steps = true) :
    Represented.coordinates (m • base) = s := by
  induction steps generalizing n p with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (ok.1 ▸ start).trans ok.2
  | cons step tail ih =>
    have doubled : Represented.coordinates ((2 * n) • base) = G2.add p p := by
      rw [Nat.mul_comm, mul_nsmul, two_nsmul, G2.coordinates_add, start]
    cases step with
    | even d =>
      simp only [check, Bool.and_eq_true] at ok
      exact ih (doubled.trans (checkAdd_sound ok.1)) ok.2
    | odd d a =>
      simp only [check, Bool.and_eq_true] at ok
      apply ih _ ok.2
      rw [succ_nsmul', G2.coordinates_add, doubled, checkAdd_sound ok.1.1]
      exact checkAdd_sound ok.1.2

end Zcash.Primitives.PHGR.SubgroupCertificate
