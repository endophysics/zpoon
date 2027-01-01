module

public import Zcash.Primitives.PHGR.Curve
public import Zcash.Primitives.PHGR.FieldLaws
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The executable source operations represent addition, negation, and integer
scalar action in the nonsingular affine Weierstrass group. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

namespace Represented

open WeierstrassCurve.Affine

variable {F : Type} [Field F]

/-- The short Weierstrass curve `Y² = X³ + b`. -/
def curve (b : F) : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, b⟩

variable {b : F}

/-- Forget the nonsingularity proof, retaining the exact affine coordinates. -/
def coordinates : (curve b).Point → Affine F
  | .zero => .infinity
  | .some x y _ => .point x y

theorem coordinates_injective : Function.Injective (coordinates (b := b)) := by
  intro p s h
  cases p <;> cases s <;> simp_all [coordinates]

theorem coordinates_eq_infinity_iff {p : (curve b).Point} : coordinates p = .infinity ↔ p = 0 := by
  constructor
  · intro h
    apply coordinates_injective
    exact h
  · rintro rfl
    rfl

private theorem equation_iff (x y : F) : (curve b).Equation x y ↔ y * y = x * x * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, pow_succ]

theorem coordinates_onCurve (p : (curve b).Point) : Affine.OnCurve b (coordinates p) := by
  cases p with
  | zero => trivial
  | some x y h => exact (equation_iff x y).mp h.1

/-- A point on this curve is nonsingular when the coefficient and characteristic
satisfy the short-Weierstrass conditions. -/
theorem nonsingular_of_onCurve (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {x y : F} (h : Affine.OnCurve b (.point x y)) : (curve b).Nonsingular x y := by
  have he := (equation_iff x y).mpr h
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨he, ?_⟩
  simp only [curve, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  by_cases hy : y = 0
  · left
    subst y
    have hb' : (0 : F) = x * x * x + b := by simpa [Affine.OnCurve, Affine.rhs] using h
    have hx : x ≠ 0 := fun hx => hb (by simpa [hx] using hb'.symm)
    exact mul_ne_zero h3 (pow_ne_zero _ hx)
  · exact Or.inr (mul_ne_zero h2 hy)

/-- Interpret an admitted encoding in the mathematical curve group. -/
def point (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (p : Affine F) → Affine.OnCurve b p → (curve b).Point
  | .infinity, _ => 0
  | .point x y, h => .some x y (nonsingular_of_onCurve hb h2 h3 h)

@[simp] theorem coordinates_point (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (p : Affine F) (hp : Affine.OnCurve b p) : coordinates (point hb h2 h3 p hp) = p := by
  cases p <;> rfl

theorem coordinates_neg (p : (curve b).Point) : coordinates (-p) = Affine.neg (coordinates p) := by
  cases p with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    simp [coordinates, Affine.neg, negY, curve]

private theorem short_addY (x x' y m : F) :
    (curve b).addY x x' y m = m * (x - (m*m - x - x')) - y := by
  simp only [addY, negY, addX, negAddY, curve, zero_mul, add_zero, sub_zero, pow_two]
  ring

private theorem short_addX (x x' m : F) : (curve b).addX x x' m = m*m - x - x' := by
  simp [curve, pow_two]

variable [DecidableEq F]

/-- The affine chord/tangent code represents the mathematical addition law. -/
theorem coordinates_add (p s : (curve b).Point) :
    coordinates (p + s) = Affine.add (coordinates p) (coordinates s) := by
  cases p with
  | zero =>
    change coordinates (0 + s) = Affine.add .infinity (coordinates s)
    rw [zero_add]
    rfl
  | some x y hp =>
    cases s with
    | zero =>
      change coordinates (Point.some x y hp + 0) = Affine.add (.point x y) .infinity
      rw [add_zero]
      rfl
    | some x' y' hs =>
      by_cases hx : x = x'
      · by_cases hy : y = -y'
        · have hv : y = (curve b).negY x' y' := by simpa [negY, curve] using hy
          rw [Point.add_of_Y_eq hx hv]
          simp [coordinates, Affine.add, Affine.slope, hx, hy]
        · have hv : y ≠ (curve b).negY x' y' := by simpa [negY, curve] using hy
          have hm : (curve b).slope x x' y y' = (x*x+x*x+x*x) * (y+y)⁻¹ := by
            rw [slope_of_Y_ne hx hv, div_eq_mul_inv]
            simp only [negY, curve, mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add, pow_two]
            ring
          rw [Point.add_some (fun h => hv h.2)]
          simp only [coordinates, short_addY, short_addX, hm]
          simp [Affine.add, Affine.slope, hx, hy, Affine.addAtSlope]
      · have hm : (curve b).slope x x' y y' = (y'-y) * (x'-x)⁻¹ := by
          rw [slope_of_X_ne hx, ← div_eq_mul_inv (y'-y) (x'-x), ← neg_sub y y', ← neg_sub x x',
            neg_div_neg_eq]
        rw [Point.add_some (fun h => hx h.1)]
        simp only [coordinates, short_addY, short_addX, hm, Affine.add, Affine.slope, hx, ite_false,
          Affine.addAtSlope]

/-- The binary algorithm computes the unreduced integer scalar action. -/
theorem coordinates_nsmul (n : Nat) (p : (curve b).Point) :
    coordinates (n • p) = Affine.mul n (coordinates p) := by
  induction n using Nat.strongRecOn generalizing p with
  | _ n ih =>
    rw [Affine.mul]
    by_cases h0 : n = 0
    · simp [h0, coordinates]
    by_cases h1 : n = 1
    · simp [h1]
    have hstep := ih (n / 2) (by omega) (p + p)
    rw [coordinates_add] at hstep
    rw [ite_eq_right h0, ite_eq_right h1, ← hstep, ← two_nsmul, ← mul_nsmul]
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left hodd, ← coordinates_add, ← succ_nsmul', show 2 * (n / 2) + 1 = n by omega]
    · rw [ite_eq_right hodd, show 2 * (n / 2) = n by omega]

/-- Admission is exactly membership in the kernel of multiplication by `r` on
represented points (including the internal identity). -/
theorem inSubgroup_iff_nsmul_zero (p : (curve b).Point) :
    Affine.InSubgroup b (coordinates p) ↔ r • p = 0 := by
  rw [Affine.InSubgroup, ← coordinates_nsmul, coordinates_eq_infinity_iff]
  exact ⟨And.right, fun h => ⟨coordinates_onCurve p, h⟩⟩

end Represented

namespace G1

abbrev Point := (Represented.curve b).Point

def representedPoint (p : G1) (hp : OnCurve p) : Point :=
  Represented.point (by decide) (by decide) (by decide) p hp

theorem coordinates_add (p s : Point) :
    Represented.coordinates (p + s) = add (Represented.coordinates p) (Represented.coordinates s) :=
  Represented.coordinates_add p s

theorem coordinates_nsmul (n : Nat) (p : Point) :
    Represented.coordinates (n • p) = mul n (Represented.coordinates p) :=
  Represented.coordinates_nsmul n p

end G1

namespace G2

abbrev Point := (Represented.curve b).Point

theorem b_ne_zero : b ≠ 0 := by
  apply div_ne_zero
  · intro h
    have hn := congrArg Fq2.re h
    exact (by decide : (3 : Fq) ≠ 0) hn
  · intro h
    have hn := congrArg Fq2.im h
    exact one_ne_zero (show (1 : Fq) = 0 from hn)

def representedPoint (p : G2) (hp : OnCurve p) : Point :=
  Represented.point b_ne_zero (by decide +kernel) (by decide +kernel) p hp

theorem coordinates_add (p s : Point) :
    Represented.coordinates (p + s) = add (Represented.coordinates p) (Represented.coordinates s) :=
  Represented.coordinates_add p s

theorem coordinates_nsmul (n : Nat) (p : Point) :
    Represented.coordinates (n • p) = mul n (Represented.coordinates p) :=
  Represented.coordinates_nsmul n p

end G2

end Zcash.Primitives.PHGR
