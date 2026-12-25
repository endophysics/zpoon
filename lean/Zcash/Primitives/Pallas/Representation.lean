module

public import CompElliptic.Curves.Pasta
public import Zcash.Pools.Orchard.Statement.Spec

@[expose] public section

/-! The two moduli are positive, so `ZMod` uses exactly the canonical `Fin`
representatives already used by the statement. No integer is reduced by the
conversions in this file. In particular identity is not an affine point. -/
namespace Zcash.Primitives.Pallas

open Zcash.Pools.Orchard.Statement
open CompElliptic.Fields.Pasta CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta.Pallas (curve)

abbrev SW := SWPoint curve

theorem base_modulus : pallasQ = PALLAS_BASE_CARD := rfl
theorem scalar_modulus : pallasR = PALLAS_SCALAR_CARD := rfl

def toField (x : BaseField) : PallasBaseField := x
def ofField (x : PallasBaseField) : BaseField := x
def toScalarField (s : Scalar) : PallasScalarField := s

@[simp] theorem toField_val (x : BaseField) : (toField x).val = x.val := rfl
@[simp] theorem ofField_val (x : PallasBaseField) : (ofField x).val = x.val := rfl
@[simp] theorem toField_ofField (x : PallasBaseField) : toField (ofField x) = x := rfl
@[simp] theorem ofField_toField (x : BaseField) : ofField (toField x) = x := rfl

theorem canonical_lift (x : BaseField) :
    (toScalarField x.canonicalScalar).val = (toField x).val := rfl

theorem scalarBits_residue (s : ScalarBits) :
    (toScalarField s.toScalar).val = s.val % PALLAS_SCALAR_CARD := rfl

private theorem cast_base (x : BaseField) : (x.val : PallasBaseField) = toField x :=
  ZMod.natCast_zmod_val (toField x)

private theorem reduced (n : Nat) : toField (baseOfNat n) = (n : PallasBaseField) := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  rfl

/-- The statement equation, including its nonnegative integer reductions,
    is exactly the affine equation of the selected short Weierstrass curve. -/
theorem equation_iff (x y : BaseField) :
    baseOfNat (y.val * y.val) = baseOfNat (x.val * x.val * x.val + 5) ↔
    OnCurve curve.A curve.B (toField x, toField y) := by
  have inj : Function.Injective toField := fun _ _ h => congrArg ofField h
  rw [← inj.eq_iff, reduced, reduced]
  change _ ↔ toField y ^ 2 = toField x ^ 3 + 0 * toField x + 5
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_base, zero_mul, _root_.add_zero,
    pow_succ, pow_zero, one_mul]

/-- The full imported affine domain supplies both of the statement's
    nonzero-coordinate invariants. Neither is an extra decoder check. -/
theorem affine_nonzero {x y : PallasBaseField} (h : OnCurve curve.A curve.B (x, y)) :
    x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · rintro rfl
    exact CompElliptic.Curves.Pasta.Pallas.no_onCurve_x_zero y h
  · rintro rfl
    exact CompElliptic.Curves.Pasta.Pallas.no_onCurve_y_zero x h

def toSW : Point → SW
  | .identity => 0
  | .affine x y h _ _ => ⟨toField x, toField y, .inl ((equation_iff x y).mp h)⟩

@[simp] theorem toSW_identity : toSW .identity = 0 := rfl
@[simp] theorem toSW_x (p : Point) : (toSW p).x = toField p.coordinates.1 := by cases p <;> rfl
@[simp] theorem toSW_y (p : Point) : (toSW p).y = toField p.coordinates.2 := by cases p <;> rfl

theorem x_zero_iff (p : SW) : p.x = 0 ↔ p = 0 := by
  refine ⟨fun hx => ?_, fun h => h ▸ rfl⟩
  rcases p.onCurve with h | h
  · exact ((affine_nonzero h).1 hx).elim
  · exact SWPoint.ext_pair h

/-- Recover exactly the original constructors. The sentinel uses the same
    `(0,0)` coordinates in both public-instance representations. -/
def fromSW (p : SW) : Point :=
  if hx : p.x = 0 then .identity else
    have h := SWPoint.onCurve_of_ne_zero (show p ≠ 0 from mt (x_zero_iff p).mpr hx)
    .affine (ofField p.x) (ofField p.y) ((equation_iff _ _).mpr h)
      (mt (ZMod.val_eq_zero p.x).mp hx) (mt (ZMod.val_eq_zero p.y).mp (affine_nonzero h).2)

@[simp] theorem fromSW_zero : fromSW 0 = .identity := by
  unfold fromSW
  exact dite_eq_left rfl

@[simp] theorem toSW_fromSW (p : SW) : toSW (fromSW p) = p := by
  by_cases h : p.x = 0
  · rw [(x_zero_iff p).mp h, fromSW_zero, toSW_identity]
  · unfold fromSW
    rw [dite_eq_right h]
    exact SWPoint.ext_pair rfl

@[simp] theorem fromSW_toSW (p : Point) : fromSW (toSW p) = p := by
  cases p with
  | identity => exact fromSW_zero
  | affine x y h nx ny =>
    have hx : (toSW (.affine x y h nx ny)).x ≠ 0 :=
      fun eq => nx ((ZMod.val_eq_zero _).mpr eq)
    unfold fromSW
    rw [dite_eq_right hx]
    rfl

def pointEquiv : Point ≃ SW := ⟨toSW, fromSW, fromSW_toSW, toSW_fromSW⟩

theorem toSW_injective : Function.Injective toSW := pointEquiv.injective

@[simp] theorem toSW_eq_zero (p : Point) : toSW p = 0 ↔ p = .identity :=
  toSW_injective.eq_iff (b := .identity)

theorem coordinates_fromSW (p : SW) :
    (fromSW p).coordinates = (ofField p.x, ofField p.y) := by
  apply Prod.ext
  · exact congrArg ofField ((toSW_x _).symm.trans (congrArg (·.x) (toSW_fromSW p)))
  · exact congrArg ofField ((toSW_y _).symm.trans (congrArg (·.y) (toSW_fromSW p)))

end Zcash.Primitives.Pallas
