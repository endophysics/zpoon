module

public import Zcash.Pools.Sapling.Statement.JubjubField
public import Zcash.Pools.Sapling.Statement.Edwards
public import Zcash.Pools.Sapling.Statement.Coordinates
import all Zcash.Pools.Sapling.Statement.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Jubjub

open Zcash.Types
open CompElliptic.Fields

abbrev Affine := Edwards.Affine d

instance : AddCommGroup Affine := Edwards.group sqrtMinusOne sqrtMinusOne_sq d_nonsquare

/-- The canonical point record domain, separate from unchecked records. -/
abbrev Represented := {p : Point // p.WellFormed}

/-- A base coordinate's canonical residue in the mathematical field. -/
def toField (x : BaseField) : F := x.val

def ofField (x : F) : BaseField := ⟨x.val, x.val_lt⟩

@[simp] theorem toField_ofField (x : F) : toField (ofField x) = x := ZMod.natCast_zmod_val x
@[simp] theorem ofField_toField (x : BaseField) : ofField (toField x) = x :=
  Fin.ext (ZMod.val_natCast_of_lt x.isLt)

theorem toField_injective : Function.Injective toField :=
  (show Function.LeftInverse ofField toField from ofField_toField).injective

@[simp] theorem point_x (u v : Nat) : toField (Coordinates.point u v).u = (u : F) := by
  change ((u % jubjubQ : Nat) : F) = _
  exact ZMod.natCast_mod _ _

@[simp] theorem point_y (u v : Nat) : toField (Coordinates.point u v).v = (v : F) := by
  change ((v % jubjubQ : Nat) : F) = _
  exact ZMod.natCast_mod _ _

theorem point_canonical (u v : Nat) : (Coordinates.point u v).Canonical := rfl

private theorem cast_zero (n : Int) : (n : F) = 0 ↔ n % Int.ofNat jubjubQ = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n jubjubQ).trans Int.modEq_zero_iff_dvd.symm

private theorem coeff_ne : (10241 : F) ≠ 0 := by decide

theorem onCurve_iff (p : Point) : p.OnCurve ↔
    toField p.v ^ 2 - toField p.u ^ 2 = 1 + d * toField p.u ^ 2 * toField p.v ^ 2 := by
  rw [Point.OnCurve, ← cast_zero]
  push_cast
  change (10241 : F) * (toField p.v * toField p.v - toField p.u * toField p.u) +
    10240 * toField p.u * toField p.u * toField p.v * toField p.v - 10241 = 0 ↔ _
  constructor
  · intro h
    apply mul_left_cancel₀ coeff_ne
    linear_combination h - toField p.u ^ 2 * toField p.v ^ 2 * d_fraction
  · intro h
    linear_combination 10241*h + toField p.u ^ 2 * toField p.v ^ 2 * d_fraction

theorem ext_canonical {a b : Point} (ac : a.Canonical) (bc : b.Canonical)
    (hu : a.u = b.u) (hv : a.v = b.v) : a = b := by
  have hw : a.representation = b.representation := by rw [ac, bc, hu, hv]
  cases a; cases b; cases hu; cases hv; cases hw; rfl

/-- Read a validated represented point as a mathematical Edwards point. -/
def toAffine (p : Represented) : Affine :=
  ⟨toField p.val.u, toField p.val.v, (onCurve_iff _).mp p.property.1⟩

/-- Write a mathematical point as a canonical compressed representation with coordinates. -/
def ofAffine (p : Affine) : Represented :=
  ⟨Coordinates.point p.x.val p.y.val, (onCurve_iff _).mpr (by simpa [ZMod.natCast_zmod_val] using p.curve), rfl⟩

@[simp] theorem toAffine_ofAffine (p : Affine) : toAffine (ofAffine p) = p := by
  apply Edwards.Affine.ext <;> simp [toAffine, ofAffine]

@[simp] theorem ofAffine_toAffine (p : Represented) : ofAffine (toAffine p) = p := by
  apply Subtype.ext
  apply ext_canonical (point_canonical _ _) p.property.2 <;> apply toField_injective
  all_goals simp [toAffine]

/-- There are no omitted or identified affine cases in the representation. -/
def representation : Represented ≃ Affine :=
  ⟨toAffine, ofAffine, ofAffine_toAffine, toAffine_ofAffine⟩

private theorem power_cast (x n : Nat) : (Coordinates.power x n : F) = (x : F)^n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [Coordinates.power]
    split
    · rename_i h; subst n; simp
    · rename_i h
      have step : (Coordinates.power (x*x % jubjubQ) (n/2) : F) = (x : F)^(2 * (n/2)) := by
        rw [ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)), ZMod.natCast_mod,
          Nat.cast_mul, ← pow_two, ← pow_mul]
      dsimp only
      split
      · rw [step, show 2 * (n / 2) = n by omega]
      · rw [ZMod.natCast_mod, Nat.cast_mul, step, ← pow_succ', show 2*(n/2)+1 = n by omega]

private theorem parameter_cast : (Coordinates.d : F) = d := by
  unfold Coordinates.d
  have h : (10240 : Nat) ≤ jubjubQ := by decide
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub h, power_cast, ZMod.natCast_self, zero_sub]
  apply mul_right_cancel₀ coeff_ne
  change (-10240 : F) * (10241^(jubjubQ-2)) * 10241 = d * 10241
  have fermat : (10241 : F) ^ (jubjubQ - 1) = 1 := by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one _ coeff_ne
  rw [mul_assoc, ← pow_succ, show jubjubQ - 2 + 1 = jubjubQ - 1 by decide, fermat, mul_one, d_fraction]

theorem add_refines (p q : Represented) :
    Coordinates.add p.val q.val = (ofAffine (toAffine p + toAffine q)).val := by
  let x := toField p.val.u
  let y := toField p.val.v
  let u := toField q.val.u
  let v := toField q.val.v
  let t := Coordinates.d * (p.val.u.val * q.val.u.val) * (p.val.v.val * q.val.v.val) % jubjubQ
  have ht : (t : F) = d*x*u*y*v := by
    simp only [t, ZMod.natCast_mod, Nat.cast_mul, parameter_cast, x, y, u, v, toField]
    ring
  have hmin : (((jubjubQ + 1 - t : Nat)) : F) = 1 - d*x*u*y*v := by
    have hl : t < jubjubQ := Nat.mod_lt _ (NeZero.pos _)
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, ht]
  obtain ⟨hp, hm⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q)
  change 1 + d*x*u*y*v ≠ 0 at hp
  change 1 - d*x*u*y*v ≠ 0 at hm
  let b := ((1+t)*(jubjubQ+1-t)) % jubjubQ
  have hb : (b : F) = (1 + d*x*u*y*v) * (1 - d*x*u*y*v) := by
    simp [b, Nat.cast_mul, ZMod.natCast_mod, hmin, ht]
  have hinv : (Coordinates.power b (jubjubQ-2) : F) = ((1+d*x*u*y*v)*(1-d*x*u*y*v))⁻¹ := by
    have ne := mul_ne_zero hp hm
    rw [power_cast, hb]
    apply mul_right_cancel₀ ne
    rw [inv_mul_cancel₀ ne, ← pow_succ, show jubjubQ - 2 + 1 = jubjubQ - 1 by decide]
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one _ ne
  apply ext_canonical (point_canonical _ _) (ofAffine _).property.2 <;> apply toField_injective
  · change toField (Coordinates.point ((p.val.u.val*q.val.v.val+p.val.v.val*q.val.u.val)*(jubjubQ+1-t)*
        Coordinates.power b (jubjubQ-2)) _).u = _
    rw [point_x, Nat.cast_mul, Nat.cast_mul, hmin, hinv]
    simp only [Nat.cast_add, Nat.cast_mul, ofAffine, point_x, ZMod.natCast_zmod_val]
    change (x*v+y*u)*(1-d*x*u*y*v)*((1+d*x*u*y*v)*(1-d*x*u*y*v))⁻¹ = _
    change _ = (Edwards.add sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q)).x
    rw [Edwards.add_x]; change _ = (x*v+y*u)/(1+d*x*u*y*v)
    rw [← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero hp hm) hp]
    ring
  · change toField (Coordinates.point _ ((p.val.v.val*q.val.v.val+p.val.u.val*q.val.u.val)*(1+t)*
        Coordinates.power b (jubjubQ-2))).v = _
    rw [point_y, Nat.cast_mul, Nat.cast_mul, hinv]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ht, ofAffine, point_y, ZMod.natCast_zmod_val]
    change (y*v+x*u)*(1+d*x*u*y*v)*((1+d*x*u*y*v)*(1-d*x*u*y*v))⁻¹ = _
    change _ = (Edwards.add sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q)).y
    rw [Edwards.add_y]; change _ = (y*v+x*u)/(1-d*x*u*y*v)
    rw [← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero hp hm) hm]
    ring

theorem identity_refines : Coordinates.group.identity = (ofAffine 0).val := by decide

theorem neg_refines (p : Represented) : Coordinates.neg p.val = (ofAffine (-toAffine p)).val := by
  apply ext_canonical (point_canonical _ _) (ofAffine _).property.2 <;> apply toField_injective
  · rw [point_x, Nat.cast_sub p.val.u.isLt.le, ZMod.natCast_self, zero_sub]
    simp only [ofAffine, point_x, ZMod.natCast_zmod_val]
    rfl
  · rw [point_y]
    simp only [ofAffine, point_y, ZMod.natCast_zmod_val]
    rfl

private theorem multiple_refines (n : Nat) (p : Represented) :
    Coordinates.multiple n p.val = (ofAffine (n • toAffine p)).val := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rw [Coordinates.multiple]
    split
    · rename_i h; subst n; rw [zero_nsmul]; exact identity_refines
    · rename_i hn
      split
      · rename_i h; subst n; rw [one_nsmul, ofAffine_toAffine]
      · let pp := ofAffine (toAffine p + toAffine p)
        rw [add_refines p p]
        rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) pp, toAffine_ofAffine,
          ← two_nsmul (M := Affine), smul_smul]
        split
        · rw [show n / 2 * 2 = n by omega]
        · rw [add_refines p (ofAffine _), toAffine_ofAffine]
          have scalars : toAffine p + (n/2*2) • toAffine p = n • toAffine p := by
            conv_lhs => arg 1; rw [← one_nsmul (M := Affine) (toAffine p)]
            rw [← add_nsmul, show 1 + n/2*2 = n by omega]
          rw [scalars]

theorem scale_refines (n : Int) (p : Represented) :
    Coordinates.scale n p.val = (ofAffine (n • toAffine p)).val := by
  rw [Coordinates.scale, multiple_refines]
  split
  · rename_i hn
    rw [neg_refines, toAffine_ofAffine, ← natCast_zsmul, ← neg_zsmul]
    rw [show -(n.natAbs : Int) = n by omega]
  · rename_i hn
    rw [← natCast_zsmul, Int.natAbs_of_nonneg (Int.le_of_not_gt hn)]

end Zcash.Pools.Sapling.Statement.Jubjub
