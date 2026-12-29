module

public import Zcash.Pools.Sapling.Circuit.GadgetBits
public import Zcash.Pools.Sapling.Statement.JubjubOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.EdwardsGadget

open Statement Statement.Jubjub

/-- The order and intermediate equations of `EdwardsPoint::interpret`. -/
def Interpret (u v u2 v2 uv : Fr) : Prop :=
  u * u = u2 ∧ v * v = v2 ∧ u2 * v2 = uv ∧ (-u2 + v2) * 1 = 1 + d * uv

theorem interpret_iff (u v : Fr) : (∃ u2 v2 uv, Interpret u v u2 v2 uv) ↔
    ∃ p : Affine, p.x = u ∧ p.y = v := by
  constructor
  · rintro ⟨_, _, _, rfl, rfl, rfl, h⟩
    exact ⟨⟨u, v, by simp only [mul_one] at h; linear_combination h⟩, rfl, rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    linear_combination p.curve

/-- Intermediate products and the two division constraints of `add`. -/
def Add (p q : Affine) (U A B C x y : Fr) : Prop :=
  (p.x + p.y) * (q.x + q.y) = U ∧ q.y * p.x = A ∧ q.x * p.y = B ∧
  (d * A) * B = C ∧ (1 + C) * x = A + B ∧ (1 - C) * y = U - A - B

theorem add_iff (p q : Affine) (x y : Fr) : (∃ U A B C, Add p q U A B C x y) ↔
    x = (p + q).x ∧ y = (p + q).y := by
  obtain ⟨hp, hm⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q
  have xp : (p + q).x = (p.x*q.y + p.y*q.x) / (1 + d*p.x*q.x*p.y*q.y) := rfl
  have yp : (p + q).y = (p.y*q.y + p.x*q.x) / (1 - d*p.x*q.x*p.y*q.y) := rfl
  rw [xp, yp, eq_div_iff hp, eq_div_iff hm]
  constructor
  · rintro ⟨U, A, B, C, h⟩
    obtain ⟨rfl, rfl, rfl, rfl, hx, hy⟩ := h
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linear_combination hx, by linear_combination hy⟩

/-- `double` has a different schedule than `add`, but the same complete law at equal inputs. -/
def Double (p : Affine) (T A C x y : Fr) : Prop :=
  (p.x + p.y) * (p.x + p.y) = T ∧ p.x * p.y = A ∧ (d * A) * A = C ∧
  (1 + C) * x = A + A ∧ (1 - C) * y = T - A - A

theorem double_iff (p : Affine) (x y : Fr) : (∃ T A C, Double p T A C x y) ↔
    x = (p + p).x ∧ y = (p + p).y := by
  rw [← add_iff]
  constructor
  · rintro ⟨T, A, C, h⟩
    obtain ⟨rfl, rfl, rfl, hx, hy⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linear_combination hx, by linear_combination hy⟩
  · rintro ⟨U, A, B, C, h⟩
    obtain ⟨rfl, rfl, rfl, rfl, hx, hy⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, by linear_combination hx, by linear_combination hy⟩

theorem select_rows (p : Affine) (b : Bool) (x y : Fr) :
    (p.x * bit b = x ∧ p.y * bit b = y - (1 - bit b)) ↔
      x = (if b then p else 0).x ∧ y = (if b then p else 0).y := by
  have hx : (0 : Affine).x = 0 := rfl
  have hy : (0 : Affine).y = 1 := rfl
  cases b
  · simp only [bit, Bool.false_eq_true, ite_false, mul_zero, sub_zero, hx, hy]
    rw [eq_comm (a := 0) (b := x), eq_comm (a := 0) (b := y - 1), sub_eq_zero]
  · simp [bit, eq_comm]

/-- The selected non-small test consists of three doublings and inversion of the final u.
    The remaining zero-u point of order two is not a cofactor multiple. -/
theorem scale8_x_ne_zero (p : Affine) : ((8 : Nat) • p).x ≠ 0 ↔ (8 : Nat) • p ≠ 0 := by
  constructor
  · intro hx h
    apply hx
    rw [h]
    rfl
  · intro hp hx
    let q := (8 : Nat) • p
    have he : q + q = 0 := by
      apply Edwards.Affine.ext
      · change (q.x * q.y + q.y * q.x) / (1 + d * q.x * q.x * q.y * q.y) = 0
        simp [show q.x = 0 from hx]
      · change (q.y * q.y + q.x * q.x) / (1 - d * q.x * q.x * q.y * q.y) = 1
        have cy := q.curve
        simp only [show q.x = 0 from hx, zero_pow (by decide : 2 ≠ 0), mul_zero,
          zero_mul, sub_zero, add_zero] at cy ⊢
        simpa only [div_one, ← pow_two] using cy
    have h2 : (2 : Nat) • q = 0 := by simpa only [two_nsmul] using he
    have hr : jubjubR • q = 0 := by
      have h := laws.fullGroupOrder (ofAffine p).val (ofAffine p).property
      change Coordinates.scale (Int.ofNat (8 * jubjubR)) (ofAffine p).val = group.identity at h
      rw [scale_refines _ (ofAffine p), toAffine_ofAffine, identity_refines] at h
      change (ofAffine (((8 * jubjubR : Nat) : Int) • p)).val = (ofAffine 0).val at h
      rw [natCast_zsmul] at h
      change jubjubR • ((8 : Nat) • p) = 0
      rw [smul_smul, mul_comm]
      exact representation.symm.injective (Subtype.ext h)
    have odd : jubjubR = 2 * (jubjubR / 2) + 1 := by decide
    apply hp
    change q = 0
    calc
      q = (2 * (jubjubR / 2) + 1) • q := by
        have hmul : (2 * (jubjubR / 2)) • q = 0 := by
          rw [mul_comm, ← smul_smul, h2, nsmul_zero]
        rw [add_nsmul, one_nsmul, hmul, zero_add]
      _ = 0 := odd.symm ▸ hr

/-- Recursive little-endian doubling/selection/accumulation trace. The first
    selected point initializes the SDK accumulator rather than adding to it;
    at the group layer this is the same as starting at zero. -/
def MulTrace : List Bool → Affine → Affine → Affine → Prop
  | [], _, acc, out => out = acc
  | b :: bs, p, acc, out => MulTrace bs (p + p) (acc + (if b then p else 0)) out

theorem mulTrace_iff (bs : List Bool) (base acc out : Affine) :
    MulTrace bs base acc out ↔ out = acc + bitsNat bs • base := by
  induction bs generalizing base acc with
  | nil => simp [MulTrace, bitsNat]
  | cons b bs ih =>
    rw [MulTrace, ih, bitsNat, add_nsmul, ← two_nsmul, smul_smul, mul_comm (bitsNat bs) 2, add_assoc]
    cases b <;> simp

end Zcash.Pools.Sapling.Circuit.EdwardsGadget
