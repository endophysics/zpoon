module

public import Zcash.Pools.Sapling.Statement.JubjubGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Jubjub.Certificate

/-! Projective group arithmetic using natural-number products and remainders.
A ladder needs no inversions, and the complete group operation preserves
nonzero denominators. A zero denominator cannot certify any point. -/

structure Triple where
  x : Nat
  y : Nat
  z : Nat

def plus : Triple → Triple → Triple
  | ⟨x,y,z⟩, ⟨u,v,w⟩ =>
    let a := z*w
    let b := a*a
    let c := x*u
    let e := y*v
    let f := (d.val*c*e) % jubjubQ
    ⟨((x*v+y*u)*a*(b+jubjubQ-f)) % jubjubQ, ((e+c)*a*(b+f)) % jubjubQ,
      ((b+f)*(b+jubjubQ-f)) % jubjubQ⟩

def steps (base : Triple) : Nat → Nat → Triple
  | 0, _ => ⟨0,1,1⟩
  | n+1, k =>
    let m := steps base n (k/2)
    let a := plus m m
    if k%2=0 then a else plus base a

def enc (p : Point) : Triple := ⟨p.u.val,p.v.val,1⟩

private def Related (a : Triple) (p : Affine) : Prop :=
  (a.x : F) = p.x * (a.z : F) ∧ (a.y : F) = p.y * (a.z : F)

private theorem plus_related {a b : Triple} {p q : Affine} (ha : Related a p) (hb : Related b q) :
    Related (plus a b) (p + q) := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  obtain ⟨hx,hy⟩ := ha
  obtain ⟨hu,hv⟩ := hb
  dsimp only at hx hy hu hv
  let t := d.val*(x*u)*(y*v) % jubjubQ
  have tl : t < jubjubQ := Nat.mod_lt _ (NeZero.pos _)
  have sub : (((z*w*(z*w)+jubjubQ-t : Nat)) : F) = (z:F)*w*(z*w)-t := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul, Nat.cast_mul]
  have ht : (t:F) = d * ((x:F)*u) * ((y:F)*v) := by
    unfold t
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨hp, hm⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q
  have h₁ : (p+q).x * (1 + d*p.x*q.x*p.y*q.y) = p.x*q.y + p.y*q.x :=
    (eq_div_iff hp).mp (Edwards.add_x sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q)
  have h₂ : (p+q).y * (1 - d*p.x*q.x*p.y*q.y) = p.y*q.y + p.x*q.x :=
    (eq_div_iff hm).mp (Edwards.add_y sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q)
  unfold Related plus
  dsimp only
  rw [show d.val*(x*u)*(y*v) % jubjubQ = t from rfl]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, sub, ht, hx, hy, hu, hv]
  constructor
  · linear_combination -((z:F)*w)^4*(1-d*p.x*q.x*p.y*q.y)*h₁
  · linear_combination -((z:F)*w)^4*(1+d*p.x*q.x*p.y*q.y)*h₂

private theorem steps_related (p : Represented) (bits k : Nat) (lt : k < 2 ^ bits) :
    Related (steps (enc p.val) bits k) (k • toAffine p) := by
  induction bits generalizing k with
  | zero =>
    rw [pow_zero] at lt
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt), steps, zero_nsmul]
    change ((0:Nat) : F) = 0 * (↑(1:Nat) : F) ∧ ((1:Nat) : F) = 1 * (↑(1:Nat) : F)
    simp
  | succ n ih =>
    rw [pow_succ] at lt
    have m := ih (k/2) (by omega)
    have a := plus_related m m
    rw [← two_nsmul, smul_smul] at a
    rw [steps]
    dsimp only
    split
    · rwa [show 2*(k/2) = k by omega] at a
    · have h : Related (enc p.val) (toAffine p) := by simp [Related, enc, toAffine, toField]
      have add := plus_related h a
      rw [← succ_nsmul', show 2*(k/2)+1 = k by omega] at add
      exact add

/-- The projective equality test includes a nonzero denominator check. -/
def matchesPoint (a : Triple) (q : Point) : Bool :=
  a.z % jubjubQ != 0 && a.x % jubjubQ == q.u.val * a.z % jubjubQ && a.y % jubjubQ == q.v.val * a.z % jubjubQ

theorem certifies (p q : Represented) (bits k : Nat) (lt : k < 2 ^ bits)
    (ok : matchesPoint (steps (enc p.val) bits k) q.val = true) : k • toAffine p = toAffine q := by
  let a := steps (enc p.val) bits k
  have ha : Related a (k • toAffine p) := steps_related p bits k lt
  change matchesPoint a q.val = true at ok
  simp only [matchesPoint, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
  obtain ⟨⟨hz, hx⟩, hy⟩ := ok
  have nz : (a.z : F) ≠ 0 := by
    intro h
    apply hz
    rw [← ZMod.val_natCast, h, ZMod.val_zero]
  apply Edwards.Affine.ext
  · apply mul_right_cancel₀ nz
    rw [← ha.1, ← ZMod.natCast_mod a.x jubjubQ, hx, ZMod.natCast_mod, Nat.cast_mul]
    rfl
  · apply mul_right_cancel₀ nz
    rw [← ha.2, ← ZMod.natCast_mod a.y jubjubQ, hy, ZMod.natCast_mod, Nat.cast_mul]
    rfl

/-- Projective coordinates with a nonzero denominator represent the given
    affine point. The constructors below preserve this condition. -/
def Represents (t : Triple) (p : Affine) : Prop :=
  (t.z : F) ≠ 0 ∧ (t.x : F) = p.x * (t.z : F) ∧ (t.y : F) = p.y * (t.z : F)

def neutral : Triple := ⟨0, 1, 1⟩

theorem neutral_represents : Represents neutral 0 := by
  unfold Represents neutral
  simp
  exact ⟨rfl, rfl⟩

theorem enc_represents (p : Represented) : Represents (enc p.val) (toAffine p) := by
  simp [Represents, enc, toAffine, toField]

theorem plus_represents {a b : Triple} {p q : Affine}
    (ha : Represents a p) (hb : Represents b q) : Represents (plus a b) (p + q) := by
  refine ⟨?_, plus_related ha.2 hb.2⟩
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  obtain ⟨zn,hx,hy⟩ := ha
  obtain ⟨wn,hu,hv⟩ := hb
  dsimp only at zn hx hy wn hu hv
  let t := d.val*(x*u)*(y*v) % jubjubQ
  have tl : t < jubjubQ := Nat.mod_lt _ (NeZero.pos _)
  have sub : (((z*w*(z*w)+jubjubQ-t : Nat)) : F) = (z:F)*w*(z*w)-t := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul, Nat.cast_mul]
  have ht : (t:F) = d * ((x:F)*u) * ((y:F)*v) := by
    unfold t
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨hp, hm⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q
  change ((↑(((z*w*(z*w)+t)*(z*w*(z*w)+jubjubQ-t)) % jubjubQ) : F)) ≠ 0
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, sub, ht, hx, hu, hy, hv]
  have z4 : (z:F)*w*(z*w) ≠ 0 := mul_ne_zero (mul_ne_zero zn wn) (mul_ne_zero zn wn)
  apply mul_ne_zero
  · convert mul_ne_zero z4 hp using 1; ring
  · convert mul_ne_zero z4 hm using 1; ring

theorem steps_represents (p : Represented) (bits k : Nat) (lt : k < 2 ^ bits) :
    Represents (steps (enc p.val) bits k) (k • toAffine p) := by
  induction bits generalizing k with
  | zero =>
    rw [pow_zero] at lt
    rw [show k = 0 by omega, zero_nsmul]
    exact neutral_represents
  | succ n ih =>
    rw [pow_succ] at lt
    have m := ih (k/2) (by omega)
    have a := plus_represents m m
    rw [← two_nsmul, smul_smul] at a
    rw [steps]
    dsimp only
    split
    · rwa [show 2*(k/2) = k by omega] at a
    · have h := plus_represents (enc_represents p) a
      rw [← succ_nsmul', show 2*(k/2)+1 = k by omega] at h
      exact h

def normalize (t : Triple) : Point :=
  let inv := (t.z : F)⁻¹
  Coordinates.point ((t.x : F) * inv).val ((t.y : F) * inv).val

theorem normalize_refines {t : Triple} {p : Affine} (h : Represents t p) :
    normalize t = (ofAffine p).val := by
  obtain ⟨nz,hx,hy⟩ := h
  apply ext_canonical (point_canonical _ _) (ofAffine p).property.2 <;> apply toField_injective
  · simp only [point_x, ofAffine, hx, ZMod.natCast_zmod_val]
    rw [mul_assoc, mul_inv_cancel₀ nz, mul_one]
  · simp only [point_y, ofAffine, hy, ZMod.natCast_zmod_val]
    rw [mul_assoc, mul_inv_cancel₀ nz, mul_one]

end Zcash.Pools.Sapling.Statement.Jubjub.Certificate
