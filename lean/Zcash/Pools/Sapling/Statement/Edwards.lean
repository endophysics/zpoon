module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Even
public import CompElliptic.ScalarMul
import Mathlib.Algebra.Ring.Identities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Edwards

variable {F : Type*} [Field F]

/-- Affine twisted Edwards curve for a = -1. The hypotheses on d below make
its affine law complete; this does not remove any torsion points. -/
@[ext]
structure Affine (d : F) where
  x : F
  y : F
  curve : y ^ 2 - x ^ 2 = 1 + d * x ^ 2 * y ^ 2

variable {d : F}

variable (i : F) (hi : i ^ 2 = -1) (hd : ¬ IsSquare d)
include hi hd

/-- The factor on the left of the decompression equation cannot vanish. -/
theorem decodeDenominator (v : F) : 1 + d * v ^ 2 ≠ 0 := by
  intro h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  apply hd
  refine ⟨i / v, ?_⟩
  rw [← pow_two, div_pow, hi, eq_div_iff (pow_ne_zero _ hv)]
  linear_combination h

omit hi in
private theorem noSquareProduct (v : F) : d * v ^ 2 ≠ 1 := by
  intro h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  apply hd
  refine ⟨1 / v, ?_⟩
  rw [← pow_two, div_pow, one_pow, eq_div_iff (pow_ne_zero _ hv)]
  exact h

private theorem t_sq_ne_one (p q : Affine d) : (d * p.x * q.x * p.y * q.y) ^ 2 ≠ 1 := by
  intro t
  have hp : (1 - d * p.x ^ 2) * p.y ^ 2 = 1 + p.x ^ 2 := by linear_combination p.curve
  have hq : (1 - d * q.x ^ 2) * q.y ^ 2 = 1 + q.x ^ 2 := by linear_combination q.curve
  have hf : (1 + d * (p.x * q.x) ^ 2) *
      (d * (p.x ^ 2 + q.x ^ 2 + p.x ^ 2 * q.x ^ 2) - 1) = 0 := by
    linear_combination d^2 * p.x^2 * q.x^2 * ((1 + p.x^2) * (-hq) + (1 - d*q.x^2) * q.y^2 * (-hp)) +
      (1 - d*p.x^2) * (1 - d*q.x^2) * t
  have he := (mul_eq_zero.mp hf).resolve_left (decodeDenominator i hi hd (p.x * q.x))
  have neq : 1 - d * q.x ^ 2 ≠ 0 := fun h => noSquareProduct hd q.x (sub_eq_zero.mp h).symm
  have hsq : d * (p.x * q.y) ^ 2 = 1 := by
    apply mul_right_cancel₀ neq
    linear_combination d * p.x ^ 2 * hq + he
  exact noSquareProduct hd _ hsq

/-- Both affine addition denominators are nonzero on the *whole* curve. -/
theorem addDenominators (p q : Affine d) :
    1 + d * p.x * q.x * p.y * q.y ≠ 0 ∧ 1 - d * p.x * q.x * p.y * q.y ≠ 0 := by
  refine ⟨fun h => t_sq_ne_one i hi hd p q ?_, fun h => t_sq_ne_one i hi hd p q ?_⟩
  · have h' : d * p.x * q.x * p.y * q.y = -1 := by linear_combination h
    rw [h']; ring
  · rw [(sub_eq_zero.mp h).symm]; ring

def coords (d x y u v : F) : F × F :=
  ((x*v + y*u) / (1 + d*x*u*y*v), (y*v + x*u) / (1 - d*x*u*y*v))

-- Polynomial identity after clearing the complete affine denominators.
theorem closed (p q : Affine d) :
    let (u, v) := coords d p.x p.y q.x q.y
    v ^ 2 - u ^ 2 = 1 + d * u ^ 2 * v ^ 2 := by
  obtain ⟨x, y, hp⟩ := p
  obtain ⟨u, v, hq⟩ := q
  obtain ⟨hplus, hminus⟩ := addDenominators i hi hd (⟨x, y, hp⟩ : Affine d) ⟨u, v, hq⟩
  let a := x*v + y*u
  let b := y*v + x*u
  let P := 1 + d*x*u*y*v
  let Q := 1 - d*x*u*y*v
  change (b/Q)^2 - (a/P)^2 = 1 + d * (a/P)^2 * (b/Q)^2
  have eq : b^2 * P^2 - a^2 * Q^2 - P^2 * Q^2 - d * a^2 * b^2 = 0 := by
    simp only [a, b, P, Q]
    linear_combination
      ((d*u^4*v^4 + u^4*v^2 - u^2*v^4)*d*(y^2-x^2)
        + x^2*y^2*u^4*v^4*d^3 -u^4*v^4*d^2 -2*u^4*v^4*d
        -2*u^4*v^2 +u^4 +2*u^2*v^4 -2*u^2*v^2*d -4*u^2*v^2 +v^4)*hp +
      (((x^2-1)^2 + (y^2-1)^2 + 4*x^2 - 1)*u^2*v^2*d
        +2*(x^2-y^2+1)*u^2*v^2 +(y^2-x^2)*(u^2-v^2)-u^2+v^2+1)*hq
  have hp0 : P ≠ 0 := hplus
  have hq0 : Q ≠ 0 := hminus
  field_simp [hp0, hq0]
  linear_combination eq

/-- Complete affine addition, with proof of closure. -/
def add (p q : Affine d) : Affine d :=
  ⟨(coords d p.x p.y q.x q.y).1, (coords d p.x p.y q.x q.y).2, closed i hi hd p q⟩

theorem add_x (p q : Affine d) :
    (add i hi hd p q).x = (p.x*q.y + p.y*q.x) / (1 + d*p.x*q.x*p.y*q.y) := rfl

theorem add_y (p q : Affine d) :
    (add i hi hd p q).y = (p.y*q.y + p.x*q.x) / (1 - d*p.x*q.x*p.y*q.y) := rfl

def zero : Affine d := ⟨0, 1, by ring⟩
def neg (p : Affine d) : Affine d := ⟨-p.x, p.y, by linear_combination p.curve⟩

theorem add_comm (p q : Affine d) : add i hi hd p q = add i hi hd q p := by
  ext <;> simp only [add_x, add_y] <;> congr 1 <;> ring

theorem add_zero (p : Affine d) : add i hi hd p zero = p := by
  ext <;> simp [add_x, add_y, zero]

theorem neg_add (p : Affine d) : add i hi hd (neg p) p = zero := by
  obtain ⟨_, hm⟩ := addDenominators i hi hd (neg p) p
  ext
  · rw [add_x]
    have h : (neg p).x * p.y + (neg p).y * p.x = 0 := by simp [neg, mul_comm]
    simp [h, zero]
  · rw [add_y, div_eq_iff hm]; simp only [neg, zero, one_mul]
    linear_combination p.curve

private def triple (d x y u v w z : F) : F × F × F × F :=
  let a := x*v + y*u
  let b := y*v + x*u
  let P := 1 + d*x*u*y*v
  let Q := 1 - d*x*u*y*v
  (a*Q*z + b*P*w, b*P*z + a*Q*w, P*Q + d*a*b*w*z, P*Q - d*a*b*w*z)

private theorem tripleX (p q r : Affine d) :
    let (x, _, denom, _) := triple d p.x p.y q.x q.y r.x r.y
    denom ≠ 0 ∧ (add i hi hd (add i hi hd p q) r).x = x / denom := by
  obtain ⟨hP, hQ⟩ := addDenominators i hi hd p q
  have h := (addDenominators i hi hd (add i hi hd p q) r).1
  let a := p.x*q.y + p.y*q.x
  let b := p.y*q.y + p.x*q.x
  let P := 1 + d*p.x*q.x*p.y*q.y
  let Q := 1 - d*p.x*q.x*p.y*q.y
  rw [add_x, add_x, add_y]
  rw [add_x, add_y] at h
  change 1 + d*(a/P)*r.x*(b/Q)*r.y ≠ 0 at h
  have he : (1 + d*(a/P)*r.x*(b/Q)*r.y) * (P*Q) = P*Q+d*a*b*r.x*r.y := by
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
  have hn := he ▸ mul_ne_zero h (mul_ne_zero (show P ≠ 0 from hP) (show Q ≠ 0 from hQ))
  refine ⟨hn, ?_⟩
  change ((a/P)*r.y + (b/Q)*r.x) / (1 + d*(a/P)*r.x*(b/Q)*r.y) =
    (a*Q*r.y + b*P*r.x) / (P*Q + d*a*b*r.x*r.y)
  rw [← he, div_eq_div_iff h (he.symm ▸ hn)]
  have he' : ((a/P)*r.y + (b/Q)*r.x) * (P*Q) = a*Q*r.y + b*P*r.x := by
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
  rw [← mul_left_comm, he', mul_comm]

private theorem tripleY (p q r : Affine d) :
    let (_, y, _, denom) := triple d p.x p.y q.x q.y r.x r.y
    denom ≠ 0 ∧ (add i hi hd (add i hi hd p q) r).y = y / denom := by
  obtain ⟨hP, hQ⟩ := addDenominators i hi hd p q
  have h := (addDenominators i hi hd (add i hi hd p q) r).2
  let a := p.x*q.y + p.y*q.x
  let b := p.y*q.y + p.x*q.x
  let P := 1 + d*p.x*q.x*p.y*q.y
  let Q := 1 - d*p.x*q.x*p.y*q.y
  rw [add_y, add_y, add_x]
  rw [add_x, add_y] at h
  change 1 - d*(a/P)*r.x*(b/Q)*r.y ≠ 0 at h
  have he : (1 - d*(a/P)*r.x*(b/Q)*r.y) * (P*Q) = P*Q-d*a*b*r.x*r.y := by
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
  have hn := he ▸ mul_ne_zero h (mul_ne_zero (show P ≠ 0 from hP) (show Q ≠ 0 from hQ))
  refine ⟨hn, ?_⟩
  change ((b/Q)*r.y + (a/P)*r.x) / (1 - d*(a/P)*r.x*(b/Q)*r.y) =
    (b*P*r.y + a*Q*r.x) / (P*Q - d*a*b*r.x*r.y)
  rw [← he, div_eq_div_iff h (he.symm ▸ hn)]
  have he' : ((b/Q)*r.y + (a/P)*r.x) * (P*Q) = b*P*r.y + a*Q*r.x := by
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
  rw [← mul_left_comm, he', mul_comm]

set_option maxHeartbeats 600000 in
theorem associativity (p q r : Affine d) :
    add i hi hd (add i hi hd p q) r = add i hi hd p (add i hi hd q r) := by
  rw [add_comm i hi hd p (add i hi hd q r)]
  obtain ⟨x, y, hp⟩ := p
  obtain ⟨u, v, hq⟩ := q
  obtain ⟨w, z, hr⟩ := r
  ext
  · rw [(tripleX i hi hd ⟨x,y,hp⟩ ⟨u,v,hq⟩ ⟨w,z,hr⟩).2,
         (tripleX i hi hd ⟨u,v,hq⟩ ⟨w,z,hr⟩ ⟨x,y,hp⟩).2]
    apply (div_eq_div_iff (tripleX i hi hd ⟨x,y,hp⟩ ⟨u,v,hq⟩ ⟨w,z,hr⟩).1
      (tripleX i hi hd ⟨u,v,hq⟩ ⟨w,z,hr⟩ ⟨x,y,hp⟩).1).2
    linear_combination
      (-x*u^4*v^3*w^2*z*d^2 -x*u^4*v*w^2*z*d -x*u^3*v^4*w*z^2*d^2
       -x*u^3*v^2*w^3*d -x*u^3*v^2*w*d +x*u^2*v^3*z^3*d -x*u^2*v^3*z*d
       +x*u*v^4*w*z^2*d +y*u^4*v^3*w*z^2*d^2 +y*u^4*v*w*z^2*d +y*u^3*v^4*w^2*z*d^2
       +y*u^3*v^2*z^3*d -y*u^3*v^2*z*d -y*u^2*v^3*w^3*d -y*u^2*v^3*w*d -y*u*v^4*w^2*z*d)*hp +
      (x^3*u^2*v*w^2*z*d +x^3*u*v^2*w*z^2*d -x^2*y*u^2*v*w^3*d -x^2*y*u^2*v*w*d
       -x^2*y*u*v^2*z^3*d +x^2*y*u*v^2*z*d -x*y^2*u^2*v*z^3*d +x*y^2*u^2*v*z*d
       -x*y^2*u*v^2*w^3*d -x*y^2*u*v^2*w*d +x*u^2*v*w^2*z*d +x*u*v^2*w*z^2*d
       +y^3*u^2*v*w*z^2*d +y^3*u*v^2*w^2*z*d -y*u^2*v*w*z^2*d -y*u*v^2*w^2*z*d)*hq +
      (x^3*u^3*v^2*w*d +x^3*u^2*v^3*z*d +x^2*y*u^4*v^3*w*d^2 +x^2*y*u^4*v*w*d
       -x^2*y*u^3*v^4*z*d^2 +x^2*y*u*v^4*z*d -x*y^2*u^4*v^3*z*d^2 -x*y^2*u^4*v*z*d
       +x*y^2*u^3*v^4*w*d^2 -x*y^2*u*v^4*w*d +x*u^3*v^2*w*d +x*u^2*v^3*z*d
       -y^3*u^3*v^2*z*d -y^3*u^2*v^3*w*d +y*u^3*v^2*z*d +y*u^2*v^3*w*d)*hr
  · rw [(tripleY i hi hd ⟨x,y,hp⟩ ⟨u,v,hq⟩ ⟨w,z,hr⟩).2,
         (tripleY i hi hd ⟨u,v,hq⟩ ⟨w,z,hr⟩ ⟨x,y,hp⟩).2]
    apply (div_eq_div_iff (tripleY i hi hd ⟨x,y,hp⟩ ⟨u,v,hq⟩ ⟨w,z,hr⟩).1
      (tripleY i hi hd ⟨u,v,hq⟩ ⟨w,z,hr⟩ ⟨x,y,hp⟩).1).2
    linear_combination
      (x*u^4*v^3*w*z^2*d^2 +x*u^4*v*w*z^2*d +x*u^3*v^4*w^2*z*d^2 +x*u^3*v^2*z^3*d
       -x*u^3*v^2*z*d -x*u^2*v^3*w^3*d -x*u^2*v^3*w*d -x*u*v^4*w^2*z*d
       -y*u^4*v^3*w^2*z*d^2 -y*u^4*v*w^2*z*d -y*u^3*v^4*w*z^2*d^2 -y*u^3*v^2*w^3*d
       -y*u^3*v^2*w*d +y*u^2*v^3*z^3*d -y*u^2*v^3*z*d +y*u*v^4*w*z^2*d)*hp +
      (-x^3*u^2*v*w*z^2*d -x^3*u*v^2*w^2*z*d +x^2*y*u^2*v*z^3*d -x^2*y*u^2*v*z*d
       +x^2*y*u*v^2*w^3*d +x^2*y*u*v^2*w*d +x*y^2*u^2*v*w^3*d +x*y^2*u^2*v*w*d
       +x*y^2*u*v^2*z^3*d -x*y^2*u*v^2*z*d -x*u^2*v*w*z^2*d -x*u*v^2*w^2*z*d
       -y^3*u^2*v*w^2*z*d -y^3*u*v^2*w*z^2*d +y*u^2*v*w^2*z*d +y*u*v^2*w*z^2*d)*hq +
      (x^3*u^3*v^2*z*d +x^3*u^2*v^3*w*d +x^2*y*u^4*v^3*z*d^2 +x^2*y*u^4*v*z*d
       -x^2*y*u^3*v^4*w*d^2 +x^2*y*u*v^4*w*d -x*y^2*u^4*v^3*w*d^2 -x*y^2*u^4*v*w*d
       +x*y^2*u^3*v^4*z*d^2 -x*y^2*u*v^4*z*d +x*u^3*v^2*z*d +x*u^2*v^3*w*d
       -y^3*u^3*v^2*w*d -y^3*u^2*v^3*z*d +y*u^3*v^2*w*d +y*u^2*v^3*z*d)*hr

/-- No external elliptic-curve group model: associativity is a polynomial
identity on the complete affine law. -/
@[instance_reducible]
def group : AddCommGroup (Affine d) where
  add := add i hi hd
  zero := zero
  neg := neg
  add_assoc := associativity i hi hd
  add_comm := add_comm i hi hd
  add_zero := add_zero i hi hd
  zero_add a := (add_comm i hi hd zero a).trans (add_zero i hi hd a)
  neg_add_cancel := neg_add i hi hd
  nsmul := CompElliptic.binNsmul (add i hi hd) zero
  nsmul_zero x := CompElliptic.binNsmul_zero _ _ x
  nsmul_succ n x := CompElliptic.binNsmul_succ (associativity i hi hd) (add_zero i hi hd) n x
  zsmul := @zsmulRec (Affine d) ⟨zero⟩ ⟨add i hi hd⟩ ⟨neg⟩ (CompElliptic.binNsmul (add i hi hd) zero)
  zsmul_zero' x := CompElliptic.binNsmul_zero _ _ x
  zsmul_succ' n x := CompElliptic.binNsmul_succ (associativity i hi hd) (add_zero i hi hd) n x

end Zcash.Pools.Sapling.Statement.Edwards
