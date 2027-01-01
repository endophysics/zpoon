module

public import Zcash.Primitives.PHGR.TargetLaws
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Zcash.Primitives.EthLib.Cryptography.Proofs.PowMod

/-! Norms show that both stages of the target tower are fields. The only
nonresidue certificates are two small-base modular powers checked by Lean. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography.PowMod

namespace Fq2

/-- The norm to the base field. -/
def norm (a : Fq2) : Fq := a.re * a.re + a.im * a.im

@[simp] theorem norm_mul (a b : Fq2) : (a * b).norm = a.norm * b.norm := by
  rw [mul_components]
  change (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
    (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) = _
  unfold norm
  ring

@[simp] theorem norm_xi : xi.norm = 82 := by decide +kernel

theorem not_cube_xi (z : Fq2) : z * z * z ≠ xi := by
  intro h
  have hn := congrArg norm h
  simp only [norm_mul, norm_xi] at hn
  exact pow_ne_natCast 3 82 (by decide) (by decide) (by decide +kernel) z.norm
    (by simpa [pow_succ] using hn)

theorem not_square_xi (z : Fq2) : z * z ≠ xi := by
  intro h
  have hn := congrArg norm h
  simp only [norm_mul, norm_xi] at hn
  exact pow_ne_natCast 2 82 (by decide) (by decide) (by decide +kernel) z.norm
    (by simpa [pow_two] using hn)

theorem xi_ne_zero : xi ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : Fq) = 0 from congrArg im h)

/-- A nonzero ratio with cube `ξ` cannot exist. -/
theorem cube_eq_xi_mul_cube {a b : Fq2} (h : a * a * a = b * b * b * xi) : b = 0 := by
  by_contra hb
  apply not_cube_xi (a * b⁻¹)
  have he := mul_inv_cancel₀ hb
  linear_combination b⁻¹ ^ 3 * h + xi * ((b * b⁻¹)^2 + b * b⁻¹ + 1) * he

end Fq2

namespace Fq6

/-- The three cofactors in the adjugate of multiplication by `a`. -/
def adjugate (a : Fq6) : Fq6 :=
  ⟨a.c0 * a.c0 - a.c1 * a.c2 * Fq2.xi,
   a.c2 * a.c2 * Fq2.xi - a.c0 * a.c1,
   a.c1 * a.c1 - a.c0 * a.c2⟩

/-- The norm to the quadratic coefficient field. -/
def norm (a : Fq6) : Fq2 := (a * a.adjugate).c0

@[simp] theorem norm_mul (a b : Fq6) : (a * b).norm = a.norm * b.norm := by
  simp only [norm, adjugate, mul_c0, mul_c1, mul_c2]
  ring

@[simp] theorem norm_v : v.norm = Fq2.xi := by simp [v, norm, adjugate]

private theorem norm_eq_zero (a : Fq6) (h : a.norm = 0) : a = 0 := by
  obtain ⟨x, y, z⟩ := a
  let k := Fq2.xi
  let a0 := x*x - y*z*k
  let a1 := z*z*k - x*y
  let a2 := y*y - x*z
  have hn : x*a0 + (y*a2 + z*a1)*k = 0 := by
    simpa only [norm, adjugate, mul_c0] using h
  have h01 : a0*a0*a0 = a1*a1*a1*k := by
    dsimp only [a0, a1, a2] at hn ⊢
    linear_combination (x*a0 - z*a1*k) * hn
  have h1 := Fq2.cube_eq_xi_mul_cube h01
  have h0 : a0 = 0 := mul_self_eq_zero.mp (by
    dsimp only [a0, a1, a2] at hn h1 ⊢
    linear_combination x*hn + a2*k*h1)
  have h2k : a2*a2*k = 0 := by
    dsimp only [a0, a1, a2] at hn h1 ⊢
    linear_combination y*hn + a0*h1
  have h2 := mul_self_eq_zero.mp ((mul_eq_zero.mp h2k).resolve_right Fq2.xi_ne_zero)
  have hxy : x*x*x = y*y*y*k := by
    dsimp only [a0, a2] at h0 h2
    linear_combination x*h0 - y*k*h2
  have hy := Fq2.cube_eq_xi_mul_cube hxy
  have hx : x = 0 := mul_self_eq_zero.mp (by simpa [a0, hy] using h0)
  have hz : z*z*k = 0 := by simpa [a1, hy] using h1
  have hz' := mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right Fq2.xi_ne_zero)
  exact Fq6.ext hx hy hz'

/-- Inverse by the adjugate and quadratic norm. -/
def inverse (a : Fq6) : Fq6 :=
  let b := a.adjugate
  let d := a.norm⁻¹
  ⟨b.c0*d, b.c1*d, b.c2*d⟩

instance : Field Fq6 where
  inv := inverse
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Fq6.c0 h)⟩
  inv_zero := by apply Fq6.ext <;> simp [inverse, adjugate]
  mul_inv_cancel a ha := by
    have hn : a.norm * a.norm⁻¹ = 1 := mul_inv_cancel₀ (fun h => ha (norm_eq_zero a h))
    apply Fq6.ext
    · simp only [mul_c0, inverse, one_c0]
      generalize a.norm⁻¹ = d at hn ⊢
      simp only [norm, mul_c0] at hn
      linear_combination hn
    · simp only [mul_c1, inverse, adjugate, one_c1]
      ring
    · simp only [mul_c2, inverse, adjugate, one_c2]
      ring
  div a b := a * b.inverse
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _

theorem not_square_v (a : Fq6) : a * a ≠ v := by
  intro h
  have hn := congrArg norm h
  simp only [norm_mul, norm_v] at hn
  exact Fq2.not_square_xi a.norm hn

end Fq6

namespace Fq12

/-- The norm to the cubic subfield. -/
def norm (a : Fq12) : Fq6 := a.c0 * a.c0 - a.c1 * a.c1 * Fq6.v

private theorem norm_eq_zero (a : Fq12) (h : a.norm = 0) : a = 0 := by
  have he := sub_eq_zero.mp h
  have h1 : a.c1 = 0 := by
    by_contra h1
    apply Fq6.not_square_v (a.c0 * a.c1⁻¹)
    have hn := mul_inv_cancel₀ h1
    linear_combination (a.c1⁻¹)^2 * he + Fq6.v * (a.c1 * a.c1⁻¹ + 1) * hn
  exact Fq12.ext (mul_self_eq_zero.mp (by simpa [h1] using he)) h1

/-- Inverse by conjugation and the cubic norm. -/
def inverse (a : Fq12) : Fq12 :=
  let d := a.norm⁻¹
  ⟨a.c0*d, -(a.c1*d)⟩

instance : Field Fq12 where
  inv := inverse
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Fq12.c0 h)⟩
  inv_zero := by apply Fq12.ext <;> simp [inverse]
  mul_inv_cancel a ha := by
    have hn : a.norm * a.norm⁻¹ = 1 := mul_inv_cancel₀ (fun h => ha (norm_eq_zero a h))
    apply Fq12.ext
    · simp only [mul_c0, inverse, one_c0]
      generalize a.norm⁻¹ = d at hn ⊢
      rw [norm] at hn
      linear_combination hn
    · simp only [mul_c1, inverse, one_c1]
      ring
  div a b := a * b.inverse
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _

end Fq12

namespace Fq2

def coefficients : (Fq × Fq) ≃ Fq2 where
  toFun x := mk x.1 x.2
  invFun x := (x.re, x.im)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Fq2 := Finite.of_injective _ coefficients.symm.injective

theorem card_eq : Nat.card Fq2 = q ^ 2 := by
  rw [← Nat.card_congr coefficients, Nat.card_prod, Nat.card_zmod, pow_two]

end Fq2

namespace Fq6

def coefficients : (Fq2 × Fq2 × Fq2) ≃ Fq6 where
  toFun x := ⟨x.1, x.2.1, x.2.2⟩
  invFun x := (x.c0, x.c1, x.c2)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Fq6 := Finite.of_injective _ coefficients.symm.injective

theorem card_eq : Nat.card Fq6 = q ^ 6 := by
  rw [← Nat.card_congr coefficients]
  simp only [Nat.card_prod, Fq2.card_eq, ← pow_add]

end Fq6

namespace Fq12

def coefficients : (Fq6 × Fq6) ≃ Fq12 where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.c0, x.c1)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Fq12 := Finite.of_injective _ coefficients.symm.injective

theorem card_eq : Nat.card Fq12 = q ^ 12 := by
  rw [← Nat.card_congr coefficients]
  simp only [Nat.card_prod, Fq6.card_eq, ← pow_add]

end Fq12

end Zcash.Primitives.PHGR
