module

public import Zcash.Primitives.PHGR.TargetLaws
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.CharP.Algebra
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

def includeFq : Fq →+* Fq2 where
  toFun := ofFq
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    apply EthLib.Cryptography.Fp2.ext
    · rfl
    · change (0 : Fq) = 0 + 0
      simp
  map_mul' x y := by
    change mk (x*y) 0 = mk x 0 * mk y 0
    rw [mul_components]
    change mk (x*y) 0 = mk (x*y - 0*0) (x*0 + 0*y)
    simp

@[simp] theorem includeFq_apply (x : Fq) : includeFq x = mk x 0 := rfl

instance : CharP Fq2 q := charP_of_injective_ringHom includeFq.injective q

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

/-- The factor on `w` under the `q²`-power, since `w⁶ = ξ`. The
five nonconstant basis factors are closed values, shared across calls. -/
@[irreducible] private def frobeniusScale : Fq2 :=
  EthLib.Cryptography.Fp2.powNat Fq2.xi ((q ^ 2 - 1) / 6)

private def scale2 : Fq2 := frobeniusScale * frobeniusScale
private def scale3 : Fq2 := scale2 * frobeniusScale
private def scale4 : Fq2 := scale3 * frobeniusScale
private def scale5 : Fq2 := scale4 * frobeniusScale

/-- Frobenius squared fixes the quadratic coefficients; multiply each of
the remaining basis coordinates by its fixed diagonal factor. -/
private def frobeniusSquared (a : Fq12) : Fq12 :=
  ⟨⟨a.c0.c0, a.c0.c1 * scale2, a.c0.c2 * scale4⟩,
   ⟨a.c1.c0 * frobeniusScale, a.c1.c1 * scale3, a.c1.c2 * scale5⟩⟩

private theorem basis (a : Fq12) :
    a = ofFq2 a.c0.c0 + ofFq2 a.c1.c0 * w +
      ofFq2 a.c0.c1 * w ^ 2 + ofFq2 a.c1.c1 * w ^ 3 +
      ofFq2 a.c0.c2 * w ^ 4 + ofFq2 a.c1.c2 * w ^ 5 := by
  apply Fq12.ext <;> apply Fq6.ext <;> simp [ofFq2, w, Fq6.v, pow_succ]

private theorem frobeniusScale_eq : frobeniusScale = Fq2.xi ^ ((q ^ 2 - 1) / 6) := by
  unfold frobeniusScale
  exact EthLib.Cryptography.Fp2.powNat_eq_npow (inferInstance : Monoid Fq2) rfl (fun _ _ => rfl) _ _

private theorem w_pow_q_sq : w ^ (q ^ 2) = w * ofFq2 frobeniusScale := by
  conv_lhs => rw [show q ^ 2 = 1 + 6 * ((q ^ 2 - 1) / 6) by decide +kernel]
  rw [pow_add, pow_one, pow_mul, w_pow_six, ← map_pow, ← frobeniusScale_eq]

private theorem coefficient_pow_q_sq (c : Fq2) : c ^ (q ^ 2) = c := by
  let _ : Fintype Fq2 := Fintype.ofFinite _
  rw [← Fq2.card_eq, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card c

private theorem characteristic : CharP Fq12 q := charP_of_injective_ringHom (f := ofFq2)
  (fun _ _ h => congrArg (fun c : Fq12 => c.c0.c0) h) q

private def frob2 : Fq12 →+* Fq12 :=
  let _ := characteristic
  iterateFrobenius Fq12 q 2

private theorem frob2_coeff (c : Fq2) : frob2 (ofFq2 c) = ofFq2 c := by
  change (ofFq2 c) ^ (q ^ 2) = ofFq2 c
  rw [← map_pow, coefficient_pow_q_sq]

private theorem map_term (f : Fq12 →+* Fq12) (s : Fq2) (hc : ∀ c : Fq2, f (ofFq2 c) = ofFq2 c)
    (hw : f w = w * ofFq2 s) (c : Fq2) (i : Nat) :
    f (ofFq2 c * w ^ i) = ofFq2 (c * s ^ i) * w ^ i := by
  rw [map_mul, map_pow, hc, hw, mul_pow, ← map_pow, map_mul]
  ac_rfl

private theorem map_basis (f : Fq12 →+* Fq12) (s : Fq2) (hc : ∀ c : Fq2, f (ofFq2 c) = ofFq2 c)
    (hw : f w = w * ofFq2 s) (a : Fq12) :
    f a = ⟨⟨a.c0.c0, a.c0.c1 * s ^ 2, a.c0.c2 * s ^ 4⟩,
      ⟨a.c1.c0 * s, a.c1.c1 * s ^ 3, a.c1.c2 * s ^ 5⟩⟩ := by
  let b : Fq12 := ⟨⟨a.c0.c0, a.c0.c1 * s ^ 2, a.c0.c2 * s ^ 4⟩,
    ⟨a.c1.c0 * s, a.c1.c1 * s ^ 3, a.c1.c2 * s ^ 5⟩⟩
  change f a = b
  conv_lhs => rw [basis a]
  simp only [map_add]
  have term := map_term f s hc hw
  have first := term a.c1.c0 1
  simp only [pow_one] at first
  rw [first, term a.c0.c1 2, term a.c1.c1 3, term a.c0.c2 4, term a.c1.c2 5, hc]
  exact (basis b).symm

private theorem frobeniusSquared_eq (a : Fq12) : frobeniusSquared a = a ^ (q ^ 2) := by
  change frobeniusSquared a = frob2 a
  have two : frobeniusScale ^ 2 = scale2 := pow_two _
  have three : frobeniusScale ^ 3 = scale3 :=
    (pow_succ _ 2).trans (congrArg (· * frobeniusScale) two)
  have four : frobeniusScale ^ 4 = scale4 :=
    (pow_succ _ 3).trans (congrArg (· * frobeniusScale) three)
  have five : frobeniusScale ^ 5 = scale5 :=
    (pow_succ _ 4).trans (congrArg (· * frobeniusScale) four)
  let b : Fq12 :=
    ⟨⟨a.c0.c0, a.c0.c1 * frobeniusScale ^ 2, a.c0.c2 * frobeniusScale ^ 4⟩,
     ⟨a.c1.c0 * frobeniusScale, a.c1.c1 * frobeniusScale ^ 3, a.c1.c2 * frobeniusScale ^ 5⟩⟩
  have same : frobeniusSquared a = b :=
    Fq12.ext (Fq6.ext rfl (congrArg (a.c0.c1 * ·) two.symm) (congrArg (a.c0.c2 * ·) four.symm))
      (Fq6.ext rfl (congrArg (a.c1.c1 * ·) three.symm) (congrArg (a.c1.c2 * ·) five.symm))
  exact same.trans (map_basis frob2 frobeniusScale frob2_coeff w_pow_q_sq a).symm

private theorem easyFactors (a : Fq12) {m n h : Nat} (hm : m ≠ 0) (hh : h ≠ 0) :
    let b := a ^ (m + 1) * a⁻¹
    (b ^ n * b) ^ h = a ^ (m * (n + 1) * h) := by
  dsimp only
  by_cases zero : a = 0
  · rw [zero, inv_zero, mul_zero, ← pow_succ, zero_pow (Nat.succ_ne_zero n),
      zero_pow hh, zero_pow (mul_ne_zero (mul_ne_zero hm (Nat.succ_ne_zero n)) hh)]
  · rw [pow_succ, mul_assoc, mul_inv_cancel₀ zero, mul_one, ← pow_succ, ← pow_mul, ← pow_mul,
      Nat.mul_assoc]

private def hardExponent : Nat := (q ^ 4 - q ^ 2 + 1) / r

/-- Standard BN final exponentiation: remove the easy factors `q⁶ − 1`
and `q² + 1` with field Frobenius and one inverse, then use the existing
binary chain for the remaining exponent. Zero is mapped to zero too. -/
@[no_expose] def finalPower (a : Fq12) : Fq12 :=
  let easy := frobeniusSquared (frobeniusSquared (frobeniusSquared a)) * a.inverse
  ((frobeniusSquared easy) * easy).pow hardExponent

theorem finalPower_eq (a : Fq12) : a.finalPower = a.pow ((q ^ 12 - 1) / r) := by
  have six : frobeniusSquared (frobeniusSquared (frobeniusSquared a)) = a ^ (q ^ 6 - 1 + 1) := by
    simp only [frobeniusSquared_eq, ← pow_mul]
    exact congrArg (a ^ ·) (show q ^ 2 * q ^ 2 * q ^ 2 = q ^ 6 - 1 + 1 by decide +kernel)
  have factors : (q ^ 6 - 1) * (q ^ 2 + 1) * hardExponent = (q ^ 12 - 1) / r := by decide +kernel
  rw [finalPower, six]
  dsimp only
  rw [frobeniusSquared_eq, pow_eq, pow_eq, ← factors]
  exact easyFactors a (by decide +kernel) (by decide +kernel)

end Fq12

end Zcash.Primitives.PHGR
