module

public import Zcash.Primitives.PHGR.Pairing
public import Zcash.Primitives.PHGR.TargetField
import Zcash.Primitives.EthLib.Cryptography.Proofs.PowMod

@[expose] public section

namespace Zcash.Primitives.PHGR

namespace Represented

/-- The nonvertical line in the ambient curve after the sextic untwist.
The twist point `(x,y)` becomes `(xw²,yw³)` and its slope `m` becomes `mw`. -/
def untwistedLine (p : EvaluationPoint) (x y m : Fq2) : Fq12 :=
  Fq12.ofFq2 (Fq2.ofFq p.2) - Fq12.ofFq2 y * Fq12.w ^ 3 -
    Fq12.ofFq2 m * Fq12.w * (Fq12.ofFq2 (Fq2.ofFq p.1) - Fq12.ofFq2 x * Fq12.w ^ 2)

/-- The sparse nonvertical multiplication factor represents a geometric line. -/
theorem nonvertical_eq_untwistedLine (p : EvaluationPoint) (x y m : Fq2) :
    nonvertical p x y m = untwistedLine p x y m := by
  rw [untwistedLine, pow_succ _ 2, Fq12.w_sq]
  apply Fq12.ext <;> apply Fq6.ext <;> simp [nonvertical, Fq12.ofFq2, Fq12.ofFq6, Fq12.w,
    Fq6.v, Fq2.mulFp_eq, sub_eq_add_neg, mul_comm, mul_assoc]
  rw [add_comm]

/-- The represented pairing: the geometric line chain raised to the
reduction exponent, with ordinary powers in the target quotient ring. -/
def optimalAte (p : G1) (s : G2) : Fq12 := optimalAteLines p s ^ finalExponent

end Represented

theorem pairing_eq_optimalAte (p : G1) (s : G2) : pairing p s = Represented.optimalAte p s :=
  (Fq12.pow_eq (miller p s) finalExponent).trans
    (congrArg (fun x : Fq12 => x ^ finalExponent) (miller_eq_optimalAteLines p s))

private theorem reduce_product (pairs : List (G1 × G2)) (f : Fq12) (n : Nat) :
    (pairs.foldl (fun g (p, s) => g * Represented.optimalAteLines p s) f) ^ n =
      pairs.foldl (fun g (p, s) => g * Represented.optimalAteLines p s ^ n) (f ^ n) := by
  induction pairs generalizing f with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨p, s⟩ := pair
    simp only [List.foldl_cons, ih, mul_pow]

/-- One reduction of a product of Miller values tests exactly the product of
individually reduced, represented pairings. -/
theorem pairingProductOne_iff_reduced (pairs : List (G1 × G2)) : PairingProductOne pairs ↔
    pairs.foldl (fun f (p, s) => f * Represented.optimalAte p s) 1 = 1 := by
  unfold PairingProductOne
  simp only [Fq12.pow_eq, reduce_product, one_pow, Represented.optimalAte]

/-- Executable pairings are interchangeable with the represented pairings in
products; the verifier need not spend one exponentiation per pair. -/
theorem pairingProductOne_iff_pairing (pairs : List (G1 × G2)) : PairingProductOne pairs ↔
    pairs.foldl (fun f (p, s) => f * pairing p s) 1 = 1 := by
  rw [pairingProductOne_iff_reduced]
  simp only [pairing_eq_optimalAte]

/-- Reduction is trivial on a nonzero element of the degree-six subfield. -/
theorem reduce_subfield {x : Fq6} (hx : x ≠ 0) : Fq12.ofFq6 x ^ finalExponent = 1 := by
  have hexp : finalExponent = (q ^ 6 - 1) * ((q ^ 6 + 1) / r) := by decide +kernel
  let _ : Fintype Fq6 := Fintype.ofFinite _
  have hx' := FiniteField.pow_card_sub_one_eq_one x hx
  rw [← Nat.card_eq_fintype_card, Fq6.card_eq] at hx'
  rw [hexp, ← map_pow, pow_mul, hx', one_pow, map_one]

/-- A vertical line through an untwisted finite point is a cubic-subfield
element. The evaluation is nonzero when the G1 abscissa is nonzero. -/
theorem reduce_vertical {p : EvaluationPoint} (hx : p.1 ≠ 0) (x : Fq2) :
    (Fq12.ofFq2 (Fq2.ofFq p.1) - Fq12.ofFq2 x * Fq12.w ^ 2) ^ finalExponent = 1 := by
  have he : Fq12.ofFq2 (Fq2.ofFq p.1) - Fq12.ofFq2 x * Fq12.w ^ 2 =
      Fq12.ofFq6 ⟨Fq2.ofFq p.1, -x, 0⟩ := by
    rw [Fq12.w_sq]
    apply Fq12.ext <;> apply Fq6.ext <;> simp [Fq12.ofFq2, Fq12.ofFq6, Fq6.v]
  rw [he]
  apply reduce_subfield
  intro h
  exact hx (congrArg (fun a : Fq6 => a.c0.re) h)

namespace G1

open EthLib.Cryptography.PowMod

theorem affine_x_ne_zero {x y : Fq} (h : OnCurve (.point x y)) : x ≠ 0 := by
  rintro rfl
  change y * y = 0 * 0 * 0 + 3 at h
  simp only [zero_mul, zero_add] at h
  exact pow_ne_natCast 2 3 (by decide) (by decide) (by decide +kernel) y
    (by simpa [pow_two] using h)

theorem affine_y_ne_zero {x y : Fq} (h : OnCurve (.point x y)) : y ≠ 0 := by
  rintro rfl
  change 0 * 0 = x * x * x + 3 at h
  have hx : x * x * x = -(3 : Fq) := by
    linear_combination -h
  have hn : ((q - 3 : Nat) : Fq) = -(3 : Fq) := by decide +kernel
  exact pow_ne_natCast 3 (q - 3) (by decide) (by decide) (by decide +kernel) x
    (by simpa [pow_succ, hn] using hx)

end G1

private theorem lineValue_ne_zero {p : EvaluationPoint} (hy : p.2 ≠ 0) (a b : G2) :
    lineValue p a b ≠ 0 := by
  cases a <;> cases b <;> simp only [lineValue]
  any_goals exact one_ne_zero
  split
  · exact one_ne_zero
  · intro h
    exact hy (congrArg (fun f : Fq12 => f.c0.c0.re) h)

private theorem binaryChain_ne_zero {p : EvaluationPoint} (hy : p.2 ≠ 0) (s : G2)
    (n : Nat) (t : G2) {f : Fq12} (hf : f ≠ 0) :
    (Represented.binaryChain p s n t f).2 ≠ 0 := by
  induction n generalizing t f with
  | zero => exact hf
  | succ n ih =>
    simp only [Represented.binaryChain]
    have hn := mul_ne_zero (mul_ne_zero hf hf) (lineValue_ne_zero hy t t)
    split
    · exact ih _ (mul_ne_zero hn (lineValue_ne_zero hy (G2.add t t) s))
    · exact ih _ hn

theorem optimalAteLines_ne_zero (p : G1) (s : G2) (hp : G1.OnCurve p) :
    Represented.optimalAteLines p s ≠ 0 := by
  cases p with
  | infinity => exact one_ne_zero
  | point x y =>
    cases s with
    | infinity => exact one_ne_zero
    | point sx sy =>
      have hy := G1.affine_y_ne_zero hp
      simp only [Represented.optimalAteLines]
      exact mul_ne_zero (mul_ne_zero (binaryChain_ne_zero hy _ _ _ one_ne_zero)
        (lineValue_ne_zero hy _ _)) (lineValue_ne_zero hy _ _)

/-- The reduced value lies in the `r`-th roots of unity of the target field. -/
theorem pairing_pow_scalar_eq_one (p : G1) (s : G2) (hp : G1.OnCurve p) :
    pairing p s ^ r = 1 := by
  have hdiv : finalExponent * r = q ^ 12 - 1 := by decide +kernel
  let _ : Fintype Fq12 := Fintype.ofFinite _
  rw [pairing_eq_optimalAte, Represented.optimalAte, ← pow_mul, hdiv, ← Fq12.card_eq,
    Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (optimalAteLines_ne_zero p s hp)

end Zcash.Primitives.PHGR
