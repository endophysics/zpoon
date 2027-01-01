module

public import Zcash.Primitives.PHGR.PairingLaws

/-! Negating the G1 evaluation point pairs each Miller factor with one whose
product lies in the eliminated degree-six subfield. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

private theorem paired_mul_c1_eq_zero {a b c d : Fq12}
    (hab : (a * b).c1 = 0) (hcd : (c * d).c1 = 0) :
    ((a * c) * (b * d)).c1 = 0 := by
  rw [mul_mul_mul_comm (a := a) (b := c) (c := b) (d := d)]
  simp only [Fq12.mul_c1 (a * b) (c * d), hab, hcd, mul_zero, zero_mul, add_zero]

private theorem nonvertical_neg_product_c1 (x y : Fq) (a b m : Fq2) :
    (nonvertical (x, -y) a b m * nonvertical (x, y) a b m).c1 = 0 := by
  have hy : Fq2.ofFq (-y) = -Fq2.ofFq y := by
    apply EthLib.Cryptography.Fp2.ext
    · rfl
    · change (0 : Fq) = -0
      simp
  have h0 : (nonvertical (x, -y) a b m).c0 = -(nonvertical (x, y) a b m).c0 := by
    apply Fq6.ext <;> simp [nonvertical, hy]
  have h1 : (nonvertical (x, -y) a b m).c1 = (nonvertical (x, y) a b m).c1 := rfl
  rw [Fq12.mul_c1, h0, h1, neg_mul, mul_comm (nonvertical (x, y) a b m).c1,
    neg_add_cancel]

private theorem lineValue_neg_product_c1 (x y : Fq) (a b : G2) :
    (lineValue (x, -y) a b * lineValue (x, y) a b).c1 = 0 := by
  cases a with
  | infinity => simp [lineValue]
  | point xa ya =>
    cases b with
    | infinity => simp [lineValue]
    | point xb yb =>
      cases h : Affine.slope xa ya xb yb with
      | none => simp [lineValue, h]
      | some m => simpa only [lineValue, h] using nonvertical_neg_product_c1 x y xa ya m

private theorem binaryChain_neg_product_c1 (x y : Fq) (s : G2) (n : Nat) (t : G2)
    {f g : Fq12} (h : (f * g).c1 = 0) :
    (Represented.binaryChain (x, -y) s n t f).1 = (Represented.binaryChain (x, y) s n t g).1 ∧
    ((Represented.binaryChain (x, -y) s n t f).2 *
      (Represented.binaryChain (x, y) s n t g).2).c1 = 0 := by
  induction n generalizing t f g with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    simp only [Represented.binaryChain]
    have hd := paired_mul_c1_eq_zero (paired_mul_c1_eq_zero h h)
      (lineValue_neg_product_c1 x y t t)
    split_ifs
    · exact ih _ (paired_mul_c1_eq_zero hd (lineValue_neg_product_c1 x y (G2.add t t) s))
    · exact ih _ hd

private theorem optimalAteLines_neg_product_c1 (p : G1) (s : G2) :
    (Represented.optimalAteLines p.neg s * Represented.optimalAteLines p s).c1 = 0 := by
  cases p with
  | infinity => simp [G1.neg, Affine.neg, Represented.optimalAteLines]
  | point x y =>
    cases s with
    | infinity => simp [G1.neg, Affine.neg, Represented.optimalAteLines]
    | point sx sy =>
      simp only [G1.neg, Affine.neg, Represented.optimalAteLines]
      obtain ⟨ht, hf⟩ := binaryChain_neg_product_c1 x y (.point sx sy) loopCount.log2
        (.point sx sy) (f := 1) (g := 1) (by simp)
      rw [ht]
      exact paired_mul_c1_eq_zero
        (paired_mul_c1_eq_zero hf (lineValue_neg_product_c1 _ _ _ _))
        (lineValue_neg_product_c1 _ _ _ _)

private theorem reduce_of_c1_eq_zero {a : Fq12} (h : a.c1 = 0) (ha : a ≠ 0) :
    a ^ finalExponent = 1 := by
  have he : a = Fq12.ofFq6 a.c0 := Fq12.ext rfl h
  have hc : a.c0 ≠ 0 := fun h0 => ha (Fq12.ext h0 h)
  rw [he]
  exact reduce_subfield hc

/-- The pairing is nonzero for an admitted G1 evaluation point. -/
theorem pairing_nonzero (p : G1) (s : G2) (hp : G1.OnCurve p) : pairing p s ≠ 0 := by
  rw [pairing_eq_optimalAte, Represented.optimalAte]
  exact pow_ne_zero _ (optimalAteLines_ne_zero p s hp)

/-- Negating the G1 argument is equivalent to inverting the reduced pairing. -/
theorem pairing_neg_left (p : G1) (s : G2) (hp : G1.OnCurve p) :
    pairing p.neg s = (pairing p s)⁻¹ := by
  have hpn : G1.OnCurve p.neg := by
    cases p with
    | infinity => exact hp
    | point x y =>
      change (-y) * (-y) = Affine.rhs G1.b x
      rwa [neg_mul_neg]
  have hm : pairing p.neg s * pairing p s = 1 := by
    simp only [pairing_eq_optimalAte, Represented.optimalAte, ← mul_pow]
    exact reduce_of_c1_eq_zero (optimalAteLines_neg_product_c1 p s)
      (mul_ne_zero (optimalAteLines_ne_zero p.neg s hpn) (optimalAteLines_ne_zero p s hp))
  calc
    pairing p.neg s = (pairing p.neg s * pairing p s) * (pairing p s)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (pairing_nonzero p s hp), mul_one]
    _ = (pairing p s)⁻¹ := by rw [hm, one_mul]

/-- A signed two-pair product compares one pairing with another. -/
theorem pairingProductOne_iff_eq {p q : G1} {s t : G2} (hq : G1.OnCurve q) :
    PairingProductOne [(p, s), (q.neg, t)] ↔ pairing p s = pairing q t := by
  rw [pairingProductOne_iff_pairing]
  simp only [List.foldl_cons, List.foldl_nil, one_mul, pairing_neg_left q t hq,
    mul_inv_eq_iff_eq_mul₀ (pairing_nonzero q t hq)]

/-- A signed three-pair product compares one pairing with two pairings. -/
theorem pairingProductOne_iff_eq_mul {p q u : G1} {s t v : G2}
    (hq : G1.OnCurve q) (hu : G1.OnCurve u) :
    PairingProductOne [(p, s), (q.neg, t), (u.neg, v)] ↔
      pairing p s = pairing q t * pairing u v := by
  rw [pairingProductOne_iff_pairing]
  simp only [List.foldl_cons, List.foldl_nil, one_mul, pairing_neg_left q t hq,
    pairing_neg_left u v hu, mul_inv_eq_iff_eq_mul₀ (pairing_nonzero u v hu),
    mul_inv_eq_iff_eq_mul₀ (pairing_nonzero q t hq), mul_comm (pairing u v) (pairing q t)]

end Zcash.Primitives.PHGR
