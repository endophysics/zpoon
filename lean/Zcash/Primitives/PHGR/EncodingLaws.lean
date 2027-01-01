module

public import Zcash.Primitives.PHGR.Encoding
import Zcash.Primitives.EthLib.Base.Proofs.Except
import Zcash.Primitives.PHGR.FieldLaws
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! The decoder is complete for the independent, exact-byte representation relation. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

private theorem eq_or_eq_neg_of_mul_self_eq {F : Type} [Field F] {x y : F}
    (h : x * x = y * y) : x = y ∨ x = -y := by
  have hzero : (x - y) * (x + y) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hzero).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

-- The base-field candidate is x^((q + 1) / 4), so its square is x or -x.
private theorem candidate_fourth (x : Fq) :
    let c := x * Fq.invSqrtCandidate x
    (c * c) * (c * c) = x * x := by
  intro c
  have he : c = x ^ ((q + 1) / 4) := by
    change x * Fq.pow x ((q - 3) / 4) = _
    rw [Fq.pow_eq, ← pow_succ', show (q - 3) / 4 + 1 = (q + 1) / 4 by decide]
  rw [he, ← pow_add, ← pow_add,
    show (q + 1) / 4 + (q + 1) / 4 + ((q + 1) / 4 + (q + 1) / 4) = q + 1 by decide,
    pow_succ, ZMod.pow_card]

private theorem sqrtFq_complete {a y : Fq} (hy : y * y = a) :
    ∃ c, Fq.sqrt a = some c ∧ c * c = a := by
  subst a
  let c := (y * y) * Fq.invSqrtCandidate (y * y)
  have he : c * c = y * y := by
    have hc : c = y ^ ((q - 1) / 2 + 1) := by
      change y * y * Fq.pow (y * y) ((q - 3) / 4) = _
      rw [Fq.pow_eq, ← pow_two, ← pow_mul, ← pow_add]
      exact congrArg (y ^ ·) (by decide)
    rw [hc, ← pow_add,
      show (q - 1) / 2 + 1 + ((q - 1) / 2 + 1) = q + 1 by decide, pow_succ, ZMod.pow_card]
  refine ⟨c, ?_, he⟩
  change (if c * c = y * y then some c else none) = some c
  rw [ite_eq_left he]

private theorem sqrtOfNormRoot_sq {a : Fq2} {s : Fq}
    (hs : s * s = a.re * a.re + a.im * a.im) :
    Fp2.sqrtOfNormRoot a s * Fp2.sqrtOfNormRoot a s = a := by
  rcases a with ⟨a₀, a₁⟩
  change s * s = a₀ * a₀ + a₁ * a₁ at hs
  by_cases h₁ : a₁ = 0
  · subst a₁
    let c := a₀ * Fq.invSqrtCandidate a₀
    have hout : Fp2.sqrtOfNormRoot (Fq2.mk a₀ 0) s =
        if c * c = a₀ then Fq2.mk c 0 else Fq2.mk 0 c := by
      change (if decide ((0 : Fq) = 0) = true then
        (if decide (c * c = a₀) = true then Fq2.mk c 0 else Fq2.mk 0 c) else _) = _
      simp
    change Fp2.sqrtOfNormRoot (Fq2.mk a₀ 0) s * Fp2.sqrtOfNormRoot (Fq2.mk a₀ 0) s = Fq2.mk a₀ 0
    rw [hout]
    by_cases hc : c * c = a₀
    · rw [ite_eq_left hc, Fq2.mul_components]
      apply Fp2.ext <;> simp [Fq2.mk, Fq2.re, Fq2.im, hc]
    · have hneg : c * c = -a₀ :=
        (eq_or_eq_neg_of_mul_self_eq (candidate_fourth a₀)).resolve_left hc
      rw [ite_eq_right hc, Fq2.mul_components]
      apply Fp2.ext <;> simp [Fq2.mk, Fq2.re, Fq2.im, hneg]
  · let half : Fq := (2 : Fq)⁻¹
    let u := (a₀ + s) * half
    let t := Fq.invSqrtCandidate u
    let c := u * t
    let d := a₁ * (c * (t * t) * half)
    have hhalf : 2 * half = 1 := mul_inv_cancel₀ (by decide)
    have hu : 2 * u = a₀ + s := by
      change 2 * ((a₀ + s) * half) = _
      linear_combination (a₀ + s) * hhalf
    have hune : u ≠ 0 := by
      intro h
      rw [h, mul_zero] at hu
      exact h₁ (mul_self_eq_zero.mp (show a₁ * a₁ = 0 by
        linear_combination -hs - (s - a₀) * hu))
    have hcne : c ≠ 0 := by
      intro hc
      have hu0 := candidate_fourth u
      change (c * c) * (c * c) = u * u at hu0
      simp only [hc, mul_zero] at hu0
      exact hune (mul_self_eq_zero.mp hu0.symm)
    -- The computed inverse factor gives the imaginary part in either branch.
    have hcd : c * d + d * c = a₁ := by
      have ht : (c * c) * (t * t) = 1 := by
        apply (mul_left_cancel₀ (mul_ne_zero hune hune) (b := c * c * (t * t)) (c := 1))
        change (u * u) * ((u * t) * (u * t) * (t * t)) = (u * u) * 1
        rw [show (u * u) * ((u * t) * (u * t) * (t * t)) = (c * c) * (c * c) by
          change _ = ((u * t) * (u * t)) * ((u * t) * (u * t)); ring, candidate_fourth u, mul_one]
      change c * (a₁ * (c * (t * t) * half)) + (a₁ * (c * (t * t) * half)) * c = a₁
      linear_combination a₁ * half * 2 * ht + a₁ * hhalf
    have hout : Fp2.sqrtOfNormRoot (Fq2.mk a₀ a₁) s =
        if c * c = u then Fq2.mk c d else Fq2.mk d c := by
      change (if decide (a₁ = 0) = true then _ else
        (if decide (c * c = u) = true then Fq2.mk c d else Fq2.mk d c)) = _
      simp [h₁]
    have hreal (z : Fq) (hz : 4 * c * c * (z - a₀) = 0) : z = a₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
        (mul_ne_zero (mul_ne_zero (by decide) hcne) hcne))
    change Fp2.sqrtOfNormRoot (Fq2.mk a₀ a₁) s * Fp2.sqrtOfNormRoot (Fq2.mk a₀ a₁) s =
      Fq2.mk a₀ a₁
    rw [hout]
    by_cases hc : c * c = u
    · have hpos : 2 * (c * c) = a₀ + s := by rw [hc, hu]
      have hr : c * c - d * d = a₀ := hreal _ (by
        linear_combination (2 * c * c - a₀ + s) * hpos + hs - (2 * c * d + a₁) * hcd)
      rw [ite_eq_left hc, Fq2.mul_components]
      exact Fp2.ext hr hcd
    · have hn : c * c = -u := (eq_or_eq_neg_of_mul_self_eq (candidate_fourth u)).resolve_left hc
      have hneg : 2 * (c * c) = -(a₀ + s) := by rw [hn, mul_neg, hu]
      have hr : d * d - c * c = a₀ := hreal _ (by
        linear_combination (2 * c * d + a₁) * hcd - (2 * c * c + a₀ - s) * hneg - hs)
      rw [ite_eq_right hc, Fq2.mul_components]
      exact Fp2.ext hr ((add_comm (d * c) (c * d)).trans hcd)

private theorem sqrtFq2_complete {a y : Fq2} (hy : y * y = a) :
    ∃ c, Fp2.sqrt a = some c ∧ c * c = a := by
  have hn : (y.re * y.re + y.im * y.im) * (y.re * y.re + y.im * y.im) =
      a.re * a.re + a.im * a.im := by
    rw [← hy, Fq2.mul_components]
    dsimp only [Fq2.mk, Fq2.re, Fq2.im]
    ring
  obtain ⟨s, hs, hsq⟩ := sqrtFq_complete hn
  change BaseField.sqrt (a.c0 * a.c0 + a.c1 * a.c1) = some s at hs
  by_cases hz : a.im = 0
  · have hnorm : a.re * a.re = a.re * a.re + a.im * a.im := by simp [hz]
    exact ⟨Fp2.sqrtOfNormRoot a a.re, by
      have hzero : BaseField.isZero a.c1 = true := decide_eq_true hz
      simp only [Fp2.sqrt, hzero, ite_true, Fp2.sqrtOfNormRoot], sqrtOfNormRoot_sq hnorm⟩
  · have hnonzero : BaseField.isZero a.c1 = false := decide_eq_false hz
    exact ⟨_, by simp only [Fp2.sqrt, hnonzero, Bool.false_eq_true, ite_false, hs, Option.map_some],
      sqrtOfNormRoot_sq hsq⟩

private theorem recoverY_of_onCurve {F : Type} [Field F] [DecidableEq F]
    {b x y : F} {sqrt : F → Option F} {sign : F → Bool}
    (complete : ∀ {a w}, w * w = a → ∃ c, sqrt a = some c ∧ c * c = a)
    (separate : ∀ {w}, w ≠ 0 → sign (-w) ≠ sign w)
    (hc : Affine.OnCurve b (.point x y)) :
    Affine.recoverY b sqrt sign x (sign y) = some y := by
  change y * y = Affine.rhs b x at hc
  obtain ⟨c, hr, hsq⟩ := complete hc
  have hselect : (if sign c = sign y then c else -c) = y := by
    rcases eq_or_eq_neg_of_mul_self_eq (hsq.trans hc.symm) with h | h
    · rw [h, ite_eq_left rfl]
    · by_cases hy : y = 0
      · simp [h, hy]
      · rw [h, ite_eq_right (separate hy), neg_neg]
  simp only [Affine.recoverY, hr, hselect, hc, and_self, ite_true]

private theorem g1_sign_separates {y : Fq} (h : y ≠ 0) : G1.sign (-y) ≠ G1.sign y := by
  let _ : NeZero y := ⟨h⟩
  have hn : (-y).toNat = q - y.toNat := ZMod.val_neg_of_ne_zero y
  have hy := Fq.toNat_lt y
  have hq : q % 2 = 1 := by decide
  by_cases hy' : y.toNat % 2 = 1
  · simp [G1.sign, hy', hn, show (q - y.toNat) % 2 ≠ 1 by omega]
  · simp [G1.sign, hy', hn, show (q - y.toNat) % 2 = 1 by omega]

private theorem g2_integer_mod (x : Fq2) : G2.ordinateInteger x % q = x.re.toNat := by
  rw [G2.ordinateInteger, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Fq.toNat_lt _)]

private theorem g2_integer_div (x : Fq2) : G2.ordinateInteger x / q = x.im.toNat := by
  rw [G2.ordinateInteger, Nat.add_comm, Nat.mul_comm x.im.toNat q,
    Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (Fq.toNat_lt _), Nat.zero_add]

private theorem g2_integer_injective : Function.Injective G2.ordinateInteger := by
  intro x y h
  apply Fp2.ext <;> apply ZMod.val_injective q
  · change x.re.toNat = y.re.toNat
    simpa only [g2_integer_mod] using congrArg (· % q) h
  · change x.im.toNat = y.im.toNat
    simpa only [g2_integer_div] using congrArg (· / q) h

private theorem g2_sign_separates {y : Fq2} (hy : y ≠ 0) : G2.sign (-y) ≠ G2.sign y := by
  have h : G2.ordinateInteger (-y) ≠ G2.ordinateInteger y := by
    intro h
    have h₂ : (2 : Fq2) ≠ 0 := by
      intro h₂
      exact (by decide : (2 : Fq) ≠ 0) (congrArg Fq2.re h₂)
    have hy' := g2_integer_injective h
    have hzero : (2 : Fq2) * y = 0 := by
      rw [two_mul]
      exact (congrArg (· + y) hy'.symm).trans (neg_add_cancel y)
    exact hy ((mul_eq_zero.mp hzero).resolve_left h₂)
  unfold G2.sign
  rw [neg_neg]
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

private theorem g1_tag_sign (s : Bool) : (pointTag 2 s == 3) = s := by cases s <;> decide
private theorem g2_tag_sign (s : Bool) : (pointTag 10 s == 11) = s := by cases s <;> decide

private theorem RawPoint.admitG1_of_represents {raw : RawPoint} {p : G1}
    (hp : raw.RepresentsG1 p) : raw.admitG1 = .ok ⟨p, hp⟩ := by
  obtain ⟨x, y, rfl, hr, hx, ht, hc⟩ := hp
  have hx' : Fq.ofNat raw.coordinate = x := hx ▸ Fq.ofNat_toNat x
  subst x
  have hs : (raw.tag == 3) = G1.sign y := by rw [ht, g1_tag_sign]
  have hrec : G1.recoverY (Fq.ofNat raw.coordinate) (raw.tag == 3) = some y := by
    rw [hs]
    exact recoverY_of_onCurve sqrtFq_complete g1_sign_separates hc
  have htag : raw.tag = pointTag 2 (raw.tag == 3) := by rw [hs, ht]
  simp only [RawPoint.admitG1, dite_eq_left htag, dite_eq_left hr]
  split
  · rename_i hnone
    rw [hrec] at hnone
    contradiction
  · rename_i y' hsome
    have hy : y' = y := Option.some.inj (hsome.symm.trans hrec)
    subst y'
    rfl

-- Rewrite the dependent root matcher without reducing the subgroup decision.
set_option linter.auxLemma false in
private theorem g2_decode_match_some {β : Type} {root : Option Fq2} {y : Fq2}
    {none : root = .none → β} {some : (a : Fq2) → root = .some a → β}
    (h : root = .some y) :
    RawPoint.admitG2.match_1 (fun _ => β) root none some = some y h := by
  subst root
  rfl

private theorem selectDite {α : Type} {P : Prop} {d : Decidable P}
    {yes : P → α} {no : ¬P → α} {z : α}
    (h : P) (next : yes h = z) : @dite α P d yes no = z :=
  (@dite_eq_left P d h α yes no).trans next

private theorem RawPoint.admitG2_of_represents {raw : RawPoint} {p : G2}
    (hp : raw.RepresentsG2 p) : raw.admitG2 = .ok ⟨p, hp⟩ := by
  obtain ⟨x, y, rfl, hr, hx, ht, hc, hsub⟩ := hp
  change G2.ordinateInteger x = raw.coordinate at hx
  have hx' : (⟨Fq.ofNat (raw.coordinate % q), Fq.ofNat (raw.coordinate / q)⟩ : Fq2) = x := by
    rw [← hx, g2_integer_mod, g2_integer_div, Fq.ofNat_toNat, Fq.ofNat_toNat]
    cases x
    rfl
  have hs : (raw.tag == 11) = G2.sign y := by rw [ht, g2_tag_sign]
  have hrec : G2.recoverY ⟨Fq.ofNat (raw.coordinate % q), Fq.ofNat (raw.coordinate / q)⟩
      (raw.tag == 11) = some y := by
    rw [hx', hs]
    exact recoverY_of_onCurve sqrtFq2_complete g2_sign_separates hc
  have htag : raw.tag = pointTag 10 (raw.tag == 11) := by rw [hs, ht]
  have hmul : G2.mul r (.point ⟨Fq.ofNat (raw.coordinate % q), Fq.ofNat (raw.coordinate / q)⟩ y) =
      .infinity := (congrArg (fun a => G2.mul r (.point a y)) hx').trans hsub.2
  unfold RawPoint.admitG2
  rw [dite_eq_left htag, dite_eq_left hr, g2_decode_match_some hrec]
  -- Use the represented subgroup witness without evaluating scalar multiplication.
  with_reducible refine selectDite ?_ ?_
  · with_reducible exact hmul
  · simp only [pure, Except.pure, Except.ok.injEq]
    with_reducible refine @Subtype.ext G2 raw.RepresentsG2 _ _ ?_
    with_reducible exact congrArg (fun a => Affine.point a y) hx'

private theorem RawProof.admit_of_represents {raw : RawProof} {p : Proof}
    (hp : raw.Represents p) : raw.admit = .ok ⟨p, hp⟩ := by
  cases p
  simp only [RawProof.admit, RawPoint.admitG1_of_represents hp.a,
    RawPoint.admitG1_of_represents hp.aPrime, RawPoint.admitG2_of_represents hp.b,
    RawPoint.admitG1_of_represents hp.bPrime, RawPoint.admitG1_of_represents hp.c,
    RawPoint.admitG1_of_represents hp.cPrime, RawPoint.admitG1_of_represents hp.k,
    RawPoint.admitG1_of_represents hp.h, EthLib.Base.ok_bind]
  rfl

/-- An independently admitted proof is recovered by decoding its original bytes. -/
theorem AdmittedProof.decode {original : ByteArray} (p : AdmittedProof original) :
    decodeProof original = .ok p := by
  cases p with
  | mk point size represents =>
    simp only [decodeProof, parseProof, dite_eq_left size, EthLib.Base.ok_bind,
      RawProof.admit_of_represents represents]
    rfl

/-- A raw proof represents at most one tuple of admitted points. -/
theorem RawProof.Represents.unique {raw : RawProof} {p p' : Proof}
    (hp : raw.Represents p) (hp' : raw.Represents p') : p = p' :=
  congrArg Subtype.val (Except.ok.inj ((RawProof.admit_of_represents hp).symm.trans
    (RawProof.admit_of_represents hp')))

/-- The standalone wire encoding has at most one admitted proof. -/
theorem AdmittedProof.unique {original : ByteArray} (p p' : AdmittedProof original) : p = p' :=
  Except.ok.inj (p.decode.symm.trans p'.decode)

end Zcash.Primitives.PHGR
