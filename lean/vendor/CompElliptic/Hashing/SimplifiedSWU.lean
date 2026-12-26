/-
Copyright (c) 2026 CompElliptic Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Daira-Emma Hopwood
-/
module

public import CompElliptic.CurveForms.ShortWeierstrass
public import CompElliptic.Fields.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-! Deterministic field mapping from Zcash protocol §5.4.9.8. The stages up to
`sqrt_ratio` are shared by execution and algebraic certificates. The validity
proof for the remaining stages admits arbitrary square-root witnesses.
`sgn0` is ported here from upstream `Hashing/SignedLift.lean`. -/

namespace CompElliptic.Hashing

open CompElliptic.Fields CompElliptic.CurveForms.ShortWeierstrass

/-- The parity of the canonical nonnegative field representative. -/
def sgn0 {p : ℕ} (v : ZMod p) : Bool := decide (v.val % 2 = 1)

/-- Negation reverses parity on nonzero elements of an odd-modulus field. -/
theorem sgn0_neg_ne {p : ℕ} [NeZero p] (hp : Odd p) {v : ZMod p} (hv : v ≠ 0) :
    sgn0 (-v) ≠ sgn0 v := by
  have : NeZero v := ⟨hv⟩
  have hneg : (-v).val = p - v.val := ZMod.val_neg_of_ne_zero v
  have hlt : v.val < p := ZMod.val_lt v
  have hpos : 0 < v.val := Nat.pos_of_ne_zero fun h0 => hv ((ZMod.val_eq_zero v).mp h0)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  simp only [sgn0, hneg, ne_eq, decide_eq_decide]
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The product of nonsquares in a finite field is square. -/
theorem isSquare_mul_of_not_isSquare {a b : F}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, (mul_zero 0).symm⟩)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ ⟨0, (mul_zero 0).symm⟩)
  have hχa : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hχb : quadraticChar F b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  refine (quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0)).mp ?_
  rw [map_mul, hχa, hχb]
  ring

/-- `sqrt_ratio` specifies both the branch bit and the square of the root. -/
def SqrtRatioSpec (lam num div : F) (r : F × Bool) : Prop :=
  (r.2 = true ↔ IsSquare (num / div)) ∧
    r.1^2 = (if r.2 then num / div else lam * (num / div))

omit [Fintype F] [DecidableEq F] in
/-- Zero is square and has only the zero root, regardless of `lam`. -/
theorem SqrtRatioSpec.zero {lam num div : F} {r : F × Bool}
    (hr : SqrtRatioSpec lam num div r) (hz : num / div = 0) : r = (0, true) := by
  have hb : r.2 = true := hr.1.mpr (hz ▸ (show IsSquare (0 : F) from ⟨0, (mul_zero 0).symm⟩))
  have hs : r.1^2 = 0 := by simpa only [ite_eq_left hb, hz] using hr.2
  exact Prod.ext (by simpa only [sq, mul_self_eq_zero] using hs) hb

/-- Tonelli–Shanks implements `sqrt_ratio`. The second root exists by the field
law for the product of two nonsquares; access is proof-indexed, not defaulted. -/
def sqrtRatio (d : TonelliShanks F) (lam : F) (hlam : ¬ IsSquare lam) (num div : F) :
    { r : F × Bool // SqrtRatioSpec lam num div r } := by
  let a := num / div
  match h : d.sqrt? a with
  | some r =>
    have hr : r * r = a := d.sqrt?_mul_self h
    exact ⟨(r, true), iff_of_true rfl ⟨r, hr.symm⟩, by simpa [sq] using hr⟩
  | none =>
    have ha : ¬ IsSquare a := fun hs => by
      obtain ⟨r, hr⟩ := d.sqrt?_isSome_of_isSquare hs
      rw [h] at hr
      cases hr
    let opt := d.sqrt? (lam * a)
    have hs : opt.isSome := Option.isSome_iff_exists.mpr
      (d.sqrt?_isSome_of_isSquare (isSquare_mul_of_not_isSquare hlam ha))
    have hr : opt.get hs * opt.get hs = lam * a := d.sqrt?_mul_self (Option.some_get hs).symm
    exact ⟨(opt.get hs, false), iff_of_false Bool.false_ne_true ha, by simpa [sq] using hr⟩

/-- The deterministic stages through the input of `sqrt_ratio`. -/
structure SWUStages (F : Type*) where
  zuu : F
  ta : F
  x1Num : F
  xDiv : F
  xDivCubed : F
  gx1Num : F
  x2Num : F

/-- Parameters used by the selected protocol mapping. Only nonsquareness and
squareness at the exceptional abscissa are required of `Z`. -/
structure SSWUParams (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  E : SWCurve F
  A_nonzero : E.A ≠ 0
  Z : F
  Z_nonsquare : ¬ IsSquare Z
  d : TonelliShanks F
  lam : F
  lam_nonsquare : ¬ IsSquare lam
  θ : F
  θ_spec : θ * θ * lam = Z
  sgn : F → Bool
  exceptional_square : IsSquare ((E.B / (Z * E.A))^3 + E.A * (E.B / (Z * E.A)) + E.B)

namespace SSWUParams

/-- The curve cubic. -/
def g (G : SSWUParams F) (x : F) : F := x^3 + G.E.A * x + G.E.B

def stages (G : SSWUParams F) (u : F) : SWUStages F :=
  let zuu := G.Z * u^2
  let ta := zuu^2 + zuu
  let x1Num := G.E.B * (ta + 1)
  let xDiv := G.E.A * (if ta = 0 then G.Z else -ta)
  let xDivCubed := xDiv^3
  let gx1Num := (x1Num^2 + G.E.A * xDiv^2) * x1Num + G.E.B * xDivCubed
  ⟨zuu, ta, x1Num, xDiv, xDivCubed, gx1Num, zuu * x1Num⟩

theorem Z_nonzero (G : SSWUParams F) : G.Z ≠ 0 :=
  fun h => G.Z_nonsquare (h ▸ ⟨0, (mul_zero 0).symm⟩)

theorem xDiv_ne_zero (G : SSWUParams F) (u : F) : (G.stages u).xDiv ≠ 0 := by
  change G.E.A * (if (G.stages u).ta = 0 then G.Z else -(G.stages u).ta) ≠ 0
  split_ifs with h
  · exact mul_ne_zero G.A_nonzero G.Z_nonzero
  · exact mul_ne_zero G.A_nonzero (neg_ne_zero.mpr h)

/-- The first square-ratio input represents the curve cubic at the first candidate. -/
theorem gx1_ratio (G : SSWUParams F) (u : F) :
    (G.stages u).gx1Num / (G.stages u).xDiv^3 =
      G.g ((G.stages u).x1Num / (G.stages u).xDiv) := by
  let s := G.stages u
  have hd : s.xDiv ≠ 0 := G.xDiv_ne_zero u
  change s.gx1Num / s.xDiv^3 = G.g (s.x1Num / s.xDiv)
  rw [show s.gx1Num = (s.x1Num^2 + G.E.A * s.xDiv^2) * s.x1Num + G.E.B * s.xDiv^3 by rfl]
  unfold g
  field_simp [hd]

/-- The exceptional case chooses the fixed square first candidate. -/
theorem square_of_ta_zero (G : SSWUParams F) {u : F} (h : (G.stages u).ta = 0) :
    IsSquare ((G.stages u).gx1Num / (G.stages u).xDiv^3) := by
  have hx : (G.stages u).x1Num = G.E.B := by
    change G.E.B * ((G.stages u).ta + 1) = G.E.B
    rw [h, _root_.zero_add, mul_one]
  have hd : (G.stages u).xDiv = G.E.A * G.Z := by
    change G.E.A * (if (G.stages u).ta = 0 then G.Z else -(G.stages u).ta) = _
    rw [ite_eq_left h]
  rw [G.gx1_ratio u, hx, hd, mul_comm G.E.A G.Z]
  exact G.exceptional_square

/-- In the nonexceptional case the two candidate cubics differ by the factor
`Zuu³`. This identity does not hold with the exceptional denominator. -/
theorem gx2_ratio (G : SSWUParams F) {u : F} (h : (G.stages u).ta ≠ 0) :
    (G.stages u).zuu^3 * ((G.stages u).gx1Num / (G.stages u).xDiv^3) =
      G.g ((G.stages u).x2Num / (G.stages u).xDiv) := by
  let s := G.stages u
  have hd : s.xDiv ≠ 0 := G.xDiv_ne_zero u
  have hkey : s.zuu^3 * s.gx1Num = s.x2Num^3 + G.E.A * s.x2Num * s.xDiv^2 + G.E.B * s.xDiv^3 := by
    have hx : s.xDiv = G.E.A * -s.ta := by
      change G.E.A * (if s.ta = 0 then G.Z else -s.ta) = _
      rw [ite_eq_right h]
    rw [show s.gx1Num = (s.x1Num^2 + G.E.A * s.xDiv^2) * s.x1Num + G.E.B * s.xDiv^3 by rfl,
      show s.x2Num = s.zuu * s.x1Num by rfl,
      show s.x1Num = G.E.B * (s.ta + 1) by rfl, hx,
      show s.ta = s.zuu^2 + s.zuu by rfl]
    ring
  change s.zuu^3 * (s.gx1Num / s.xDiv^3) = G.g (s.x2Num / s.xDiv)
  unfold g
  field_simp [hd]
  linear_combination hkey

/-- Normalize a candidate ordinate to the input's sign. -/
def normalize (G : SSWUParams F) (u y : F) : F := if G.sgn y = G.sgn u then y else -y

theorem normalize_sq (G : SSWUParams F) (u y : F) : (G.normalize u y)^2 = y^2 := by
  unfold normalize
  split_ifs <;> simp

/-- Remaining source stages, parameterized by the root and the precomputed `θ`.
A caller using a different nonsquare or square-root choice uses the same stages. -/
def finish (G : SSWUParams F) (u : F) (s : SWUStages F) (theta : F) (r : F × Bool) : F × F :=
  ((if r.2 then s.x1Num else s.x2Num) / s.xDiv,
    G.normalize u (if r.2 then r.1 else theta * s.zuu * u * r.1))

/-- For either `sqrt_ratio` branch and any allowed `(lam, theta, root)`, the
prescribed completion is an affine point. -/
theorem finish_onCurve (G : SSWUParams F) (u : F) {lam theta : F} {r : F × Bool}
    (htheta : theta * theta * lam = G.Z)
    (hr : SqrtRatioSpec lam (G.stages u).gx1Num ((G.stages u).xDiv^3) r) :
    OnCurve G.E.A G.E.B (G.finish u (G.stages u) theta r) := by
  let s := G.stages u
  change (G.finish u s theta r).2^2 = G.g (G.finish u s theta r).1
  by_cases hb : r.2 = true
  · simp only [finish, ite_eq_left hb, normalize_sq]
    exact (by simpa only [ite_eq_left hb] using hr.2 : r.1^2 = s.gx1Num / s.xDiv^3).trans
      (G.gx1_ratio u)
  · have hta : s.ta ≠ 0 := fun h => hb (hr.1.mpr (G.square_of_ta_zero h))
    have h2 : r.1^2 = lam * (s.gx1Num / s.xDiv^3) := by simpa only [ite_eq_right hb] using hr.2
    simp only [finish, ite_eq_right hb, normalize_sq]
    calc (theta * s.zuu * u * r.1)^2 = theta * theta * (s.zuu^2 * u^2) * r.1^2 := by ring
      _ = (theta * theta * lam) * (s.zuu^2 * u^2) * (s.gx1Num / s.xDiv^3) := by rw [h2]; ring
      _ = s.zuu^3 * (s.gx1Num / s.xDiv^3) := by
        rw [htheta, show G.Z * (s.zuu^2 * u^2) = s.zuu^3 by
          rw [show s.zuu = G.Z * u^2 by rfl]; ring]
      _ = G.g (s.x2Num / s.xDiv) := G.gx2_ratio hta

def mapXY (G : SSWUParams F) (u : F) : F × F :=
  let s := G.stages u
  let r := sqrtRatio G.d G.lam G.lam_nonsquare s.gx1Num s.xDivCubed
  G.finish u s G.θ r.val

theorem onCurve_mapXY (G : SSWUParams F) (u : F) : OnCurve G.E.A G.E.B (G.mapXY u) :=
  G.finish_onCurve u G.θ_spec (sqrtRatio G.d G.lam G.lam_nonsquare
    (G.stages u).gx1Num ((G.stages u).xDiv^3)).property

end SSWUParams
end CompElliptic.Hashing
