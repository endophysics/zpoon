module

public import CompElliptic.Hashing.PastaSSWU
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Deterministic IsoPallas mapping, independently of `hash_to_field`. -/

namespace Zcash.Primitives.Pallas.GroupHash

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Hashing (SqrtRatioSpec SSWUParams)
open CompElliptic.Curves.Pasta.Pallas (isoCurve sswu no_onIsoCurve_y_zero neg_thirteen_not_isSquare)

abbrev swuZ : PallasBaseField := sswu.Z
abbrev zuu (u : PallasBaseField) : PallasBaseField := (sswu.stages u).zuu
abbrev ta (u : PallasBaseField) : PallasBaseField := (sswu.stages u).ta
abbrev x1Num (u : PallasBaseField) : PallasBaseField := (sswu.stages u).x1Num
abbrev xDiv (u : PallasBaseField) : PallasBaseField := (sswu.stages u).xDiv
abbrev gx1Num (u : PallasBaseField) : PallasBaseField := (sswu.stages u).gx1Num
abbrev x2Num (u : PallasBaseField) : PallasBaseField := (sswu.stages u).x2Num
abbrev sgn0 (u : PallasBaseField) : Bool := CompElliptic.Hashing.sgn0 u

/-- The selected protocol equations up to the square-ratio step. -/
theorem swu_stage_equations (u : PallasBaseField) :
    zuu u = swuZ * u^2 ∧ ta u = zuu u ^ 2 + zuu u ∧
    x1Num u = isoCurve.B * (ta u + 1) ∧
    xDiv u = isoCurve.A * (if ta u = 0 then swuZ else -ta u) ∧
    gx1Num u = (x1Num u ^ 2 + isoCurve.A * xDiv u ^ 2) * x1Num u + isoCurve.B * xDiv u ^ 3 ∧
    x2Num u = zuu u * x1Num u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xDiv_ne_zero (u : PallasBaseField) : xDiv u ≠ 0 := sswu.xDiv_ne_zero u

/-- The selected SWU computation always gives an affine IsoPallas point. -/
def mapToIso (u : PallasBaseField) : SWPoint isoCurve :=
  let p := sswu.mapXY u
  ⟨p.1, p.2, .inl (sswu.onCurve_mapXY u)⟩

theorem mapToIso_onCurve (u : PallasBaseField) :
    OnCurve isoCurve.A isoCurve.B ((mapToIso u).x, (mapToIso u).y) :=
  sswu.onCurve_mapXY u

theorem mapToIso_ne_zero (u : PallasBaseField) : mapToIso u ≠ 0 := by
  intro h
  have hc := mapToIso_onCurve u
  rw [h] at hc
  exact origin_not_on_curve isoCurve hc

/-- Root-independent source equations. The abscissa is selected by squareness of
`U / xdiv³`; the ordinate is the unique curve root of the input's parity. -/
def Maps (u : PallasBaseField) (q : SWPoint isoCurve) : Prop :=
  OnCurve isoCurve.A isoCurve.B (q.x, q.y) ∧ sgn0 q.y = sgn0 u ∧
  ((IsSquare (gx1Num u / xDiv u ^ 3) ∧ q.x * xDiv u = x1Num u) ∨
    (¬ IsSquare (gx1Num u / xDiv u ^ 3) ∧ q.x * xDiv u = x2Num u))

private theorem parity_neg_ne {y : PallasBaseField} (hy : y ≠ 0) :
    sgn0 (-y) ≠ sgn0 y :=
  CompElliptic.Hashing.sgn0_neg_ne (Nat.odd_iff.mpr (by decide)) hy

private theorem normalize_parity (u : PallasBaseField) {y : PallasBaseField} (hy : y ≠ 0) :
    sgn0 (sswu.normalize u y) = sgn0 u := by
  change sgn0 (if sgn0 y = sgn0 u then y else -y) = sgn0 u
  split_ifs with h
  · exact h
  · have hn := parity_neg_ne hy
    cases h₁ : sgn0 y <;> cases h₂ : sgn0 u <;> cases h₃ : sgn0 (-y) <;> simp_all

private theorem maps_finish (u : PallasBaseField) {lam theta : PallasBaseField}
    {r : PallasBaseField × Bool} (htheta : theta * theta * lam = swuZ)
    (hr : SqrtRatioSpec lam (gx1Num u) (xDiv u ^ 3) r) :
    let p := sswu.finish u (sswu.stages u) theta r
    Maps u (⟨p.1, p.2, .inl (sswu.finish_onCurve u htheta hr)⟩ : SWPoint isoCurve) := by
  let p := sswu.finish u (sswu.stages u) theta r
  let pre := if r.2 then r.1 else theta * zuu u * u * r.1
  have hcurve : OnCurve isoCurve.A isoCurve.B p := sswu.finish_onCurve u htheta hr
  have hn : pre ≠ 0 := by
    intro h
    have hp : p.2 = 0 := by
      change sswu.normalize u pre = 0
      rw [h]
      simp [SSWUParams.normalize]
    exact no_onIsoCurve_y_zero p.1 (by simpa only [← hp, Prod.mk.eta] using hcurve)
  change OnCurve isoCurve.A isoCurve.B (p.1, p.2) ∧ sgn0 p.2 = sgn0 u ∧ _
  refine ⟨hcurve, normalize_parity u hn, ?_⟩
  by_cases hb : r.2 = true
  · refine .inl ⟨hr.1.mp hb, ?_⟩
    change ((if r.2 then x1Num u else x2Num u) / xDiv u) * xDiv u = x1Num u
    rw [ite_eq_left hb, div_mul_cancel₀ _ (xDiv_ne_zero u)]
  · refine .inr ⟨fun h => hb (hr.1.mpr h), ?_⟩
    change ((if r.2 then x1Num u else x2Num u) / xDiv u) * xDiv u = x2Num u
    rw [ite_eq_right hb, div_mul_cancel₀ _ (xDiv_ne_zero u)]

theorem maps_mapToIso (u : PallasBaseField) : Maps u (mapToIso u) :=
  maps_finish u sswu.θ_spec (CompElliptic.Hashing.sqrtRatio sswu.d sswu.lam sswu.lam_nonsquare
    (gx1Num u) (xDiv u ^ 3)).property

private theorem maps_unique {u : PallasBaseField} {p q : SWPoint isoCurve}
    (hp : Maps u p) (hq : Maps u q) : p = q := by
  rcases hp with ⟨hpc, hps, hp⟩
  rcases hq with ⟨hqc, hqs, hq⟩
  have hx : p.x = q.x := mul_right_cancel₀ (xDiv_ne_zero u) (by
    rcases hp with ⟨hpos, hp⟩ | ⟨hneg, hp⟩ <;> rcases hq with ⟨hpos', hq⟩ | ⟨hneg', hq⟩
    · exact hp.trans hq.symm
    · exact (hneg' hpos).elim
    · exact (hneg hpos').elim
    · exact hp.trans hq.symm)
  have hpy : p.y^2 = sswu.g p.x := hpc
  have hqy : q.y^2 = sswu.g q.x := hqc
  have he : p.y^2 = q.y^2 := hpy.trans (hx ▸ hqy.symm)
  have hq0 : q.y ≠ 0 := fun h => no_onIsoCurve_y_zero q.x (h ▸ hqc)
  have hfact : (p.y - q.y) * (p.y + q.y) = 0 := by linear_combination he
  have hy : p.y = q.y := by
    rcases mul_eq_zero.mp hfact with h | h
    · exact sub_eq_zero.mp h
    · have hneg : p.y = -q.y := by linear_combination h
      exact (parity_neg_ne hq0 (hneg ▸ hps.trans hqs.symm)).elim
  exact SWPoint.ext_pair (Prod.ext hx hy)

theorem maps_iff (u : PallasBaseField) (q : SWPoint isoCurve) : Maps u q ↔ mapToIso u = q :=
  ⟨maps_unique (maps_mapToIso u), fun h => h ▸ maps_mapToIso u⟩

theorem maps_existsUnique (u : PallasBaseField) : ∃! q, Maps u q :=
  ⟨mapToIso u, maps_mapToIso u, fun _ h => (maps_unique (maps_mapToIso u) h).symm⟩

theorem mapToIso_parity (u : PallasBaseField) : sgn0 (mapToIso u).y = sgn0 u :=
  (maps_mapToIso u).2.1

/-- Opposite nonzero field inputs choose opposite ordinates over the same
abscissa. Zero itself follows the exceptional affine branch. -/
theorem mapToIso_neg {u : PallasBaseField} (hu : u ≠ 0) : mapToIso (-u) = -mapToIso u := by
  let q := mapToIso u
  rcases maps_mapToIso u with ⟨hc, hs, hx⟩
  change OnCurve isoCurve.A isoCurve.B (q.x, q.y) at hc
  have hyn : q.y ≠ 0 := fun h => no_onIsoCurve_y_zero q.x (h ▸ hc)
  apply (maps_iff (-u) (-q)).mp
  refine ⟨?_, ?_, ?_⟩
  · have hcurve : q.y^2 = sswu.g q.x := hc
    change (-q.y)^2 = sswu.g q.x
    simpa only [neg_sq] using hcurve
  · change sgn0 (-q.y) = sgn0 (-u)
    change sgn0 q.y = sgn0 u at hs
    have hq := parity_neg_ne hyn
    have hu' := parity_neg_ne hu
    cases h₁ : sgn0 u <;> cases h₂ : sgn0 q.y <;> cases h₃ : sgn0 (-u) <;>
      cases h₄ : sgn0 (-q.y) <;> simp_all
  · have hst : sswu.stages (-u) = sswu.stages u := by simp only [SSWUParams.stages, neg_sq]
    simpa only [SWPoint.neg_x, show gx1Num (-u) = gx1Num u from congrArg (·.gx1Num) hst,
      show xDiv (-u) = xDiv u from congrArg (·.xDiv) hst,
      show x1Num (-u) = x1Num u from congrArg (·.x1Num) hst,
      show x2Num (-u) = x2Num u from congrArg (·.x2Num) hst] using hx

/-- All permissible choices of nonsquare, `θ` and the `sqrt_ratio` root yield the
same coordinates after the final sign step. `hr` is the specified `sqrt_ratio`
law; the result does not depend on using Tonelli–Shanks to realize it. -/
theorem mapToIso_finish_independent (u : PallasBaseField) {lam theta : PallasBaseField}
    {r : PallasBaseField × Bool} (htheta : theta * theta * lam = swuZ)
    (hr : SqrtRatioSpec lam (gx1Num u) (xDiv u ^ 3) r) :
    ((mapToIso u).x, (mapToIso u).y) = sswu.finish u (sswu.stages u) theta r := by
  let p := sswu.finish u (sswu.stages u) theta r
  let q : SWPoint isoCurve := ⟨p.1, p.2, .inl (sswu.finish_onCurve u htheta hr)⟩
  exact congrArg (fun q' => (q'.x, q'.y)) ((maps_iff u q).mp (maps_finish u htheta hr))

/-- In the `ta = 0` case, the first numerator is `B` and the denominator is `A·Z`.
The map takes that branch even at the field input zero; it does not return the
curve identity there. -/
theorem mapToIso_x_of_ta_zero {u : PallasBaseField} (h : ta u = 0) :
    (mapToIso u).x = isoCurve.B / (isoCurve.A * swuZ) := by
  have hs := sswu.square_of_ta_zero h
  have hx : (mapToIso u).x * xDiv u = x1Num u := by
    rcases (maps_mapToIso u).2.2 with ⟨_, hx⟩ | ⟨hn, _⟩
    · exact hx
    · exact (hn hs).elim
  have hx' := (eq_div_iff (xDiv_ne_zero u)).mpr hx
  change (mapToIso u).x = isoCurve.B * (ta u + 1) /
    (isoCurve.A * (if ta u = 0 then swuZ else -ta u)) at hx'
  rwa [ite_eq_left h, h, _root_.zero_add, mul_one] at hx'

/-- Inversion-free first-branch certificate. The proposed ordinate already
witnesses squareness of the first curve cubic. -/
theorem mapToIso_coordinates_of_first {u x y : PallasBaseField}
    (hx : x * xDiv u = x1Num u) (hy : OnCurve isoCurve.A isoCurve.B (x, y))
    (hs : sgn0 y = sgn0 u) : ((mapToIso u).x, (mapToIso u).y) = (x, y) := by
  have hx' := (eq_div_iff (xDiv_ne_zero u)).mpr hx
  have hsq : IsSquare (gx1Num u / xDiv u ^ 3) := by
    rw [sswu.gx1_ratio u, ← hx']
    exact ⟨y, by simpa only [sq] using (show y^2 = sswu.g x from hy).symm⟩
  let q : SWPoint isoCurve := ⟨x, y, .inl hy⟩
  exact congrArg (fun q' => (q'.x, q'.y)) ((maps_iff u q).mp ⟨hy, hs, .inl ⟨hsq, hx⟩⟩)

/-- Inversion-free second-branch certificate. Outside the exceptional case the
second cubic is the first multiplied by `Z · (Zuu · u)²`. A nonzero first cubic
therefore cannot be square when the proposed ordinate squares to the second. -/
theorem mapToIso_coordinates_of_second_nonzero {u x y : PallasBaseField}
    (hx : x * xDiv u = x2Num u) (hy : OnCurve isoCurve.A isoCurve.B (x, y))
    (hs : sgn0 y = sgn0 u) (hta : ta u ≠ 0) (hg : gx1Num u ≠ 0) :
    ((mapToIso u).x, (mapToIso u).y) = (x, y) := by
  have hx' := (eq_div_iff (xDiv_ne_zero u)).mpr hx
  have hns : ¬ IsSquare (gx1Num u / xDiv u ^ 3) := by
    rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      intro h
      apply div_ne_zero hg (pow_ne_zero 3 (xDiv_ne_zero u))
      simpa only [h, mul_zero] using hz
    have hzuu : zuu u ≠ 0 := fun h => hta (by
      change zuu u ^ 2 + zuu u = 0
      simp [h])
    have hu : u ≠ 0 := fun h => hzuu (by
      change swuZ * u^2 = 0
      simp [h])
    let a := zuu u * u * z
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero hzuu hu) hz0
    have hr : y^2 = swuZ * a^2 := calc
      _ = sswu.g x := hy
      _ = zuu u ^ 3 * (gx1Num u / xDiv u ^ 3) := by rw [hx']; exact (sswu.gx2_ratio hta).symm
      _ = _ := by
        rw [hz]
        dsimp only [a]
        rw [show zuu u = swuZ * u^2 by rfl]
        ring
    apply neg_thirteen_not_isSquare
    refine ⟨y / a, ?_⟩
    change swuZ = (y / a) * (y / a)
    calc swuZ = y^2 / a^2 := (eq_div_iff (pow_ne_zero 2 ha)).mpr hr.symm
      _ = _ := by rw [← div_pow, sq]
  let q : SWPoint isoCurve := ⟨x, y, .inl hy⟩
  exact congrArg (fun q' => (q'.x, q'.y)) ((maps_iff u q).mp ⟨hy, hs, .inr ⟨hns, hx⟩⟩)

end Zcash.Primitives.Pallas.GroupHash
