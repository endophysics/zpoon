module

public import CompElliptic.Curves.Pasta
import CompElliptic.CurveOrder
import Zcash.Primitives.Pallas.Order.Trace

@[expose] public section

namespace Zcash.Primitives.Pallas

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta

private abbrev Step := Nat × Option Nat

-- Read the scalar most significant bit first, adding the witness on a set bit.
private def nextScalar (n : Nat) (s : Step) : Nat :=
  2 * n + if s.2.isSome then 1 else 0

section

variable {F : Type*} [Field F] [DecidableEq F] {E : SWCurve F}

private def coords (p : SWPoint E) : F × F := (p.x, p.y)

-- A slope is checked by one multiplication and a nonzero denominator, not division.
private def checkedFormula (p q : F × F) (num den slope : F) : Option (F × F) :=
  if den ≠ 0 ∧ slope * den = num then
    let x := slope ^ 2 - p.1 - q.1
    some (x, slope * (p.1 - x) - p.2)
  else none

private theorem checkedFormula_sound {p q out : F × F} {num den slope : F}
    (h : checkedFormula p q num den slope = some out) :
    let x := (num / den) ^ 2 - p.1 - q.1
    (x, (num / den) * (p.1 - x) - p.2) = out := by
  unfold checkedFormula at h
  split at h
  · rename_i hSlope
    rw [← (eq_div_iff_mul_eq hSlope.1).2 hSlope.2]
    exact Option.some.inj h
  · contradiction

private def checkedAdd (a : F) (p q : F × F) (slope : Nat) : Option (F × F) :=
  if p = (0, 0) then some q
  else if q = (0, 0) then some p
  else if p.1 = q.1 then
    if p.2 + q.2 = 0 then some (0, 0)
    else checkedFormula p q (3 * p.1 ^ 2 + a) (2 * p.2) slope
  else checkedFormula p q (q.2 - p.2) (q.1 - p.1) slope

private theorem checkedAdd_sound {a : F} {p q out : F × F} {slope : Nat}
    (h : checkedAdd a p q slope = some out) :
    CompElliptic.CurveForms.ShortWeierstrass.add a p q = out := by
  unfold checkedAdd at h
  unfold CompElliptic.CurveForms.ShortWeierstrass.add
  split at h <;> rename_i hp
  · rw [ite_eq_left hp]
    exact Option.some.inj h
  · rw [ite_eq_right hp]
    split at h <;> rename_i hq
    · rw [ite_eq_left hq]
      exact Option.some.inj h
    · rw [ite_eq_right hq]
      split at h <;> rename_i hx
      · rw [ite_eq_left hx]
        split at h <;> rename_i hy
        · rw [ite_eq_left hy]
          exact Option.some.inj h
        · rw [ite_eq_right hy]
          exact checkedFormula_sound h
      · rw [ite_eq_right hx]
        exact checkedFormula_sound h

private def checkedStep (a : F) (w p : F × F) (s : Step) : Option (F × F) :=
  (checkedAdd a p p s.1).bind fun d =>
    match s.2 with
    | none => some d
    | some l => checkedAdd a d w l

private theorem checkedStep_sound (w : SWPoint E) {n : Nat} {s : Step} {out : F × F}
    (h : checkedStep E.A (coords w) (coords (n • w)) s = some out) :
    coords (nextScalar n s • w) = out := by
  let p := n • w
  simp only [checkedStep, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, h⟩ := h
  have hd' : coords (p + p) = d := checkedAdd_sound hd
  have hh : (2 * n) • w = p + p := by rw [two_mul, add_nsmul]
  cases hs : s.2 with
  | none =>
    rw [hs] at h
    simpa [nextScalar, hs, hh, hd'] using Option.some.inj h
  | some l =>
    rw [hs] at h
    have hl := checkedAdd_sound h
    rw [← hd'] at hl
    change coords ((p + p) + w) = out at hl
    simpa [nextScalar, hs, succ_nsmul, hh] using hl

private def check (a : F) (w : F × F) (steps : List Step) (p : F × F) : Option (F × F) :=
  match steps with
  | [] => some p
  | s :: rest => (checkedStep a w p s).bind (check a w rest)

private theorem check_sound (w : SWPoint E) (steps : List Step) {n : Nat} {q : F × F}
    (h : check E.A (coords w) steps (coords (n • w)) = some q) :
    coords (steps.foldl nextScalar n • w) = q := by
  induction steps generalizing n with
  | nil => exact Option.some.inj h
  | cons s rest ih =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    rw [← checkedStep_sound w hd] at h
    exact ih h

end

private def witness : SWPoint Pallas.curve := ⟨-1, 2, Or.inl (by decide)⟩

private theorem witness_nsmul : PALLAS_SCALAR_CARD • witness = 0 := by
  have hOrder : Order.slopes.foldl nextScalar 0 = PALLAS_SCALAR_CARD := by decide +kernel
  have hTrace : check Pallas.curve.A (coords witness) Order.slopes (0, 0) = some (0, 0) := by
    decide +kernel
  have h := check_sound witness Order.slopes (n := 0) (q := (0, 0)) (by
    rw [zero_nsmul]
    exact hTrace)
  rw [hOrder] at h
  exact SWPoint.ext_pair h

/-- The order of the full Pallas group. The nonzero point `(-1, 2)` proves divisibility by
its prime scalar modulus; the elementary fibre bound excludes any larger multiple. -/
theorem card_eq : Nat.card (SWPoint Pallas.curve) = PALLAS_SCALAR_CARD := by
  refine CompElliptic.CurveOrder.card_eq_of_prime_witness_of_card_lt_two_mul
    Pallas.curve PALLAS_SCALAR_is_prime (by decide : witness ≠ 0) witness_nsmul ?_
  rw [show Fintype.card PallasBaseField = PALLAS_BASE_CARD from ZMod.card _]
  decide

end Zcash.Primitives.Pallas
