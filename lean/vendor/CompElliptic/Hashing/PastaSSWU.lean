/-
Copyright (c) 2026 CompElliptic Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Daira-Emma Hopwood
-/
module

public import CompElliptic.Curves.IsoPasta
public import CompElliptic.Hashing.SimplifiedSWU
import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-! The selected deterministic simplified-SWU parameters for IsoPallas.
The Tonelli–Shanks root of unity supplies the nonsquare `lam`; the `θ` value is
pasta_curves' `THETA` for its base field. This port uses only the conditions
for the prescribed computation, its exceptional case, and its totality. -/

namespace CompElliptic.Curves.Pasta.Pallas

open CompElliptic.Fields.Pasta CompElliptic.Hashing

/-- `-13` is a nonsquare in the Pallas base field, by Euler's criterion. -/
theorem neg_thirteen_not_isSquare : ¬ IsSquare (-13 : PallasBaseField) := by
  rw [ZMod.euler_criterion PALLAS_BASE_CARD (by decide : (-13 : PallasBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- The selected mapping parameters targeting IsoPallas. -/
def sswu : SSWUParams PallasBaseField where
  E := isoCurve
  A_nonzero := by decide
  Z := -13
  Z_nonsquare := neg_thirteen_not_isSquare
  d := pallasBase
  lam := pallasBase.rootOfUnity
  lam_nonsquare := pallasBase.rootOfUnity_not_isSquare
  θ := 0x0f7bdb65814179b44647aef782d5cdc851f64fc4dc888857ca330bcc09ac318e
  θ_spec := by decide
  sgn := sgn0
  exceptional_square := ⟨0x0333fa3f8cb3bbd6e18f2fba2717db760fa5b179f0e2993f73395bb94a9eabe4, by
    have h13 : (13 : PallasBaseField) ≠ 0 := by decide
    have hA : isoCurve.A ≠ 0 := by decide
    field_simp [h13, hA]
    decide⟩

end CompElliptic.Curves.Pasta.Pallas
