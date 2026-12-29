module

public import Zcash.Pools.Sprout.Statement.Ed25519.Curve
import Mathlib.Tactic.Push

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Pools.Sapling.Statement

private theorem adds_field (a b c : Point) : Adds a b c ↔
    let x := fp a.x
    let y := fp a.y
    let u := fp b.x
    let v := fp b.y
    let t := df * x * u * y * v
    a.onCurve ∧ b.onCurve ∧ c.onCurve ∧
      fp c.x * (1 + t) = x * v + y * u ∧ fp c.y * (1 - t) = y * v + x * u := by
  simp only [Adds, congruent_iff]
  push_cast
  rfl

/-- The cross-multiplied statement specifies exactly the complete affine sum. -/
theorem adds_iff (a b : GroupPoint) (c : Point) :
    Adds a.val b.val c ↔ (add a b).val = c := by
  have ⟨hp, hm⟩ := Edwards.addDenominators sqrtM1 sqrtM1_sq nonsquare_d (toAffine a) (toAffine b)
  have sumX := Edwards.add_x sqrtM1 sqrtM1_sq nonsquare_d (toAffine a) (toAffine b)
  have sumY := Edwards.add_y sqrtM1 sqrtM1_sq nonsquare_d (toAffine a) (toAffine b)
  have hx := (eq_div_iff hp).mp sumX
  have hy := (eq_div_iff hm).mp sumY
  change (toAffine a + toAffine b).x * _ = _ at hx
  change (toAffine a + toAffine b).y * _ = _ at hy
  rw [← toAffine_add] at hx hy
  rw [adds_field]
  constructor
  · rintro ⟨_, _, _, hcx, hcy⟩
    apply Point.ext_coords <;> apply fp_injective
    · exact mul_right_cancel₀ hp (hx.trans hcx.symm)
    · exact mul_right_cancel₀ hm (hy.trans hcy.symm)
  · intro h
    subst c
    exact ⟨a.property, b.property, (add a b).property, hx, hy⟩

theorem adds_self (a b : GroupPoint) : Adds a.val b.val (add a b).val := (adds_iff _ _ _).mpr rfl

theorem Adds.functional {a b c c' : Point} (h : Adds a b c) (h' : Adds a b c') : c = c' :=
  ((adds_iff ⟨a, h.1⟩ ⟨b, h.2.1⟩ c).mp h).symm.trans
    ((adds_iff ⟨a, h.1⟩ ⟨b, h.2.1⟩ c').mp h')

/-- The solution in the first summand is the canonical point `c - b`. -/
theorem adds_iff_recomputed (b c : GroupPoint) (a : Point) :
    Adds a b.val c.val ↔ (add c (neg b)).val = a := by
  constructor
  · intro h
    let a' : GroupPoint := ⟨a, h.1⟩
    have he : a' + b = c := Subtype.ext ((adds_iff a' b c.val).mp h)
    have hr : c - b = a' := ((sub_eq_iff_eq_add).mpr he.symm)
    simpa [add, neg, ← sub_eq_add_neg] using congrArg Subtype.val hr
  · intro h
    rw [← h]
    apply (adds_iff (add c (neg b)) b c.val).2
    change ((c + -b) + b).val = c.val
    rw [← sub_eq_add_neg, sub_add_cancel]

end Zcash.Pools.Sprout.Statement.Ed25519
