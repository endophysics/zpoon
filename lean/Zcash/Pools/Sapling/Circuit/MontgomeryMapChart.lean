module

public import Zcash.Pools.Sapling.Circuit.GadgetMontgomery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.MontgomeryGadget

open Statement Statement.Jubjub

/-- The SDK's affine Edwards-to-Montgomery chart, using the SDK's scale for y. -/
def image (p : Affine) : Coord :=
  let x := (1 + p.y) / (1 - p.y)
  ⟨x, scale * x / p.x⟩

private theorem two_ne : (2 : Fr) ≠ 0 := by decide

private theorem parameter_ne : (-1 - d : Fr) ≠ 0 := by decide

/-- Nonzero Edwards x excludes both exceptional Edwards y-coordinates. -/
theorem image_edwards_denominators (p : Affine) (hp : p.x ≠ 0) :
    1 - p.y ≠ 0 ∧ 1 + p.y ≠ 0 := by
  have hy : p.y ^ 2 ≠ 1 := by
    intro h
    apply mul_ne_zero parameter_ne (pow_ne_zero 2 hp)
    linear_combination p.curve - (1 - d * p.x ^ 2) * h
  exact ⟨fun h => hy (by rw [← sub_eq_zero.mp h]; ring),
    fun h => hy (by rw [show p.y = -1 by linear_combination h]; ring)⟩

theorem image_x_mul (p : Affine) (hp : p.x ≠ 0) :
    (image p).x * (1 - p.y) = 1 + p.y :=
  div_mul_cancel₀ _ (image_edwards_denominators p hp).1

theorem image_y_mul (p : Affine) (hp : p.x ≠ 0) : (image p).y * p.x = scale * (image p).x :=
  div_mul_cancel₀ _ hp

theorem image_denominators (p : Affine) (hp : p.x ≠ 0) :
    (image p).y ≠ 0 ∧ (image p).x + 1 ≠ 0 := by
  obtain ⟨hm, ha⟩ := image_edwards_denominators p hp
  refine ⟨div_ne_zero (mul_ne_zero scale_ne_zero (div_ne_zero ha hm)) hp, fun h => two_ne ?_⟩
  linear_combination (1 - p.y) * h - image_x_mul p hp

theorem image_neg (p : Affine) : image (-p) = ⟨(image p).x, -(image p).y⟩ := by
  change Coord.mk (image p).x (scale * (image p).x / -p.x) = _
  rw [div_neg]; rfl

theorem conversion_image_iff (p : Affine) (hp : p.x ≠ 0) (u v : Fr) :
    Conversion (image p) u v ↔ u = p.x ∧ v = p.y := by
  have hc : Conversion (image p) p.x p.y :=
    ⟨image_y_mul p hp, by linear_combination -(image_x_mul p hp)⟩
  obtain ⟨hy, hx⟩ := image_denominators p hp
  rw [conversion_iff _ _ _ hy hx] at hc ⊢
  rw [← hc.1, ← hc.2]

theorem image_x_ne (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0)
    (hne : p ≠ q) (hneg : p ≠ -q) : (image q).x ≠ (image p).x := by
  intro h
  have hy : p.y = q.y := by
    apply mul_left_cancel₀ (image_denominators p hp).2
    linear_combination image_x_mul q hq - image_x_mul p hp - (1 - q.y) * h
  have hx : (p.x - q.x) * (p.x + q.x) = 0 := by
    have hq' := q.curve
    rw [← hy] at hq'
    apply mul_left_cancel₀ (Edwards.decodeDenominator sqrtMinusOne sqrtMinusOne_sq d_nonsquare p.y)
    linear_combination hq' - p.curve
  rcases mul_eq_zero.mp hx with hx | hx
  · exact hne (Edwards.Affine.ext (sub_eq_zero.mp hx) hy)
  · apply hneg
    apply Edwards.Affine.ext
    · change p.x = -q.x
      linear_combination hx
    · exact hy

end Zcash.Pools.Sapling.Circuit.MontgomeryGadget
