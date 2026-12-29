module

public import Zcash.Pools.Sapling.Circuit.GadgetWindows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.MontgomeryGadget

open Statement Statement.Jubjub

/-- `sapling-crypto 0.9.0` auxiliary-coordinate constants, decoded as
    four little-endian 64-bit limbs in Fr (not Montgomery residue limbs). -/
def coefficient : Fr := 40962
def scale : Fr := 0x2762de61e862645e31de341e77d764e5ce4069703da88abd8f4535f7cf82b8d9

theorem scale_parameter : scale ^ 2 * (-1 - d) = 4 := by decide

theorem coefficient_parameter : coefficient * (-1 - d) = 2 * (-1 + d) := by decide

theorem scale_ne_zero : scale ≠ 0 := by decide

structure Coord where
  x : Fr
  y : Fr

/-- All three equations in `MontgomeryPoint::add`, with the same argument
    order as Bellman (the new table point is the first argument). -/
def Addition (a b : Coord) (lambda : Fr) (out : Coord) : Prop :=
  (b.x - a.x) * lambda = b.y - a.y ∧ lambda * lambda = coefficient + a.x + b.x + out.x ∧
  (a.x - out.x) * lambda = out.y + a.y

def slope (a b : Coord) : Fr := (b.y - a.y) / (b.x - a.x)

def sum (a b : Coord) : Coord :=
  let m := slope a b
  let x := m*m - coefficient - a.x - b.x
  ⟨x, (a.x - x)*m - a.y⟩

/-- The nonzero slope denominator is essential; the equation alone does
    not exclude coincident input x-coordinates. -/
theorem addition_iff (a b out : Coord) (lambda : Fr) (hx : b.x ≠ a.x) :
    Addition a b lambda out ↔ lambda = slope a b ∧ out = sum a b := by
  have d0 := sub_ne_zero.mpr hx
  cases out with
  | mk x y =>
    constructor
    · rintro ⟨hl, hx', hy'⟩
      have e : lambda = slope a b := (eq_div_iff d0).2 (by simpa only [mul_comm lambda] using hl)
      refine ⟨e, ?_⟩
      subst lambda
      have ex : x = (sum a b).x := by unfold sum; linear_combination -hx'
      simp only [sum] at ex
      obtain rfl := ex
      unfold sum
      congr 1
      linear_combination -hy'
    · rintro ⟨rfl, e⟩
      have ex := congrArg Coord.x e
      have ey := congrArg Coord.y e
      change x = (sum a b).x at ex
      change y = (sum a b).y at ey
      refine ⟨by rw [mul_comm]; exact (eq_div_iff d0).mp rfl, ?_, ?_⟩
      · rw [ex]; unfold sum; ring
      · rw [ex, ey]; unfold sum; ring

/-- Affine birational coordinates on the reached nonexceptional domain. -/
def edwardsCoordinates (p : Coord) : Fr × Fr := (scale*p.x/p.y, (p.x-1)/(p.x+1))

def Conversion (p : Coord) (u v : Fr) : Prop := p.y * u = scale*p.x ∧ (p.x+1)*v = p.x-1

theorem conversion_iff (p : Coord) (u v : Fr) (hy : p.y ≠ 0) (hx : p.x+1 ≠ 0) :
    Conversion p u v ↔ u = (edwardsCoordinates p).1 ∧ v = (edwardsCoordinates p).2 := by
  simp only [Conversion, edwardsCoordinates, eq_div_iff hy, eq_div_iff hx]
  rw [mul_comm p.y, mul_comm (p.x+1)]

/-- An abstract excluded denominator control: with coincident x and y the
    slope row would accept distinct slopes, so cancellation is not valid
    without proving the table-derived input invariant. -/
theorem coincident_slope_control :
    ∃ a b out₀ out₁ : Coord, a.x = b.x ∧ Addition a b 0 out₀ ∧ Addition a b 1 out₁ := by
  refine ⟨⟨0,0⟩, ⟨0,0⟩, ⟨-coefficient,0⟩, ⟨1-coefficient,coefficient-1⟩, rfl, ?_, ?_⟩ <;>
    unfold Addition <;> dsimp only <;> exact ⟨by ring, by ring, by ring⟩

end Zcash.Pools.Sapling.Circuit.MontgomeryGadget
