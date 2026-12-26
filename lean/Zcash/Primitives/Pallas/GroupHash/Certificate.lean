module

public import Zcash.Primitives.Pallas.GroupHash
public import Zcash.Primitives.Pallas.Generators
public import Zcash.Primitives.Pallas.GroupHash.KernelBlakeExec

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash.Certificate

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta.Pallas (iso isoCurve iso_map_coordinates iso_map_eq)
open Zcash.Pools.Orchard.Statement Generators

/-! Only two affine pairs and a chord slope are supplied. The checker recomputes
    every digest from the input, checks the two branches and the chord, and
    checks the image against independently selected coordinates. In particular
    neither a digest, a branch bit nor a candidate final point is trusted.
    These sufficient conditions are *only* for the finite affine registry. -/
structure Witness where
  x₀ : Nat
  y₀ : Nat
  x₁ : Nat
  y₁ : Nat
  slope : Nat

abbrev F := PallasBaseField

def mapped (u x y : F) : Prop :=
  OnCurve isoCurve.A isoCurve.B (x, y) ∧ sgn0 y = sgn0 u ∧
  (x * xDiv u = x1Num u ∨ (x * xDiv u = x2Num u ∧ ta u ≠ 0 ∧ gx1Num u ≠ 0))

instance (u x y : F) : Decidable (mapped u x y) := by unfold mapped; infer_instance

theorem mapped_sound {u x y : F} (h : mapped u x y) :
    ((mapToIso u).x, (mapToIso u).y) = (x, y) := by
  obtain ⟨on, sign, first | ⟨second, nonzero, nz⟩⟩ := h
  · exact mapToIso_coordinates_of_first first on sign
  · exact mapToIso_coordinates_of_second_nonzero second on sign nonzero nz

def image (x y X Y : F) : Prop :=
  OnCurve isoCurve.A isoCurve.B (x, y) ∧
  X * (x - iso.x₀)^2 = iso.s^2 * iso.xnum x ∧
  Y * (x - iso.x₀)^3 = iso.s^3 * (y * iso.ynum x)

instance (x y X Y : F) : Decidable (image x y X Y) := by unfold image; infer_instance

theorem image_sound {p : SWPoint isoCurve} {x y X Y : F}
    (coords : (p.x, p.y) = (x, y)) (h : image x y X Y) :
    ((iso.map p).x, (iso.map p).y) = (X, Y) := by
  obtain ⟨on, hx, hy⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj coords
  have nz := sub_ne_zero.mpr (iso.ne_x₀ on)
  rw [iso_map_coordinates p on, iso_map_eq]
  exact Prod.ext ((eq_div_iff (pow_ne_zero 2 nz)).mpr hx).symm
    ((eq_div_iff (pow_ne_zero 3 nz)).mpr hy).symm

def checkFields (u v X Y x y a b k : F) : Prop :=
  mapped u x y ∧ mapped v a b ∧ x ≠ a ∧ k * (a - x) = b - y ∧
    image (k^2 - x - a) (k * (x - (k^2 - x - a)) - y) X Y

instance (u v X Y x y a b k : F) : Decidable (checkFields u v X Y x y a b k) := by
  unfold checkFields; infer_instance

private theorem not_origin {u x y : F} (h : mapped u x y) : (x,y) ≠ (0,0) := by
  intro e
  exact origin_not_on_curve isoCurve (e ▸ h.1)

theorem checkFields_sound {u v X Y x y a b k : F} (h : checkFields u v X Y x y a b k) :
    ((combine u v).x, (combine u v).y) = (X,Y) := by
  obtain ⟨left, right, diff, slope, final⟩ := h
  have eq := (eq_div_iff (sub_ne_zero.mpr (Ne.symm diff))).mpr slope
  apply image_sound (p := mapToIso u + mapToIso v) _ final
  rw [SWPoint.add_x, SWPoint.add_y, Prod.mk.eta, mapped_sound left, mapped_sound right]
  simp only [add, ite_eq_right (not_origin left), ite_eq_right (not_origin right), ite_eq_right diff, ← eq]

def check (d m : List UInt8) (target : Nat × Nat) (w : Witness) : Bool :=
  let e := expandWith kernelHash d m
  decide (Admitted d m ∧ checkFields (toField e.u0) (toField e.u1)
    target.1 target.2 w.x₀ w.y₀ w.x₁ w.y₁ w.slope)

def Verified (d m : List UInt8) (p : Point) : Prop :=
  ∃ w, check d m (p.coordinates.1.val, p.coordinates.2.val) w = true

theorem check_sound (eq : kernelHash = Blake2b512.unpersonalized) {d m : List UInt8} {p : Point}
    (h : Verified d m p) : hash d m = some p := by
  obtain ⟨w, ok⟩ := h
  unfold check at ok
  rw [eq] at ok
  obtain ⟨legal, fields⟩ := of_decide_eq_true ok
  rw [hash, dite_eq_left legal]
  apply congrArg some
  apply toSW_injective
  rw [toSW_fromSW]
  apply SWPoint.ext_pair
  rw [toSW_x, toSW_y]
  exact (checkFields_sound fields).trans (Prod.ext (ZMod.natCast_zmod_val (toField _))
    (ZMod.natCast_zmod_val (toField _)))

/-- Half-open ranges are concatenated only at the identical, typed endpoint. -/
def Covers (start stop : Nat) : Prop :=
  ∀ j : Fin 1024, start ≤ j.val → j.val < stop →
    Verified (bytes "z.cash:SinsemillaS") (le32 j) (S j)

theorem Covers.append {i j k : Nat} (a : Covers i j) (b : Covers j k) : Covers i k := by
  intro t lo hi
  exact if h : t.val < j then a t lo h else b t (Nat.le_of_not_lt h) hi

def checkRow (r : Witness × Nat) : Bool :=
  check (bytes "z.cash:SinsemillaS") (le32 ⟨r.2 % 1024, Nat.mod_lt _ (by decide)⟩)
    (sData.getD r.2 (0, 0)) r.1

theorem cover (start : Nat) (ws : List Witness)
    (checked : (ws.zipIdx start).all checkRow = true) : Covers start (start + ws.length) := by
  intro j lo hi
  have lt : j.val - start < ws.length := by omega
  have mem := List.getElem_mem (l := ws.zipIdx start) (n := j.val - start)
    (by simpa only [List.length_zipIdx] using lt)
  have ok := List.all_eq_true.mp checked _ mem
  rw [List.getElem_zipIdx] at ok
  have eq : start + (j.val - start) = j.val := by omega
  simp only [checkRow, eq, Nat.mod_eq_of_lt j.isLt, Fin.eta] at ok
  refine ⟨ws[j.val - start], ?_⟩
  rw [S_coordinates]
  exact ok

end Zcash.Primitives.Pallas.GroupHash.Certificate
