module

public import Zcash.Primitives.Sinsemilla.Concrete

@[expose] public section

namespace Zcash.Primitives.Sinsemilla.EmptyRootCheck

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas.Generators (S merkleQ sData S_coordinates)
open CompElliptic.Fields.Pasta (PallasBaseField)
open CompElliptic.CurveForms.ShortWeierstrass (SWPoint)

abbrev Slopes := List (PallasBaseField × PallasBaseField)

abbrev Coordinates := PallasBaseField × PallasBaseField

def coordinates (p : Point) : Coordinates :=
  (Pallas.toField p.coordinates.1, Pallas.toField p.coordinates.2)

private theorem coordinates_x_zero (p : Point) : (coordinates p).1 = 0 ↔ p = .identity := by
  change Pallas.toField p.coordinates.1 = 0 ↔ _
  rw [← Pallas.toSW_x, Pallas.x_zero_iff, Pallas.toSW_eq_zero]

/-- Check the slope without running field inversion. These coordinates are only
    a proof witness: the soundness lemma recovers the actual incomplete sum. -/
def chord (p q : Coordinates) (s : PallasBaseField) : Option Coordinates :=
  if p.1 = 0 ∨ q.1 = 0 ∨ p.1 = q.1 then none
  else if s * (q.1 - p.1) = q.2 - p.2 then
    let x := s ^ 2 - p.1 - q.1
    some (x, s * (p.1 - x) - p.2)
  else none

private theorem chord_sound (p q : Point) (s : PallasBaseField) {xy : Coordinates}
    (h : chord (coordinates p) (coordinates q) s = some xy) :
    ∃ r, incomplete p q = some r ∧ coordinates r = xy := by
  unfold chord at h
  split at h
  · contradiction
  · rename_i bad
    have hp := fun hp : (coordinates p).1 = 0 => bad (.inl hp)
    have hq := fun hq : (coordinates q).1 = 0 => bad (.inr (.inl hq))
    have hx : (coordinates p).1 ≠ (coordinates q).1 := fun hx => bad (.inr (.inr hx))
    split at h
    · rename_i hs
      refine ⟨Pallas.group.add p q, ?_, ?_⟩
      · exact (incomplete_defined _ _ _).mpr ⟨mt (coordinates_x_zero p).mpr hp,
          mt (coordinates_x_zero q).mpr hq, fun he => hx (congrArg Pallas.toField he), rfl⟩
      · rw [← Option.some.inj h]
        simp only [coordinates, ← Pallas.toSW_x, ← Pallas.toSW_y] at hp hq hx hs ⊢
        have hp' : ((Pallas.toSW p).x, (Pallas.toSW p).y) ≠ (0, 0) :=
          fun he => hp (congrArg Prod.fst he)
        have hq' : ((Pallas.toSW q).x, (Pallas.toSW q).y) ≠ (0, 0) :=
          fun he => hq (congrArg Prod.fst he)
        have slope := (eq_div_iff (sub_ne_zero.mpr hx.symm)).mpr hs
        simp only [Pallas.toSW_add, SWPoint.add_x, SWPoint.add_y,
          CompElliptic.CurveForms.ShortWeierstrass.add, ite_eq_right hp', ite_eq_right hq',
          ite_eq_right hx, ← slope]
    · contradiction

def checkFold (s : Word → Coordinates) (old : Coordinates) :
    List Word → Slopes → Option Coordinates
  | [], [] => some old
  | j :: words, (first, second) :: slopes => do
    let next ← chord old (s j) first
    let next ← chord next old second
    checkFold s next words slopes
  | _, _ => none

private theorem checkFold_sound (s : Word → Point) (old : Point)
    (words : List Word) (slopes : Slopes) {xy : Coordinates}
    (h : checkFold (coordinates ∘ s) (coordinates old) words slopes = some xy) :
    ∃ r, fold s old words = some r ∧ coordinates r = xy := by
  induction words generalizing old slopes with
  | nil =>
    cases slopes with
    | nil => exact ⟨old, rfl, Option.some.inj h⟩
    | cons => contradiction
  | cons j words ih =>
    cases slopes with
    | nil => contradiction
    | cons pair slopes =>
      obtain ⟨first, second⟩ := pair
      simp only [checkFold] at h
      obtain ⟨mid, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨midPoint, hm', rfl⟩ := chord_sound _ _ _ hm
      obtain ⟨outPoint, ho', rfl⟩ := chord_sound _ _ _ ho
      obtain ⟨r, hr, hxy⟩ := ih outPoint slopes h
      refine ⟨r, ?_, hxy⟩
      change List.foldl (fun acc j => acc.bind (step s j)) (step s j old) words = some r
      rw [step, hm', Option.bind_some, ho']
      exact hr

/-- Look directly into the shared literal table for the kernel computation.
    This avoids reducing the executable array and its point proofs. -/
def generatorCoords (j : Word) : Coordinates :=
  let xy := sData.getD j.val (0, 0)
  (↑xy.1, ↑xy.2)

private theorem generatorCoords_eq : generatorCoords = coordinates ∘ S := by
  funext j
  unfold generatorCoords
  rw [← S_coordinates j]
  exact Prod.ext (ZMod.natCast_zmod_val (Pallas.toField (S j).coordinates.1))
    (ZMod.natCast_zmod_val (Pallas.toField (S j).coordinates.2))

def checkLevel (level : Level) (child : Node) (slopes : Slopes) : Option Node :=
  (checkFold generatorCoords (coordinates merkleQ) (chunks (packedBits level child child)) slopes).map
    fun p => Pallas.ofField p.1

private theorem checkLevel_sound {level : Level} {child result : Node} {slopes : Slopes}
    (h : checkLevel level child slopes = some result) : combine tree level child child = result := by
  unfold checkLevel at h
  rw [generatorCoords_eq] at h
  obtain ⟨xy, hxy, hresult⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, hcoord⟩ := checkFold_sound _ _ _ _ hxy
  rw [combine, compress, tree_readback, hp]
  exact (congrArg (fun z : Coordinates => Pallas.ofField z.1) hcoord).trans hresult

/-- The two children of an unfilled interval are the same unfilled interval at
    the previous height, so each checked level is used once. -/
theorem extend {n : Nat} {child result : Node} {slopes : Slopes} (level : n < depth)
    (previous : interval (referenceMerge tree) uncommitted n [] = child)
    (checked : checkLevel ⟨n, level⟩ child slopes = some result) :
    interval (referenceMerge tree) uncommitted (n + 1) [] = result := by
  simpa only [interval, List.take_nil, List.drop_nil, previous, referenceMerge, dite_eq_left level]
    using checkLevel_sound checked

end Zcash.Primitives.Sinsemilla.EmptyRootCheck
