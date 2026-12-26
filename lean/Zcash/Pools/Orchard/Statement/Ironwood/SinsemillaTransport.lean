import Zcash.Pools.Orchard.Statement.Ironwood.Correspondence
import Zcash.Primitives.Sinsemilla.Kernel

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Pallas (ofField toField ofField_toField)

namespace SinsemillaTransport

open Zcash.Primitives.Sinsemilla (Word)

@[simp] theorem point_identity : point .identity = 0 := rfl

@[simp] theorem point_eq_zero (p : Point) : point p = 0 ↔ p = .identity :=
  point_injective.eq_iff (b := .identity)

@[simp] theorem point_extract (p : Point) : ofField (point p).x = p.extract := rfl

private theorem extract_eq_iff (a b : Point) :
    (point a).x = (point b).x ↔ a.extract = b.extract := by
  change toField a.extract = toField b.extract ↔ a.extract = b.extract
  exact (Function.LeftInverse.injective ofField_toField).eq_iff

/-- The incomplete-addition guards agree, including for the identity and opposite points. -/
theorem incomplete_point (a b : Point) :
    (Zcash.Primitives.Sinsemilla.incomplete a b).map point =
      Zcash.Circuits.Point.incompleteAdd (point a) (point b) := by
  simp only [Zcash.Primitives.Sinsemilla.incomplete, Zcash.Circuits.Point.incompleteAdd_def,
    point_eq_zero, extract_eq_iff]
  split <;> simp

private theorem map_point_injective : Function.Injective (Option.map point) :=
  Option.map_injective point_injective

theorem incomplete_none_iff (a b : Point) :
    Zcash.Primitives.Sinsemilla.incomplete a b = none ↔
      Zcash.Circuits.Point.incompleteAdd (point a) (point b) = none := by
  rw [← incomplete_point]
  exact map_point_injective.eq_iff.symm

theorem incomplete_some_iff (a b c : Point) :
    Zcash.Primitives.Sinsemilla.incomplete a b = some c ↔
      Zcash.Circuits.Point.incompleteAdd (point a) (point b) = some (point c) := by
  rw [← incomplete_point]
  exact map_point_injective.eq_iff.symm

theorem partialAdd_point (a b : Option Point) :
    (Zcash.Primitives.Sinsemilla.partialAdd a b).map point =
      (a.map point).bind fun x =>
        (b.map point).bind (Zcash.Circuits.Point.incompleteAdd x) := by
  cases a <;> cases b <;> first | rfl | exact incomplete_point _ _

/-- Both partial additions use the old accumulator in the same position. -/
theorem step_point {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (j : Word) (old : Point) :
    (Zcash.Primitives.Sinsemilla.step s j old).map point =
      Zcash.Circuits.Specs.Sinsemilla.step S j.val (point old) := by
  rw [Zcash.Primitives.Sinsemilla.step, Zcash.Circuits.Specs.Sinsemilla.step,
    Zcash.Circuits.Point.doubleAndAdd, ← hs j, ← incomplete_point]
  cases Zcash.Primitives.Sinsemilla.incomplete old (s j) with
  | none => rfl
  | some next => exact incomplete_point next old

theorem step_none_iff {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (j : Word) (old : Point) :
    Zcash.Primitives.Sinsemilla.step s j old = none ↔
      Zcash.Circuits.Specs.Sinsemilla.step S j.val (point old) = none := by
  rw [← step_point hs]
  exact map_point_injective.eq_iff.symm

theorem step_some_iff {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (j : Word) (old next : Point) :
    Zcash.Primitives.Sinsemilla.step s j old = some next ↔
      Zcash.Circuits.Specs.Sinsemilla.step S j.val (point old) = some (point next) := by
  rw [← step_point hs]
  exact map_point_injective.eq_iff.symm

/-- Refinement of the entire partial fold, with no restriction on list length or initial point.
The imported concatenation law applies at chunk boundaries, not at separately padded bit
boundaries. -/
theorem fold_point {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (q : Point) (words : List Word) :
    (Zcash.Primitives.Sinsemilla.fold s q words).map point =
      Zcash.Circuits.Specs.Sinsemilla.hashToPoint S (point q) (words.map Fin.val) := by
  induction words using List.reverseRecOn with
  | nil => rfl
  | append_singleton words j ih =>
    rw [Zcash.Primitives.Sinsemilla.fold_append, List.map_append,
      Zcash.Circuits.Specs.Sinsemilla.hashToPoint_append, ← ih]
    cases Zcash.Primitives.Sinsemilla.fold s q words with
    | none => rfl
    | some a => exact step_point hs j a

theorem fold_none_iff {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (q : Point) (words : List Word) :
    Zcash.Primitives.Sinsemilla.fold s q words = none ↔
      Zcash.Circuits.Specs.Sinsemilla.hashToPoint S (point q) (words.map Fin.val) = none := by
  rw [← fold_point hs]
  exact map_point_injective.eq_iff.symm

theorem fold_some_iff {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (q result : Point) (words : List Word) :
    Zcash.Primitives.Sinsemilla.fold s q words = some result ↔
      Zcash.Circuits.Specs.Sinsemilla.hashToPoint S (point q) (words.map Fin.val) =
        some (point result) := by
  rw [← fold_point hs]
  exact map_point_injective.eq_iff.symm

/-- A defined imported result has a represented preimage equal to the concrete result. -/
theorem hashToPoint_some_iff {s : Word → Point} {S : Nat → Aff}
    (hs : ∀ j, point (s j) = S j.val) (q : Point) (words : List Word) (result : Aff) :
    Zcash.Circuits.Specs.Sinsemilla.hashToPoint S (point q) (words.map Fin.val) = some result ↔
      ∃ represented, Zcash.Primitives.Sinsemilla.fold s q words = some represented ∧
        point represented = result := by
  rw [← fold_point hs, Option.map_eq_some_iff]

end SinsemillaTransport
end Zcash.Pools.Orchard.Statement.Ironwood
