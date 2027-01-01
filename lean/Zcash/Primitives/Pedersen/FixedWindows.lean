module

public import Zcash.Primitives.Pedersen.Proofs
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Zcash.Primitives.Pedersen

open Zcash.Pools.Sapling.Statement
open Jubjub (Affine SubgroupPoint ofAffine)
open Jubjub.Certificate

private def quadruple (p : Triple) : Triple :=
  let t := plus p p
  plus t t

private theorem quadruple_represents {a : Triple} {p : Affine} (h : Represents a p) :
    Represents (quadruple a) ((4 : Int) • p) := by
  have t := plus_represents h h
  rw [show (4 : Int) = 2 * 2 by decide, mul_zsmul, two_zsmul, two_zsmul]
  exact plus_represents t t

private def levels (base : Triple) : (n : Nat) → Vector Triple (n+1)
  | 0 => #v[base]
  | n+1 =>
    let rows := levels base n
    rows.push (quadruple (quadruple rows[n]))

private theorem levels_represents {base : Triple} {p : Affine} (h : Represents base p)
    (n j : Nat) (inside : j ≤ n) : Represents (levels base n)[j] (((16 : Int)^j) • p) := by
  induction n generalizing j with
  | zero =>
    have same : j = 0 := by omega
    subst j
    simpa [levels] using h
  | succ n ih =>
    by_cases same : j = n+1
    · subst j
      rw [levels, Vector.getElem_push_eq]
      have weight : (16 : Int)^(n+1) = 4 * (4 * 16^n) := by rw [pow_succ']; ring
      rw [weight, mul_zsmul, mul_zsmul]
      exact quadruple_represents (quadruple_represents (ih n (by omega)))
    · rw [levels, Vector.getElem_push_lt (by omega)]
      exact ih j (by omega)

private def magnitudes (p : Triple) : Vector Triple 4 :=
  let twice := plus p p
  #v[p, twice, plus twice p, plus twice twice]

private theorem magnitudes_represents {a : Triple} {p : Affine} (h : Represents a p) (i : Fin 4) :
    Represents (magnitudes a)[i] (Int.ofNat (i.val+1) • p) := by
  fin_cases i
  · change Represents a ((1 : Int) • p)
    simpa using h
  · change Represents (plus a a) ((2 : Int) • p)
    rw [two_zsmul]
    exact plus_represents h h
  · change Represents (plus (plus a a) a) ((3 : Int) • p)
    rw [show (3 : Int) = 2 + 1 by decide, add_zsmul, one_zsmul, two_zsmul]
    exact plus_represents (plus_represents h h) h
  · exact quadruple_represents h

/-- The window table describes a specific subgroup base, not an unchecked
external artifact. Rows carry multiples 1..4 of the positional base. -/
structure FixedWindows (base : SubgroupPoint) where
  rows : Vector (Vector Triple 4) 63
  represents : ∀ (pos : Fin 63) (i : Fin 4),
    Represents (rows[pos.val])[i] ((Int.ofNat (i.val+1) * (16 : Int)^pos.val) • affine base)

/-- Traverse positional powers once; each starts four doublings after the last. -/
@[no_expose] def fixedWindows (base : SubgroupPoint) : FixedWindows base :=
  let powers := levels (enc base.val) 62
  ⟨powers.map magnitudes, by
    intro pos i
    rw [Vector.getElem_map, mul_zsmul]
    exact magnitudes_represents (levels_represents (enc_represents ⟨base.val, base.property.1⟩)
      62 pos.val (by have := pos.isLt; omega)) i⟩

private def negate (p : Triple) : Triple := ⟨jubjubQ - p.x % jubjubQ, p.y, p.z⟩

private theorem negate_represents {a : Triple} {p : Affine} (h : Represents a p) :
    Represents (negate a) (-p) := by
  obtain ⟨z, x, y⟩ := h
  refine ⟨z, ?_, y⟩
  change ((jubjubQ - a.x % jubjubQ : Nat) : Jubjub.F) = -p.x * (a.z : Jubjub.F)
  rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos _)).le, ZMod.natCast_self, zero_sub,
    ZMod.natCast_mod, x, neg_mul]

private def magnitudeIndex (a b : Bool) : Fin 4 :=
  ⟨a.toNat + 2 * b.toNat, by cases a <;> cases b <;> decide⟩

private def selectDigit (row : Vector Triple 4) (a b sign : Bool) : Triple :=
  let p := row[magnitudeIndex a b]
  if sign then negate p else p

private theorem selectDigit_represents {base : SubgroupPoint} (table : FixedWindows base)
    (pos : Fin 63) (a b sign : Bool) :
    Represents (selectDigit table.rows[pos.val] a b sign) ((signedDigit a b sign * (16 : Int)^pos.val) • affine base) := by
  have mag : signedDigit a b false = Int.ofNat ((magnitudeIndex a b).val+1) := by
    cases a <;> cases b <;> rfl
  have sign_eq : signedDigit a b true = -signedDigit a b false := by
    cases a <;> cases b <;> rfl
  have value := table.represents pos (magnitudeIndex a b)
  rw [← mag] at value
  cases sign
  · exact value
  · rw [sign_eq, neg_mul, neg_zsmul]
    exact negate_represents value

private def windowSum {base : SubgroupPoint} (table : FixedWindows base) (bits : BitVec width) (first : Nat) :
    (n : Nat) → n ≤ 63 → Triple
  | 0, _ => neutral
  | n+1, bound =>
    let chunk := first + n
    plus (windowSum table bits first n (by omega))
      (selectDigit table.rows[n] (bits.getLsbD (3 * chunk)) (bits.getLsbD (3 * chunk + 1))
        (bits.getLsbD (3 * chunk + 2)))

private theorem windowSum_represents {base : SubgroupPoint} (table : FixedWindows base)
    (bits : BitVec width) (first n : Nat) (bound : n ≤ 63) :
    Represents (windowSum table bits first n bound) (encode bits first n • affine base) := by
  induction n with
  | zero => simpa [windowSum, encode] using neutral_represents
  | succ n ih =>
    rw [windowSum, encode_eq, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← encode_eq, add_zsmul]
    exact plus_represents (ih (by omega)) (selectDigit_represents table ⟨n, by omega⟩ _ _ _)

private def aggregateFixed (bits : BitVec width) :
    (n : Nat) → (base : Fin n → SubgroupPoint) → ((i : Fin n) → FixedWindows (base i)) → Triple
  | 0, _, _ => neutral
  | n+1, base, tables =>
    plus (aggregateFixed bits n (fun i => base i.castSucc) (fun i => tables i.castSucc))
      (windowSum (tables (Fin.last n)) bits (63*n) (segmentLength width n) (Nat.min_le_left ..))

private theorem aggregateFixed_refines (bits : BitVec width) (n : Nat) (base : Fin n → SubgroupPoint)
    (tables : (i : Fin n) → FixedWindows (base i)) (meaning : Nat → Affine)
    (agree : ∀ i : Fin n, affine (base i) = meaning i.val) :
    Represents (aggregateFixed bits n base tables) (((List.range n).map fun i => segment bits i • meaning i).sum) := by
  induction n with
  | zero => exact neutral_represents
  | succ n ih =>
    have last : affine (base (Fin.last n)) = meaning n := agree (Fin.last n)
    rw [aggregateFixed, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← last, ← segmentScalar_eq]
    exact plus_represents (ih _ _ (fun i => agree i.castSucc)) (windowSum_represents ..)

/-- Use prepared signed windows for the exact points, with the original input
width, segment order, short-segment padding and single final normalization. -/
@[no_expose] def hashPointFixed (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (tables : (i : Fin (segmentCount width)) → FixedWindows (base i)) : Point :=
  normalize (aggregateFixed bits (segmentCount width) base tables)

theorem hashPointFixed_eq (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (tables : (i : Fin (segmentCount width)) → FixedWindows (base i)) :
    hashPointFixed bits base tables = hashPoint bits base := by
  let meaning i := if h : i < segmentCount width then affine (base ⟨i, h⟩) else 0
  have agree (i : Fin (segmentCount width)) : affine (base i) = meaning i.val := by simp [meaning, i.isLt]
  exact (normalize_refines (aggregateFixed_refines bits _ base tables meaning agree)).trans
    (hashPoint_refines bits base meaning agree).symm

end Zcash.Primitives.Pedersen
