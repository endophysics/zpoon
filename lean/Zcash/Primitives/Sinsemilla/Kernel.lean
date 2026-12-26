module

public import Zcash.Primitives.Pallas.Concrete

@[expose] public section

namespace Zcash.Primitives.Sinsemilla

open Zcash.Pools.Orchard.Statement

abbrev Word := Fin 1024

def maxBits : Nat := 10 * 253

/-- Invalid calls are not mathematical bottom. A caller supplies the logical
width, not the number of bits in a byte-aligned container. -/
inductive Error where
  | overlength
  | unsupportedDomain
  deriving DecidableEq, Repr

/-- `concretesinsemillahash`: no terminator or length word. -/
def chunks {n : Nat} (msg : BitVec n) : List Word :=
  (List.range ((n + 9) / 10)).map fun i =>
    ⟨msg.toNat / 2 ^ (10 * i) % 1024, Nat.mod_lt _ (by decide)⟩

@[simp] theorem chunks_length (msg : BitVec n) : (chunks msg).length = (n + 9) / 10 := by
  simp [chunks]

theorem steps_bound (msg : BitVec n) (h : n ≤ maxBits) : (chunks msg).length ≤ 253 := by
  rw [chunks_length]
  unfold maxBits at h
  omega

/-- This covers every bit in every emitted word, including positions in
its last word *after* the logical end. `getLsbD` reads those as zero. -/
theorem chunk_bit (msg : BitVec n) {i : Nat} (hi : i < (chunks msg).length) (b : Fin 10) :
    (chunks msg)[i].val.testBit b.val = msg.getLsbD (10 * i + b.val) := by
  simp only [chunks, List.getElem_map, List.getElem_range]
  change (msg.toNat / 2 ^ (10 * i) % 2 ^ 10).testBit b.val = _
  rw [Nat.testBit_mod_two_pow, decide_eq_true b.isLt, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm b.val, BitVec.testBit_toNat]

theorem padding_zero (msg : BitVec n) {i : Nat} (hi : i < (chunks msg).length) (b : Fin 10)
    (past : n ≤ 10 * i + b.val) : (chunks msg)[i].val.testBit b.val = false := by
  rw [chunk_bit msg hi b, BitVec.getLsbD_of_ge _ _ past]

theorem chunks_readback (bits : List Bool) {i : Nat}
    (hi : i < (chunks (BitVec.ofBoolListLE bits)).length) (b : Fin 10) :
    (chunks (BitVec.ofBoolListLE bits))[i].val.testBit b.val = bits.getD (10 * i + b.val) false := by
  rw [chunk_bit _ hi b, BitVec.getLsbD_ofBoolListLE]

/-- Both identity guards matter even when the other x-coordinate differs.
Besides equal points the x test excludes opposites. -/
def incomplete (a b : Point) : Option Point :=
  if a = .identity ∨ b = .identity ∨ a.extract = b.extract then none
  else some (Pallas.group.add a b)

/-- The extension to the protocol's two possibly undefined operands. -/
def partialAdd (a b : Option Point) : Option Point :=
  a.bind fun p => b.bind (incomplete p)

@[simp] theorem partialAdd_none_left (b) : partialAdd none b = none := rfl
@[simp] theorem partialAdd_none_right (a) : partialAdd a none = none := by cases a <;> rfl

theorem incomplete_failure (a b : Point) : incomplete a b = none ↔
    a = .identity ∨ b = .identity ∨ a.extract = b.extract := by
  unfold incomplete
  split <;> simp_all

theorem incomplete_defined (a b c : Point) : incomplete a b = some c ↔
    a ≠ .identity ∧ b ≠ .identity ∧ a.extract ≠ b.extract ∧ Pallas.group.add a b = c := by
  simp [incomplete, and_assoc]

theorem extract_neg (a : Point) : (Pallas.group.neg a).extract = a.extract := by
  change (Pallas.fromSW (-Pallas.toSW a)).coordinates.1 = _
  rw [Pallas.coordinates_fromSW]
  change Pallas.ofField (Pallas.toSW a).x = _
  rw [Pallas.toSW_x, Pallas.ofField_toField]
  rfl

@[simp] theorem incomplete_opposite (a : Point) : incomplete a (Pallas.group.neg a) = none :=
  (incomplete_failure _ _).mpr (.inr (.inr (extract_neg a).symm))

theorem incomplete_nonidentity {a b c : Point} (h : incomplete a b = some c) : c ≠ .identity := by
  obtain ⟨_, _, diff, rfl⟩ := (incomplete_defined _ _ _).mp h
  intro zero
  have eq : a = Pallas.group.neg b := by
    apply Pallas.toSW_injective
    rw [Pallas.toSW_neg]
    apply eq_neg_of_add_eq_zero_left
    rw [← Pallas.toSW_add, zero, Pallas.toSW_identity]
  exact diff ((congrArg Point.extract eq).trans (extract_neg b))

/-- The right operand in the *second* addition is the old accumulator. -/
def step (s : Word → Point) (j : Word) (old : Point) : Option Point :=
  (incomplete old (s j)).bind fun next => incomplete next old

theorem step_rule (s : Word → Point) (j : Word) (old : Point) :
    step s j old = partialAdd (partialAdd (some old) (some (s j))) (some old) := rfl

def fold (s : Word → Point) (q : Point) (words : List Word) : Option Point :=
  words.foldl (fun acc j => acc.bind (step s j)) (some q)

@[simp] theorem fold_nil (s q) : fold s q [] = some q := rfl

theorem fold_append (s q xs ys) : fold s q (xs ++ ys) = (fold s q xs).bind fun p => fold s p ys := by
  unfold fold
  rw [List.foldl_append]
  generalize xs.foldl _ _ = state
  cases state with
  | some => rfl
  | none =>
    change ys.foldl _ none = none
    induction ys with
    | nil => rfl
    | cons j ys ih => exact ih

theorem fold_nonidentity (s : Word → Point) {q p : Point} (hq : q ≠ .identity)
    {words : List Word} (h : fold s q words = some p) : p ≠ .identity := by
  induction words using List.reverseRecOn generalizing p with
  | nil => simpa [← Option.some.inj h] using hq
  | append_singleton xs j _ =>
    rw [fold_append, Option.bind_eq_some_iff] at h
    obtain ⟨old, _, h⟩ := h
    change (incomplete old (s j)).bind _ = some p at h
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp h
    exact incomplete_nonidentity last

/-- `concretesinsemillacommit` uses complete addition for the last operation;
there is no nonidentity guard on its result. -/
def blind (base : Point) (r : Scalar) (x : Option Point) : Option Point :=
  x.map fun p => Pallas.group.add p (Pallas.group.scale r base)

theorem blind_bits (base p : Point) (r : ScalarBits) :
    (blind base r.toScalar (some p)).map Pallas.toSW =
      some (Pallas.toSW p + r.val • Pallas.toSW base) := by
  simp only [blind, Option.map_some, Pallas.toSW_add, Pallas.toSW_scaleBits]

theorem blind_identity (p : Point) (r : Scalar) :
    blind p r (some (Pallas.group.neg (Pallas.group.scale r p))) = some .identity := by
  simp only [blind, Option.map_some, Pallas.laws.addComm (Pallas.group.neg _), Pallas.laws.addNeg]

theorem extract_identity : (some Point.identity).map Point.extract = some 0 := rfl

theorem extract_width (p : Point) : p.extract.val < 2 ^ 255 :=
  Nat.lt_trans p.extract.isLt (by decide : pallasQ < 2 ^ 255)

end Zcash.Primitives.Sinsemilla
