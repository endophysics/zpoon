module

public import Zcash.Primitives.Sinsemilla.Concrete
public import Zcash.Pools.Orchard.NoteTree.Witness.Proofs

public section

namespace Zcash.Primitives.Sinsemilla

open Zcash.Pools.Orchard Zcash.Pools.Orchard.NoteTree NoteTree.Witness Statement

private theorem reduce_bits (x : Node) : baseOfNat (canonicalBits x).val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- `reconstruct` descends from the highest bit; `MerkleWalk` consumes
low bits first. Keep the unconsumed higher position and path as a continuation. -/
private theorem walk (p : Statement.Primitives) (allowZero : Bool) (leaf anchor : Node)
    {d i high : Nat} {top rest : List Node} {node : Node} (height : d ≤ depth) (fit : i < capacity d)
    (root : Path.reconstruct (referenceMerge tree) d i leaf top = some node)
    (next : MerkleWalk (specialize p) allowZero high d node rest anchor) :
    MerkleWalk (specialize p) allowZero (i + capacity d * high) 0 leaf (top.reverse ++ rest) anchor := by
  induction d generalizing i high top rest node with
  | zero =>
    cases top with
    | nil =>
      cases root
      have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit)
      simpa only [this, capacity, Nat.pow_zero, Nat.one_mul, Nat.zero_add, List.reverse_nil, List.nil_append] using next
    | cons => cases root
  | succ d ih =>
    cases top with
    | nil => cases root
    | cons sibling top =>
      have level : d < depth := height
      have eq := canonical p ⟨d, level⟩
      have width : 1 <<< d = capacity d := by simp [Nat.shiftLeft_eq, capacity]
      simp only [Path.reconstruct, width] at root
      rw [capacity_succ, ← Nat.two_mul] at fit ⊢
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      split at root
      · rename_i lower
        obtain ⟨child, sub, rfl⟩ := Option.map_eq_some_iff.mp root
        rw [Nat.mul_comm 2 (capacity d), Nat.mul_assoc]
        apply ih (by omega) lower sub
        rw [MerkleWalk]
        refine ⟨canonicalBits child, canonicalBits sibling, reduce_bits _, reduce_bits _, Or.inr ?_⟩
        rw [eq] at next
        simpa [show 2 * high % 2 = 0 by omega, show 2 * high / 2 = high by omega] using next
      · rename_i upper
        obtain ⟨child, sub, rfl⟩ := Option.map_eq_some_iff.mp root
        have index : i + 2 * capacity d * high = i - capacity d + capacity d * (2 * high + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (capacity d) 2]
          omega
        rw [index]
        apply ih (by omega) (by omega : i - capacity d < capacity d) sub
        rw [MerkleWalk]
        refine ⟨canonicalBits child, canonicalBits sibling, reduce_bits _, reduce_bits _, Or.inr ?_⟩
        rw [eq] at next
        simpa [show (2 * high + 1) % 2 ≠ 0 by omega, show (2 * high + 1) / 2 = high by omega] using next

/-- Ordered canonical membership gives an Action path without needing the
exceptional-zero shortcut. This is one-way: the Action relation also admits
noncanonical decompositions and, for `Valid`, exceptional early termination. -/
theorem inclusion_walk (p : Statement.Primitives) (allowZero : Bool)
    {leaves : List Node} {i : Nat} {path : Path Node}
    (ok : Inclusion (referenceMerge tree) uncommitted depth leaves i path) :
    MerkleWalk (specialize p) allowZero i 0 path.leaf path.siblings path.root := by
  have fit := Nat.lt_of_lt_of_le ok.strict ok.withinCapacity
  have computed := ok.root_equation
  rw [Path.recomputeRoot, ok.index, show 1 <<< depth = capacity depth by simp [Nat.shiftLeft_eq, capacity],
    ite_eq_left fit] at computed
  simpa only [Nat.mul_zero, Nat.add_zero, List.reverse_reverse, List.append_nil] using
    walk p allowZero path.leaf path.root (high := 0) (rest := []) (Nat.le_refl _) fit computed
      (by rw [MerkleWalk])

end Zcash.Primitives.Sinsemilla
