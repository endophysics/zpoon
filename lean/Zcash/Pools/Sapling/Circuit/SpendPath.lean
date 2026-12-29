module

public import Zcash.Pools.Sapling.Circuit.GadgetWindows
public import Zcash.Pools.Sapling.Statement.Concrete

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub
open Zcash.Primitives.Pedersen
open Zcash.Primitives.Pedersen.Protocol (merkleBits merkleCRH_refines segmentMeaning)

/-- The SDK label at offset i from the leaf is i. The statement supplies the
    equivalent root-numbered layer 31−i; `merkleBits` implements that bridge. -/
def pathCompression (layer : Nat) (left right : MerkleBits) : BaseField :=
  ofField (groupSegments (merkleBits layer left right) segmentMeaning (segmentCount 516)).x

theorem pathCompression_eq (layer : Nat) (left right : MerkleBits) :
    pathCompression layer left right = Concrete.primitives.merkleCRH layer left right := by
  change _ = Zcash.Primitives.Pedersen.Protocol.merkleCRH layer left right
  rw [merkleCRH_refines, pathCompression, groupPedersen]

/-- Each pair of 255-bit representatives is materialized by the actual
    conditional reversal followed by two *non-strict* decompositions. This
    trace names the representative of the running node as well as that of
    the sibling, with no modulo-q normalization before hashing. -/
def PathTrace : Nat → Nat → BaseField → List MerkleBits → List MerkleBits → BaseField → Prop
  | _, _, node, [], [], root => node = root
  | layer, position, node, sibling :: siblings, current :: currents, root =>
    baseOfNat current.val = node ∧
      PathTrace (layer - 1) (position / 2)
        (if position % 2 = 0 then pathCompression layer current sibling
         else pathCompression layer sibling current) siblings currents root
  | _, _, _, _, _, _ => False

theorem pathTrace_iff (layer position : Nat) (node root : BaseField) (siblings : List MerkleBits) :
    (∃ currents, PathTrace layer position node siblings currents root) ↔
      MerkleWalk Concrete.primitives layer position node siblings root := by
  induction siblings generalizing layer position node with
  | nil =>
    constructor
    · rintro ⟨(_ | _), h⟩
      · exact h
      · exact False.elim h
    · intro h
      exact ⟨[], h⟩
  | cons sibling siblings ih =>
    constructor
    · rintro ⟨currents, h⟩
      cases currents with
      | nil => exact False.elim h
      | cons current currents =>
        have step := h.2
        exact ⟨current, h.1, (ih ..).mp ⟨currents, by simpa only [pathCompression_eq] using step⟩⟩
    · rintro ⟨current, head, tail⟩
      obtain ⟨currents, trace⟩ := (ih ..).mpr tail
      exact ⟨current :: currents, head, by simpa only [pathCompression_eq] using trace⟩

theorem pathTrace_exists_root (layer position : Nat) (node : BaseField) (siblings : List MerkleBits) :
    ∃ currents root, PathTrace layer position node siblings currents root := by
  induction siblings generalizing layer position node with
  | nil => exact ⟨[], node, rfl⟩
  | cons sibling siblings ih =>
    let current : MerkleBits := ⟨node.val, node.isLt.trans (by decide)⟩
    obtain ⟨currents, root, tail⟩ := ih (layer - 1) (position / 2)
      (if position % 2 = 0 then pathCompression layer current sibling else pathCompression layer sibling current)
    exact ⟨current :: currents, root, Fin.ext (Nat.mod_eq_of_lt node.isLt), tail⟩

/-- An unrelated public anchor is allowed exactly when the value is zero.
    Even then the circuit still has a path trace and computes a private root. -/
theorem path_and_anchor_iff (value : UInt64) (path : MerklePath) (leaf anchor : BaseField) :
    (∃ currents root, PathTrace 31 path.position.toNat leaf path.siblings currents root ∧
      (toField root - toField anchor) * (value.toNat : Fr) = 0) ↔
      value = 0 ∨ path.Valid Concrete.primitives leaf anchor := by
  constructor
  · rintro ⟨currents, root, trace, guard⟩
    rcases (root_row value _ _).mp guard with zero | eq
    · exact .inl zero
    · have h := toField_injective eq
      subst root
      exact .inr ((pathTrace_iff ..).mp ⟨currents, trace⟩)
  · rintro (rfl | valid)
    · obtain ⟨currents, root, trace⟩ := pathTrace_exists_root 31 path.position.toNat leaf path.siblings
      exact ⟨currents, root, trace, (root_row 0 _ _).mpr (.inl rfl)⟩
    · obtain ⟨currents, trace⟩ := (pathTrace_iff 31 path.position.toNat leaf anchor path.siblings).mpr valid
      exact ⟨currents, anchor, trace, (root_row value _ _).mpr (.inr rfl)⟩

end Zcash.Pools.Sapling.Circuit
