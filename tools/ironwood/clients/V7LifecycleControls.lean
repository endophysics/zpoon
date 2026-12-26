import Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical Zcash.Experimental.NU8.ShieldedState
open Zcash.Chain.Historical.Lifecycle (CompressionFault canonicalBits)

-- Fixed data at the inventory boundary, not a purported signed block.
private def key : Hash32 := 27
private def parent : NotePoolState := emptyOrchardState
private def used : NotePoolState := {parent with nullifiers := parent.nullifiers.insert key key}
private def oldRoot : Hash32 := parent.current.root

example : Inventory.checkAnchors parent [oldRoot] = true ∧ Inventory.checkAnchors used [oldRoot] = true := by native_decide
example : ((Inventory.insertFresh parent.nullifiers [key]).map (fun ks => ks[key]?)) = some (some key) := by native_decide
example : (Inventory.insertFresh parent.nullifiers [key,key]).isNone = true := by native_decide
example : (Inventory.insertFresh used.nullifiers [key]).isNone = true := by native_decide
-- The other namespace's parent has not acquired `key` merely because this one has.
example : (Inventory.insertFresh parent.nullifiers [key]).isSome = true := by native_decide

private def toy : Primitives := ⟨fun _ _ => .identity, fun _ _ _ => none, fun _ _ => none, fun _ _ => 0⟩
private def zeroPath : MerklePath := ⟨List.replicate 32 0, by simp, 0⟩

-- The permissive exceptional case does not imply equality of the leaf with padding
-- or an occupied index. It can admit a path even for an inconsistent anchor.
example : zeroPath.Valid toy 0 7 := by
  change ∃ a b : ScalarBits, _
  exact ⟨0,0,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

-- A noncanonical circuit representative may decode to the same exact node.
private def highZero : ScalarBits := ⟨pallasQ, by decide⟩
example : baseOfNat highZero.val = 0 ∧
    CompressionFault toy ⟨0, by decide⟩ (highZero,0) (canonicalBits 0,0) :=
  ⟨Fin.ext (Nat.mod_self _), .noncanonical (.inl (Nat.le_refl _))⟩

-- A positive x-coordinate example is not an injective point decoding.
example (pt : NonidentityPoint)
    (opposite : (Zcash.Primitives.Pallas.group.neg pt.val).extract = pt.val.extract)
    (distinct : Zcash.Primitives.Pallas.group.neg pt.val ≠ pt.val) :
    ∃ a b : Point, a.extract = b.extract ∧ a ≠ b :=
  ⟨Zcash.Primitives.Pallas.group.neg pt.val,pt.val,opposite,distinct⟩

#eval "inventory and permissive-path model controls passed"
