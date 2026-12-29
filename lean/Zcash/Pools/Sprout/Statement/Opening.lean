module

public import Zcash.Pools.Sprout.Statement.Primitives
import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.Statement

open Zcash.Encoding.Fields Zcash.Types Zcash.Primitives

/-- The canonical commitment message is a lead byte, a 32-byte address key,
an 8-byte value, a 32-byte rho and a 32-byte trapdoor. -/
theorem Note.commitmentMessage_size (note : Note) : note.commitmentMessage.size = 105 := by
  simp only [Note.commitmentMessage, Hash32.appendWireBytes, appendLE_size, ByteArray.size_push]
  rfl

private theorem appendLE_eq_fields {a b : ByteArray} {width x y : Nat}
    (prefixSize : a.size = b.size) (xFits : x < 256 ^ width) (yFits : y < 256 ^ width)
    (same : appendLE a width x = appendLE b width y) : a = b ∧ x = y := by
  constructor
  · rw [appendLE_prefix a, appendLE_prefix b] at same
    exact ByteArray.append_inj_left same prefixSize
  · rw [← Nat.mod_eq_of_lt xFits, ← Nat.mod_eq_of_lt yFits,
      ← appendLE_value a width x, ← appendLE_value b width y, same, prefixSize]

private theorem hashFits (hash : Hash32) : hash.toNat < 256 ^ 32 := hash.isLt

private theorem valueFits (value : UInt64) : value.toNat < 256 ^ 8 := value.toNat_lt_size

/-- Fixed widths and canonical little-endian encoding make the *message*,
not its hash, injective in all four note fields. -/
theorem Note.commitmentMessage_injective {a b : Note}
    (same : a.commitmentMessage = b.commitmentMessage) : a = b := by
  simp only [Note.commitmentMessage, Hash32.appendWireBytes] at same
  obtain ⟨samePrior, trapdoor⟩ := appendLE_eq_fields
    (by simp [appendLE_size]) (hashFits a.trapdoor) (hashFits b.trapdoor) same
  obtain ⟨samePrior, rho⟩ := appendLE_eq_fields
    (by simp [appendLE_size]) (hashFits a.rho) (hashFits b.rho) samePrior
  obtain ⟨samePrior, value⟩ := appendLE_eq_fields
    (by simp [appendLE_size]) (valueFits a.value) (valueFits b.value) samePrior
  obtain ⟨_, addressKey⟩ := appendLE_eq_fields
    rfl (hashFits a.addressKey) (hashFits b.addressKey) samePrior
  cases a
  cases b
  simp only [Note.mk.injEq]
  exact ⟨BitVec.eq_of_toNat_eq addressKey, UInt64.toNat_inj.mp value,
    BitVec.eq_of_toNat_eq rho, BitVec.eq_of_toNat_eq trapdoor⟩

/-- An exact binding failure at two typed note openings: distinct valid
105-byte messages with the same full, padded SHA-256 digest in raw order. -/
structure Note.CommitmentCollision (a b : Note) : Prop where
  firstSize : a.commitmentMessage.size = 105
  secondSize : b.commitmentMessage.size = 105
  distinctMessages : a.commitmentMessage ≠ b.commitmentMessage
  sameDigest : (Sha256.hash a.commitmentMessage).val = (Sha256.hash b.commitmentMessage).val

theorem Note.eq_or_commitment_collision {a b : Note} (same : a.commitment = b.commitment) :
    a = b ∨ a.CommitmentCollision b := by
  classical
  by_cases equal : a = b
  · exact Or.inl equal
  · have raw := congrArg Hash32.toWireBytes same
    exact Or.inr ⟨a.commitmentMessage_size, b.commitmentMessage_size,
      fun messages => equal (Note.commitmentMessage_injective messages), by
        simpa only [Note.commitment, Sha256.Digest.toHash32, Hash32.toWireBytes_ofWireBytes32]
          using raw⟩

end Zcash.Pools.Sprout.Statement
