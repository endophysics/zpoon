import Zcash.Encoding.Fields.Proofs
import Zcash.Types

namespace Zcash.Types.Hash32

open Zcash.Encoding.Fields

@[simp] theorem toWireBytes_size (hash : Hash32) : hash.toWireBytes.size = 32 := by
  change (appendLE ByteArray.empty 32 hash.toNat).size = 32
  simpa using appendLE_size ByteArray.empty 32 hash.toNat

/-- Appending to an existing buffer has the same wire meaning as concatenating
the separately encoded hash. -/
theorem appendWireBytes_eq (out : ByteArray) (hash : Hash32) :
    appendWireBytes out hash = out ++ hash.toWireBytes := by
  exact appendLE_prefix out 32 hash.toNat

@[simp] theorem ofWireBytes32_toWireBytes (hash : Hash32) :
    ofWireBytes32 hash.toWireBytes (toWireBytes_size hash) = hash := by
  unfold ofWireBytes32 toWireBytes appendWireBytes
  rw [show (0 : Nat) = (ByteArray.emptyWithCapacity 32).size from rfl, appendLE_value]
  change BitVec.ofNat 256 (hash.toNat % 2 ^ 256) = hash
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt hash.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hash.isLt]

@[simp] theorem ofWireBytes_toWireBytes (hash : Hash32) :
    ofWireBytes hash.toWireBytes = some hash := by
  simp [ofWireBytes, toWireBytes_size]

theorem toWireBytes_ofWireBytes32 (bytes : ByteArray) (width : bytes.size = 32) :
    (ofWireBytes32 bytes width).toWireBytes = bytes := by
  have range := littleEndianValue_in_range bytes 0 32
  have bits : (ofWireBytes32 bytes width).toNat = littleEndianValue bytes 0 32 := by
    rw [ofWireBytes32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact range
  have source : LESpec 32 ⟨bytes, 0, bytes.size⟩
      (littleEndianValue bytes 0 32) ⟨bytes, 32, bytes.size⟩ :=
    ⟨⟨⟨Nat.zero_le _, Nat.le_refl _⟩, rfl, by simp [width]⟩, rfl⟩
  have exactBytes := appendLE_extract_of_spec source
  change appendLE ByteArray.empty 32 (ofWireBytes32 bytes width).toNat = bytes
  rw [bits]
  simpa [← width] using exactBytes.symm

theorem toWireBytes_ofWireBytes {bytes : ByteArray} {hash : Hash32}
    (decoded : ofWireBytes bytes = some hash) : hash.toWireBytes = bytes := by
  unfold ofWireBytes at decoded
  split at decoded
  · rename_i width
    rw [← Option.some.inj decoded]
    exact toWireBytes_ofWireBytes32 bytes width
  · cases decoded

end Zcash.Types.Hash32
