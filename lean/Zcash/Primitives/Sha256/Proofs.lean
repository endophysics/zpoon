module

public import Zcash.Primitives.Sha256.Exec
public import Zcash.Primitives.Sha256.Model
public import Zcash.Primitives.Sha256.Fips.Bridge

@[expose] public section

namespace Zcash.Primitives.Sha256

/-- Whole-message refinement, including the total modular-length extension. -/
theorem hash_eq_model (bytes : ByteArray) : hash bytes = Model.hash bytes := by
  apply Subtype.ext
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change (Fips.Fast.sha256 bytes).data.toList =
    ((Fips.Spec.sha256_bytes bytes.data.toList).toByteArray).data.toList
  rw [List.toList_data_toByteArray, Fips.Fast.sha256_eq_impl, Fips.Bridge.sha256_bridge]

/-- SHA256d uses exactly the unmodified raw model digest as its second input. -/
theorem double_eq_model (bytes : ByteArray) :
    double bytes = Model.hash (Model.hash bytes).val := by
  unfold double
  rw [hash_eq_model, hash_eq_model]

/-- The byte-domain bound is exactly the FIPS bit-length bound. -/
theorem standard_iff_bitLength (bytes : ByteArray) :
    Standard bytes ↔ 8 * bytes.size < 2^64 := by
  unfold Standard
  omega

/-- Conversion to the model's MSB-first bits and back preserves every byte. -/
theorem bytes_bits_roundtrip (bytes : ByteArray) :
    (Fips.Spec.bytesOfBits (Fips.Spec.bitsOfBytes bytes.data.toList)).toByteArray = bytes := by
  rw [Fips.Spec.bytesOfBits_bitsOfBytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray]

/-- The encoded eight-byte length field, interpreted big-endian, is modular. -/
theorem lengthBytes_modular (bitLength : Nat) :
    Fips.Spec.natOfBits (Fips.Spec.bitsOfBytes (Fips.Impl.lengthBytes bitLength)) =
      bitLength % 2^64 := by
  rw [Fips.Bridge.bitsOfBytes_lengthBytes, Fips.Spec.natOfBits_bitsOfNat]

/-- The 64-bit FIPS length field represents the bit length modulo 2^64. -/
theorem bitLength_modular (bytes : ByteArray) :
    Fips.Spec.natOfBits (Fips.Spec.bitsOfNat 64 (8 * bytes.size)) =
      (8 * bytes.size) % 2^64 := Fips.Spec.natOfBits_bitsOfNat _ _

/-- On the exact FIPS byte domain, length encoding does not wrap. -/
theorem bitLength_no_wrap (bytes : ByteArray) (h : Standard bytes) :
    Fips.Spec.natOfBits (Fips.Spec.bitsOfNat 64 (8 * bytes.size)) = 8 * bytes.size := by
  rw [bitLength_modular, Nat.mod_eq_of_lt]
  unfold Standard at h
  omega

/-- Within the standard domain, the actual big-endian length field does not wrap. -/
theorem lengthBytes_no_wrap (bytes : ByteArray) (h : Standard bytes) :
    Fips.Spec.natOfBits (Fips.Spec.bitsOfBytes (Fips.Impl.lengthBytes (8 * bytes.size))) =
      8 * bytes.size := by
  rw [Fips.Bridge.bitsOfBytes_lengthBytes]
  exact bitLength_no_wrap bytes h

end Zcash.Primitives.Sha256
