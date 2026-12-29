module

public import Zcash.Primitives.Sha512.Internal.Refinement
public import Zcash.Encoding.Fields.Spec
import Zcash.Encoding.Fields.Proofs

/-! Whole-byte SHA-512 (FIPS 180-4) and its Ed25519 byte interpretation. -/

@[expose] public section

namespace Zcash.Primitives.Sha512

open EthLib.Base
open Zcash.Encoding.Fields (littleEndianValue littleEndianValue_in_range)

/-- The SHA-512 digest in standard byte order: eight big-endian words, 64 bytes. -/
def digest (message : ByteArray) : ByteArray := Internal.hash message

/-- The independent bitvector model, including padding, chaining and serialization. -/
abbrev specDigest := Internal.Spec.hash

/-- Complete byte-level correspondence, including the total modular-length extension. -/
theorem digest_eq_spec (message : ByteArray) : digest message = specDigest message :=
  Internal.hash_eq_spec message

@[simp] theorem digest_size (message : ByteArray) : (digest message).size = 64 :=
  Internal.hash_size message

/-- The same digest bytes read as one little-endian integer. No point or word is re-encoded. -/
def digestLE (message : ByteArray) : BitVec 512 :=
  BitVec.ofNat 512 (littleEndianValue (digest message) 0 64)

set_option exponentiation.threshold 512 in
/-- No bits are truncated when packing all 64 digest bytes into the Ed25519 challenge word. -/
theorem digestLE_toNat (message : ByteArray) :
    (digestLE message).toNat = littleEndianValue (digest message) 0 64 := by
  have width : (256 : Nat) ^ 64 = 2 ^ 512 := (Nat.pow_mul 2 8 64).symm
  rw [digestLE, BitVec.toNat_ofNat, ← width,
    Nat.mod_eq_of_lt (littleEndianValue_in_range (digest message) 0 64)]

/-- FIPS 180-4 admits byte strings of strictly fewer than `2^125` bytes. -/
def StandardDomain (message : ByteArray) : Prop := message.size < 2 ^ 125

theorem standardDomain_iff_bitLength (message : ByteArray) :
    StandardDomain message ↔ 8 * message.size < 2 ^ 128 := by
  unfold StandardDomain
  rw [show (2 : Nat) ^ 128 = 8 * 2 ^ 125 by decide]
  omega

/-- The 16-byte big-endian bit length used by the executable padding. -/
abbrev lengthField := Internal.lengthBytes

@[simp] theorem lengthField_size (size : Nat) : (lengthField size).size = 16 :=
  Internal.lengthBytes_size size

private theorem lengthField_eq_toBE (size : Nat) :
    (lengthField size).data = (ByteOrder.toBE 16 (8 * size)).toArray := by
  change (Array.ofFn fun j : Fin 16 =>
    UInt8.ofNat ((size * 8) >>> (120 - 8 * j.val))) = (ByteOrder.toBE 16 (8 * size)).toArray
  apply Array.ext
  · simp
  · intro i hi _
    have inside : i < 16 := by simpa using hi
    change _ = (ByteOrder.toBE 16 (8 * size))[i]
    have exponent : 120 - 8 * i = 8 * (16 - 1 - i) := by omega
    have shiftPower : (2 : Nat) ^ (120 - 8 * i) = 256 ^ (16 - 1 - i) :=
      (congrArg (2 ^ ·) exponent).trans (Nat.pow_mul 2 8 (16 - 1 - i))
    simp only [Array.getElem_ofFn, ByteOrder.getElem_toBE inside, Nat.shiftRight_eq_div_pow]
    rw [Nat.mul_comm size 8, shiftPower]
    exact UInt8.ofNat_mod_size.symm

/-- The total padding keeps the low 128 bits outside the FIPS domain. -/
theorem lengthField_value_mod (size : Nat) :
    ByteOrder.ofBE (lengthField size).data.toList = (8 * size) % 2 ^ 128 := by
  rw [lengthField_eq_toBE]
  exact ByteOrder.ofBE_toBE 16 (8 * size)

/-- Inside the FIPS domain, padding stores the exact bit length, without wraparound. -/
theorem lengthField_exact {message : ByteArray} (domain : StandardDomain message) :
    ByteOrder.ofBE (lengthField message.size).data.toList = 8 * message.size := by
  rw [lengthField_value_mod, Nat.mod_eq_of_lt ((standardDomain_iff_bitLength message).mp domain)]

/-- The actual input to the block compressor. -/
abbrev padded := Internal.pad

/-- The byte-level padding preserves the message and appends the specified delimiter, zeros and length. -/
theorem padded_eq_spec (message : ByteArray) : padded message = Internal.Spec.padded message :=
  Internal.pad_eq_spec message

/-- Every padded input consists of whole 128-byte blocks, including the empty message. -/
theorem padded_size_mod (message : ByteArray) : (padded message).size % 128 = 0 :=
  Internal.pad_size_mod message

/-- The final 16 bytes of the actual padded input are the length field. -/
theorem padded_lengthField (message : ByteArray) :
    let input := padded message
    input.extract (input.size - 16) input.size = lengthField message.size :=
  Internal.Padding.pad_length_suffix Internal.lengthBytes_size message

end Zcash.Primitives.Sha512
