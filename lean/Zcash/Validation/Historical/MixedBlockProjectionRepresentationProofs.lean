module

public import Zcash.Encoding.Words.Proofs
public import Zcash.Validation.Historical.MixedBlockProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockProjection

open Zcash.Encoding.Fields
open Zcash.Types

private def bigEndianValue (bytes : List UInt8) : Nat :=
  bytes.foldl (fun value byte => value * 256 + byte.toNat) 0

private def littleEndianValueList (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte value => byte.toNat + 256 * value) 0

private theorem bigEndianValue_cons (head : UInt8) (tail : List UInt8) :
    bigEndianValue (head :: tail) =
      tail.foldl (fun value byte => value * 256 + byte.toNat) head.toNat := by
  simp [bigEndianValue]

private theorem shifted_byteValue (head : UInt8) (tail : List UInt8) (offset : Nat) :
    byteValue (ByteArray.mk ⟨head :: tail⟩) (offset + 1) =
      byteValue (ByteArray.mk ⟨tail⟩) offset := by
  simp only [byteValue, byteAt]
  change (match (⟨head :: tail⟩ : Array UInt8)[offset + 1]? with
    | some byte => byte.toNat | none => 0) =
    match (⟨tail⟩ : Array UInt8)[offset]? with
    | some byte => byte.toNat | none => 0
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  simp

private theorem shifted_littleEndian (head : UInt8) (tail : List UInt8) (offset width : Nat) :
    littleEndianValue (ByteArray.mk ⟨head :: tail⟩) (offset + 1) width =
      littleEndianValue (ByteArray.mk ⟨tail⟩) offset width := by
  induction width generalizing offset with
  | zero => rfl
  | succ width ih =>
      rw [littleEndianValue_succ, littleEndianValue_succ, shifted_byteValue]
      apply congrArg (fun value => byteValue (ByteArray.mk ⟨tail⟩) offset + 256 * value)
      simpa [Nat.add_assoc] using ih (offset + 1)

private theorem initial_byteValue (head : UInt8) (tail : List UInt8) :
    byteValue (ByteArray.mk ⟨head :: tail⟩) 0 = head.toNat := by
  simp only [byteValue, byteAt]
  change (match (⟨head :: tail⟩ : Array UInt8)[0]? with
    | some byte => byte.toNat | none => 0) = head.toNat
  rw [← Array.getElem?_toList]
  simp

private theorem littleEndianValue_of_list (bytes : List UInt8) :
    littleEndianValue (ByteArray.mk ⟨bytes⟩) 0 bytes.length = littleEndianValueList bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
      simp only [List.length_cons, littleEndianValue_succ, littleEndianValueList, List.foldr]
      rw [initial_byteValue, shifted_littleEndian byte bytes 0 bytes.length, ih]
      rfl

private theorem littleEndianValue_append_single (bytes : List UInt8) (byte : UInt8) :
    littleEndianValueList (bytes ++ [byte]) =
      littleEndianValueList bytes + 256 ^ bytes.length * byte.toNat := by
  induction bytes with
  | nil => simp [littleEndianValueList]
  | cons head bytes ih =>
      change head.toNat + 256 * littleEndianValueList (bytes ++ [byte]) =
        head.toNat + 256 * littleEndianValueList bytes +
          256 ^ (bytes.length + 1) * byte.toNat
      rw [ih, Nat.pow_succ]
      simp only [Nat.mul_add]
      ac_rfl

private theorem bigEndianValue_with_initial (bytes : List UInt8) (value : Nat) :
    bytes.foldl (fun total byte => total * 256 + byte.toNat) value =
      value * 256 ^ bytes.length + bigEndianValue bytes := by
  induction bytes generalizing value with
  | nil => simp [bigEndianValue]
  | cons byte bytes ih =>
      change bytes.foldl (fun total byte => total * 256 + byte.toNat)
        (value * 256 + byte.toNat) = _
      rw [ih]
      change (value * 256 + byte.toNat) * 256 ^ bytes.length + bigEndianValue bytes =
        value * 256 ^ (bytes.length + 1) + bigEndianValue (byte :: bytes)
      rw [Nat.add_mul, Nat.pow_succ, bigEndianValue_cons, ih]
      ac_rfl

private theorem littleEndianValue_reverse (bytes : List UInt8) :
    littleEndianValueList bytes.reverse = bigEndianValue bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
      rw [List.reverse_cons, littleEndianValue_append_single, ih]
      simp only [List.length_reverse]
      rw [bigEndianValue_cons, bigEndianValue_with_initial]
      ac_rfl

private theorem array_reverse (bytes : Array UInt8) :
    bytes.reverse = ⟨bytes.toList.reverse⟩ := by
  apply Array.ext
  · simp
  · intro index left right
    rw [← Array.getElem_toList, ← Array.getElem_toList]
    simp [Array.toList_reverse]

private theorem reversedDigestBytes_value (digest : Zcash.Primitives.Sha256.Digest) :
    littleEndianValue (reversedDigestBytes digest) 0 32 = rawDigestValue digest := by
  unfold reversedDigestBytes rawDigestValue
  rw [array_reverse]
  rw [← Array.foldl_toList]
  have length : digest.val.data.toList.reverse.length = 32 := by
    simpa [Array.toList_reverse] using digest.property
  have encoded := littleEndianValue_of_list digest.val.data.toList.reverse
  rw [length] at encoded
  calc
    littleEndianValue (ByteArray.mk ⟨digest.val.data.toList.reverse⟩) 0 32 =
        littleEndianValueList digest.val.data.toList.reverse := encoded
    _ = bigEndianValue digest.val.data.toList :=
      littleEndianValue_reverse digest.val.data.toList
    _ = List.foldl (fun value byte => value * 256 + byte.toNat) 0
        digest.val.data.toList := rfl

theorem fingerprintValue_toWireBytes (digest : Zcash.Primitives.Sha256.Digest) :
    (fingerprintValue digest).toWireBytes = reversedDigestBytes digest := by
  have width : (reversedDigestBytes digest).size = 32 := by
    unfold reversedDigestBytes
    change digest.val.data.reverse.size = 32
    rw [Array.size_reverse]
    exact digest.property
  have converted : fingerprintValue digest =
      Hash32.ofWireBytes32 (reversedDigestBytes digest) width := by
    unfold fingerprintValue Hash32.ofWireBytes32
    apply congrArg (BitVec.ofNat 256)
    exact (reversedDigestBytes_value digest).symm
  rw [converted, Hash32.toWireBytes_ofWireBytes32]

private theorem rawDigestValue_lt (digest : Zcash.Primitives.Sha256.Digest) :
    rawDigestValue digest < 2 ^ 256 := by
  have bounded : rawDigestValue digest < 256 ^ 32 := by
    rw [← reversedDigestBytes_value digest]
    exact littleEndianValue_in_range (reversedDigestBytes digest) 0 32
  simpa [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] using bounded

/-- Numeric display of the source fingerprint is the independent ordinary
64-digit lowercase representation of the raw SHA bytes; the range proof
prevents `BitVec.ofNat` from discarding a leading or high-order byte. -/
theorem fingerprintValue_displayHex (digest : Zcash.Primitives.Sha256.Digest) :
    (fingerprintValue digest).displayHex = rawDigestHex digest := by
  unfold Hash32.displayHex rawDigestHex fingerprintValue
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rawDigestValue_lt digest)]

end Zcash.Validation.Historical.MixedBlockProjection
