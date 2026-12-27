module

public import Zcash.Primitives.SaplingPRF.Exec
public import Zcash.Primitives.Blake2s256.Proofs
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Primitives.SaplingPRF

open Zcash.Types Zcash.Encoding.Fields
open Blake2s256 (Digest hash_eq_model)

theorem nfPersonalization_bytes : nfPersonalization.val = ⟨#[90, 99, 97, 115, 104, 95, 110, 102]⟩ := rfl

theorem ivkPersonalization_bytes : ivkPersonalization.val = ⟨#[90, 99, 97, 115, 104, 105, 118, 107]⟩ := rfl

/-- Exactly the diagram order, in raw wire bytes on each half. -/
theorem message_eq (first second : Hash32) :
    message first second = first.toWireBytes ++ second.toWireBytes := by
  rw [message, Hash32.appendWireBytes_eq]
  rfl

@[simp] theorem message_size (first second : Hash32) : (message first second).size = 64 := by
  rw [message_eq, ByteArray.size_append, Hash32.toWireBytes_size, Hash32.toWireBytes_size]

def wire (x : Hash32) : Digest := ⟨x.toWireBytes, x.toWireBytes_size⟩

@[simp] theorem wire_ofWireBytes32 (x : Digest) :
    wire (Hash32.ofWireBytes32 x.val x.property) = x :=
  Subtype.ext (Hash32.toWireBytes_ofWireBytes32 x.val x.property)

theorem prfNf_refines (nk rho : Hash32) :
    (prfNf nk rho).toWireBytes = (Spec.prfNf (wire nk) (wire rho)).val := by
  simp only [prfNf, Hash32.toWireBytes_ofWireBytes32, hash_eq_model, message_eq]
  rfl

theorem ivkDigest_refines (ak nk : Hash32) : ivkDigest ak nk = Spec.ivkDigest (wire ak) (wire nk) := by
  rw [ivkDigest, hash_eq_model, message_eq]
  rfl

theorem truncateIvk_val (digest : Digest) :
    (truncateIvk digest).val = littleEndianValue digest.val 0 32 % 2^251 := by
  change ((Hash32.ofWireBytes32 digest.val digest.property).setWidth 251).toNat = _
  have bound : littleEndianValue digest.val 0 32 < 2^256 := littleEndianValue_in_range _ _ _
  rw [BitVec.toNat_setWidth, Hash32.ofWireBytes32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem crhIvk_refines (ak nk : Hash32) : crhIvk ak nk = Spec.crhIvk (wire ak) (wire nk) := by
  apply Fin.ext
  rw [crhIvk, truncateIvk_val, ivkDigest_refines]
  rfl

/-- The byte interface returns the full unkeyed digest unchanged. -/
theorem prfNfBytes_refines (nk rho : Digest) :
    prfNfBytes nk.val rho.val = some (Spec.prfNf nk rho).val := by
  simp only [prfNfBytes, Hash32.ofWireBytes, nk.property, rho.property, dite_true, bind, Option.bind,
    pure, prfNf_refines, wire_ofWireBytes32]

theorem crhIvkBytes_refines (ak nk : Digest) : crhIvkBytes ak.val nk.val = some (Spec.crhIvk ak nk) := by
  simp only [crhIvkBytes, Hash32.ofWireBytes, ak.property, nk.property, dite_true, bind, Option.bind,
    pure, crhIvk_refines, wire_ofWireBytes32]

theorem prfNfBytes_badWidth {nk rho : ByteArray} (bad : nk.size ≠ 32 ∨ rho.size ≠ 32) :
    prfNfBytes nk rho = none := by
  rcases bad with bad | bad
  · simp [prfNfBytes, Hash32.ofWireBytes, bad, bind, Option.bind]
  · simp [prfNfBytes, Hash32.ofWireBytes, bad, bind, Option.bind]; split <;> rfl

theorem crhIvkBytes_badWidth {ak nk : ByteArray} (bad : ak.size ≠ 32 ∨ nk.size ≠ 32) :
    crhIvkBytes ak nk = none := by
  rcases bad with bad | bad
  · simp [crhIvkBytes, Hash32.ofWireBytes, bad, bind, Option.bind]
  · simp [crhIvkBytes, Hash32.ofWireBytes, bad, bind, Option.bind]; split <;> rfl

theorem ivkWord_value (ivk : Ivk) : (ivkWord ivk).toNat = ivk.val := by
  rw [ivkWord, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans ivk.isLt (by decide))

/-- The canonical 32-byte little-endian scalar encoding, without reduction by
an unrelated field modulus. -/
theorem encodeIvk_value (ivk : Ivk) :
    (encodeIvk ivk).size = 32 ∧ littleEndianValue (encodeIvk ivk) 0 32 = ivk.val := by
  refine ⟨(ivkWord ivk).toWireBytes_size, ?_⟩
  unfold encodeIvk Hash32.toWireBytes Hash32.appendWireBytes
  rw [show (0 : Nat) = (ByteArray.emptyWithCapacity 32).size from rfl, appendLE_value, ivkWord_value]
  exact Nat.mod_eq_of_lt (Nat.lt_trans ivk.isLt (by decide))

/-- Exactly bits 0–250 are retained; bits 251–255 (the high five bits of
wire byte 31) are zero. The statement even covers out-of-range bit indices. -/
theorem ivkWord_truncate_bit (digest : Digest) (i : Nat) :
    (ivkWord (truncateIvk digest)).getLsbD i =
      (decide (i < 251) && (Hash32.ofWireBytes32 digest.val digest.property).getLsbD i) := by
  unfold ivkWord truncateIvk
  change (((Hash32.ofWireBytes32 digest.val digest.property).setWidth 251).setWidth 256).getLsbD i = _
  by_cases h : i < 251
  · simp [h, show i < 256 by omega]
  · simp [h]

theorem truncateIvk_zero : truncateIvk Blake2s256.zero = 0 := by decide

theorem encodeIvk_zero : encodeIvk 0 = Blake2s256.zero.val := rfl

end Zcash.Primitives.SaplingPRF
