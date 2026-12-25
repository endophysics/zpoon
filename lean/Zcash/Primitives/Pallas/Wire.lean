module

public import Zcash.Primitives.Pallas.Representation
public import CompElliptic.Encodings.Pasta
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Primitives.Pallas

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Encoding.Fields

private theorem digit (width n i : Nat) (hi : i < (appendLE ByteArray.empty width n).size) :
    (appendLE ByteArray.empty width n)[i] = UInt8.ofNat (n / 256^i) := by
  induction width generalizing n i with
  | zero => simp [appendLE] at hi
  | succ w ih =>
    simp only [appendLE, appendLE_prefix (ByteArray.empty.push _)] at hi ⊢
    cases i with
    | zero =>
      rw [ByteArray.getElem_append_left (by simp), pow_zero, Nat.div_one]
      rfl
    | succ i =>
      rw [ByteArray.getElem_append_right (by simp)]
      have size : (ByteArray.empty.push (UInt8.ofNat n)).size = 1 := by simp
      simp only [size, Nat.succ_sub_one, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih _ _ _

private theorem octets (bits : Nat) (word : Fin (2^bits)) :
    (appendLE ByteArray.empty ((bits + 7) / 8) word.val).data =
      (CompElliptic.I2LEOSP bits word).toArray := by
  unfold CompElliptic.I2LEOSP
  rw [Vector.toArray_ofFn]
  apply Array.ext
  · simp [appendLE_size]
  intro i hi hj
  change (appendLE ByteArray.empty ((bits + 7) / 8) word.val)[i]'hi = _
  rw [digit, Array.getElem_ofFn]
  exact UInt8.ofNat_mod_size.symm

/-- Hash32 is a little-endian wire word. This theorem concerns all 32 bytes,
    not its big-endian display string or a congruence modulo a field. -/
theorem wire_eq (word : Hash32) :
    word.toWireBytes.data = (CompElliptic.I2LEOSP 256 word.toFin).toArray :=
  octets 256 word.toFin

theorem representation_value (p : Point) :
    p.representation.toNat = (toSW p).x.val + ((toSW p).y.val % 2) * 2^255 := by
  cases p with
  | identity => rfl
  | affine x y h nx ny =>
    rw [Nat.mul_comm]
    exact Point.representation_affine_value x y h nx ny

def encode (p : Point) : ByteArray := p.representation.toWireBytes

theorem encode_eq (p : Point) :
    (encode p).data = (CompElliptic.toBytes (toSW p)).toArray := by
  rw [encode, wire_eq, CompElliptic.toBytes]
  exact congrArg (fun n => (CompElliptic.I2LEOSP 256 n).toArray)
    (Fin.ext (representation_value p))

theorem imported_bytes (p : SW) :
    (encode (fromSW p)).data = (CompElliptic.toBytes p).toArray := by
  rw [encode_eq, toSW_fromSW]

def decodeField (bytes : ByteArray) : Option BaseField :=
  (Hash32.ofWireBytes bytes).bind decodeBase

theorem decodeField_iff (bytes : ByteArray) (x : BaseField) :
    decodeField bytes = some x ↔ bytes = (encodeBase x).toWireBytes := by
  constructor
  · intro h
    obtain ⟨word, hw, hx⟩ := Option.bind_eq_some_iff.mp h
    have eq : word = encodeBase x := BitVec.eq_of_toNat_eq
      (((decodeBase_eq_some_iff word x).mp hx).trans (encodeBase_value x).symm)
    rw [← eq]
    exact (Hash32.toWireBytes_ofWireBytes hw).symm
  · rintro rfl
    simp [decodeField]

end Zcash.Primitives.Pallas
