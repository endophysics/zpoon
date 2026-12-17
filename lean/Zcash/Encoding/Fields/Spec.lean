module

public import Zcash.Accounting.Amount

@[expose] public section

namespace Zcash.Encoding.Fields

open Zcash.Accounting

/-- A view into immutable wire bytes. `limit` permits bounded prefix parsing without copying. -/
structure Cursor where
  bytes : ByteArray
  position : Nat
  limit : Nat
deriving DecidableEq

/-- A cursor is usable exactly when its view lies within its backing bytes. -/
def Cursor.Valid (cursor : Cursor) : Prop :=
  cursor.position ≤ cursor.limit ∧ cursor.limit ≤ cursor.bytes.size

instance (cursor : Cursor) : Decidable cursor.Valid :=
  inferInstanceAs (Decidable (cursor.position ≤ cursor.limit ∧ cursor.limit ≤ cursor.bytes.size))

/-- Bytes remaining in a valid cursor view. -/
def Cursor.remaining (cursor : Cursor) : Nat :=
  cursor.limit - cursor.position

/-- The endpoint obtained by consuming `width` bytes from a cursor. -/
def Cursor.advance (cursor : Cursor) (width : Nat) : Cursor :=
  { cursor with position := cursor.position + width }

/-- A cursor transition consumes exactly `width` bytes in the same bounded view. -/
def Cursor.Consumes (cursor next : Cursor) (width : Nat) : Prop :=
  cursor.Valid ∧ next = cursor.advance width ∧ next.position ≤ cursor.limit

/-- The unsigned domain representable in exactly `width` bytes. -/
def LEValueInRange (width value : Nat) : Prop :=
  value < 256 ^ width

/-- The minimum representable signed 64-bit value. -/
def minI64 : Int := -9_223_372_036_854_775_808

/-- The maximum representable signed 64-bit value. -/
def maxI64 : Int := 9_223_372_036_854_775_807

/-- The signed domain represented by an i64 wire word. -/
def I64InRange (value : Int) : Prop :=
  minI64 ≤ value ∧ value ≤ maxI64

instance (value : Int) : Decidable (I64InRange value) :=
  inferInstanceAs (Decidable (minI64 ≤ value ∧ value ≤ maxI64))

/-- Wire-decoding failures. -/
inductive DecodeError where
  | truncated
  | nonCanonical
  | outOfRange
  | invalidCursor
  | trailingBytes
  | resourceRefused
deriving Repr, DecidableEq

/-- The byte at an offset, if the offset is inside the backing byte array. -/
def byteAt (bytes : ByteArray) (offset : Nat) : Option UInt8 :=
  bytes[offset]?

/-- The natural-number value of a byte, with zero only for an out-of-bounds semantic query. -/
def byteValue (bytes : ByteArray) (offset : Nat) : Nat :=
  match byteAt bytes offset with
  | some byte => byte.toNat
  | none => 0

/-- Mathematical little-endian value of `width` consecutive bytes.

The definition is intentionally independent of cursor movement. Its out-of-bounds
case is irrelevant to successful decoders, which prove the complete requested range
lies in the source bytes. -/
def littleEndianValue (bytes : ByteArray) (offset : Nat) : Nat → Nat
  | 0 => 0
  | width + 1 => byteValue bytes offset + 256 * littleEndianValue bytes (offset + 1) width

@[simp] theorem littleEndianValue_zero (bytes : ByteArray) (offset : Nat) :
    littleEndianValue bytes offset 0 = 0 := rfl

@[simp] theorem littleEndianValue_succ (bytes : ByteArray) (offset width : Nat) :
    littleEndianValue bytes offset (width + 1) =
      byteValue bytes offset + 256 * littleEndianValue bytes (offset + 1) width := rfl

/-- Independent meaning of an unsigned little-endian field in a bounded cursor view. -/
def LESpec (width : Nat) (cursor : Cursor) (value : Nat) (next : Cursor) : Prop :=
  cursor.Consumes next width ∧ value = littleEndianValue cursor.bytes cursor.position width

/-- The largest integer carried by the full-width CompactSize encoding. -/
def maxCompactSize64 : Nat := 18_446_744_073_709_551_615

/-- Zebra's standalone message-length CompactSize cap. -/
def maxCompactSizeMessage : Nat := 2_097_152

/-- Zebra's standalone opaque-script byte cap. -/
def maxScriptLength : Nat := 2_097_147

/-- The uniquely minimal CompactSize width for a full-u64 value. -/
def compactSizeWidth (value : Nat) : Nat :=
  if value ≤ 252 then 1
  else if value ≤ 65_535 then 3
  else if value ≤ 4_294_967_295 then 5
  else 9

/-- The exact canonical full-u64 CompactSize representation at a source offset.

Besides identifying the discriminant and little-endian payload, this records the
minimal-width range and the fact that all represented bytes are present. -/
def CanonicalCompactSize64 (bytes : ByteArray) (offset value width : Nat) : Prop :=
  width = compactSizeWidth value ∧
  offset + width ≤ bytes.size ∧
    match width with
    | 1 => value ≤ 252 ∧ littleEndianValue bytes offset 1 = value
    | 3 => 253 ≤ value ∧ value ≤ 65_535 ∧
      littleEndianValue bytes offset 1 = 253 ∧
      littleEndianValue bytes (offset + 1) 2 = value
    | 5 => 65_536 ≤ value ∧ value ≤ 4_294_967_295 ∧
      littleEndianValue bytes offset 1 = 254 ∧
      littleEndianValue bytes (offset + 1) 4 = value
    | 9 => 4_294_967_296 ≤ value ∧ value ≤ maxCompactSize64 ∧
      littleEndianValue bytes offset 1 = 255 ∧
      littleEndianValue bytes (offset + 1) 8 = value
    | _ => False

/-- Independent meaning of a canonical full-u64 CompactSize field in a bounded view. -/
def CompactSize64Spec (cursor : Cursor) (value : Nat) (next : Cursor) : Prop :=
  ∃ width, CanonicalCompactSize64 cursor.bytes cursor.position value width ∧
    cursor.Consumes next width

/-- Canonical CompactSize constrained by Zebra's standalone message limit. -/
def CanonicalCompactSizeMessage (bytes : ByteArray) (offset value width : Nat) : Prop :=
  CanonicalCompactSize64 bytes offset value width ∧ value ≤ maxCompactSizeMessage

/-- The two's-complement interpretation of a bounded unsigned 64-bit word. -/
def signedI64FromWord (word : Nat) : Int :=
  if word < 9_223_372_036_854_775_808 then
    Int.ofNat word
  else
    Int.ofNat word - 18_446_744_073_709_551_616

/-- The signed i64 value of eight little-endian source bytes. -/
def signedI64Value (bytes : ByteArray) (offset : Nat) : Int :=
  let word := littleEndianValue bytes offset 8
  if word < 9_223_372_036_854_775_808 then
    Int.ofNat word
  else
    Int.ofNat word - 18_446_744_073_709_551_616

/-- Independent meaning of a signed little-endian i64 field in a bounded view. -/
def I64Spec (cursor : Cursor) (value : Int) (next : Cursor) : Prop :=
  cursor.Consumes next 8 ∧ value = signedI64Value cursor.bytes cursor.position

/-- A transparent output is a raw source-slice view of its opaque lock script. -/
structure Output where
  value : Int
  scriptOffset : Nat
  scriptLength : Nat
  next : Cursor
deriving DecidableEq

/-- Declarative exact wire meaning of a decoded standalone transparent output. -/
def OutputWireSpec (cursor : Cursor) (output : Output) : Prop :=
  cursor.Valid ∧
  output.next.bytes = cursor.bytes ∧
  output.next.limit = cursor.limit ∧
  output.next.position ≤ cursor.limit ∧
  ValidAmount false output.value ∧
  output.value = signedI64Value cursor.bytes cursor.position ∧
  output.scriptLength ≤ maxScriptLength ∧
  (∃ lengthWidth,
    CanonicalCompactSizeMessage cursor.bytes (cursor.position + 8) output.scriptLength lengthWidth ∧
    output.scriptOffset = cursor.position + 8 + lengthWidth ∧
    output.next.position = output.scriptOffset + output.scriptLength)

end Zcash.Encoding.Fields
