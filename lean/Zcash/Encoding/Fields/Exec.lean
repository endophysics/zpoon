import Zcash.Accounting.Arithmetic
import Zcash.Encoding.Fields.Spec

namespace Zcash.Encoding.Fields

open Zcash.Accounting

/-- The executable signed i64 interpretation of a decoded unsigned 64-bit word. -/
def signedI64FromWord (word : Nat) : Int :=
  if word < 9_223_372_036_854_775_808 then
    Int.ofNat word
  else
    Int.ofNat word - 18_446_744_073_709_551_616

/-- Read a little-endian natural number after the caller established a valid range. -/
def readLEUnchecked : (width : Nat) → Cursor → Except DecodeError (Nat × Cursor)
  | 0, cursor => .ok (0, cursor)
  | width + 1, cursor =>
      match byteAt cursor.bytes cursor.position with
      | none => .error .truncated
      | some byte =>
          match readLEUnchecked width { cursor with position := cursor.position + 1 } with
          | .ok (tail, next) => .ok (byte.toNat + 256 * tail, next)
          | .error error => .error error

/-- Read exactly `width` little-endian bytes without allocating an intermediate slice. -/
def readLE (width : Nat) (cursor : Cursor) : Except DecodeError (Nat × Cursor) :=
  if _ : cursor.Valid then
    if width ≤ cursor.remaining then
      readLEUnchecked width cursor
    else
      .error .truncated
  else
    .error .invalidCursor

/-- Read a signed two's-complement little-endian i64. -/
def readI64 (cursor : Cursor) : Except DecodeError (Int × Cursor) := do
  let (word, next) ← readLE 8 cursor
  pure (signedI64FromWord word, next)

/-- Read an eight-byte monetary field and apply its signedness-dependent Zcash bound. -/
def readAmount (signed : Bool) (cursor : Cursor) : Except DecodeError (Int × Cursor) := do
  let (value, next) ← readI64 cursor
  match checkedAmount signed value with
  | some checked => pure (checked, next)
  | none => throw .outOfRange

/-- Read canonical CompactSize with Zebra's full `u64` range. -/
def readCompactSize64 (cursor : Cursor) : Except DecodeError (Nat × Cursor) := do
  let (tag, afterTag) ← readLE 1 cursor
  if tag ≤ 252 then
    pure (tag, afterTag)
  else if tag = 253 then
    let (value, next) ← readLE 2 afterTag
    if 253 ≤ value then
      if value ≤ 65_535 then
        pure (value, next)
      else
        throw .outOfRange
    else
      throw .nonCanonical
  else if tag = 254 then
    let (value, next) ← readLE 4 afterTag
    if 65_536 ≤ value then
      if value ≤ 4_294_967_295 then
        pure (value, next)
      else
        throw .outOfRange
    else
      throw .nonCanonical
  else if tag = 255 then
    let (value, next) ← readLE 8 afterTag
    if 4_294_967_296 ≤ value then
      if value ≤ maxCompactSize64 then
        pure (value, next)
      else
        throw .outOfRange
    else
      throw .nonCanonical
  else
    throw .nonCanonical

/-- Read canonical CompactSize under Zebra's standalone message-size limit. -/
def readCompactSize (cursor : Cursor) : Except DecodeError (Nat × Cursor) := do
  let (value, next) ← readCompactSize64 cursor
  if value ≤ maxCompactSizeMessage then
    pure (value, next)
  else
    throw .outOfRange

/-- Advance over opaque bytes without materializing a byte-array slice. -/
def consume (count : Nat) (cursor : Cursor) : Except DecodeError Cursor :=
  if _ : cursor.Valid then
    if count ≤ cursor.remaining then
      .ok { cursor with position := cursor.position + count }
    else
      .error .truncated
  else
    .error .invalidCursor

/-- Decode a standalone Zebra transparent output, retaining the lock script as an exact source view. -/
def readOutput (cursor : Cursor) : Except DecodeError Output := do
  let (value, afterValue) ← readAmount false cursor
  let (scriptLength, afterLength) ← readCompactSize afterValue
  if scriptLength ≤ maxScriptLength then
    let next ← consume scriptLength afterLength
    pure {
      value
      scriptOffset := afterLength.position
      scriptLength
      next
    }
  else
    throw .outOfRange

end Zcash.Encoding.Fields
