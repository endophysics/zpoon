import Zcash.Encoding.Fields.CompositionSpec
import Zcash.Encoding.Fields.Exec

namespace Zcash.Encoding.Fields

/-- Read an exact opaque source range without allocating a byte-array copy. -/
def readBytes (count : Nat) (cursor : Cursor) : Except DecodeError (Span × Cursor) := do
  let next ← consume count cursor
  pure ({ start := cursor.position, stop := next.position }, next)

/-- Read a canonical CompactSize-prefixed opaque source range without materializing it. -/
def readVarBytes (cursor : Cursor) : Except DecodeError (Span × Cursor) := do
  let (count, afterCount) ← readCompactSize64 cursor
  readBytes count afterCount

/-- Read raw transparent-output framing without monetary or standalone-parser checks. -/
def readRawOutput (cursor : Cursor) : Except DecodeError RawOutput := do
  let (value, afterValue) ← readI64 cursor
  let (script, next) ← readVarBytes afterValue
  pure { value, script, next }

/-- Append opaque values in their existing order without constructing intermediate lists. -/
def appendElements {α : Type} (appendElement : ByteArray → α → ByteArray)
    (out : ByteArray) : List α → ByteArray
  | [] => out
  | value :: values => appendElements appendElement (appendElement out value) values

/-- Append canonical CompactSize framing followed by opaque bytes. -/
def appendVarBytes (out bytes : ByteArray) : ByteArray :=
  (appendCompactSize64 out bytes.size).fastAppend bytes

/-- Checked canonical encoder for a CompactSize-prefixed opaque byte string. -/
def encodeVarBytes (out bytes : ByteArray) : Except DecodeError ByteArray :=
  if bytes.size ≤ maxCompactSize64 then .ok (appendVarBytes out bytes) else .error .outOfRange

/-- Append canonical count framing followed by values in their supplied order. -/
def appendCounted {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α) : ByteArray :=
  appendElements appendElement (appendCompactSize64 out values.length) values

/-- Checked canonical encoder for a counted sequence's full-u64 count field. -/
def encodeCounted {α : Type} (out : ByteArray)
    (appendElement : ByteArray → α → ByteArray) (values : List α) : Except DecodeError ByteArray :=
  if values.length ≤ maxCompactSize64 then .ok (appendCounted out appendElement values)
  else .error .outOfRange

/-- Tail-recursive counted reader after feasibility and budget checks have completed. -/
def readCountedLoop {α : Type} (count : Nat)
    (readElement : Cursor → Except DecodeError (α × Cursor))
    (cursor : Cursor) (reversed : List α) : Except DecodeError (List α × Cursor) :=
  match count with
  | 0 => .ok (reversed.reverse, cursor)
  | count + 1 =>
      match readElement cursor with
      | .error error => .error error
      | .ok (value, next) => readCountedLoop count readElement next (value :: reversed)

/-- Read a canonical count and its ordered elements.

`minimum` is a positive lower bound on an element's serialized width and `budget` is
an explicit operational maximum number of elements. The count is structurally checked
against the bounded cursor before this function allocates or traverses an element list. -/
def readCounted {α : Type} (minimum budget : Nat)
    (readElement : Cursor → Except DecodeError (α × Cursor))
    (cursor : Cursor) : Except DecodeError (List α × Cursor) := do
  let (count, afterCount) ← readCompactSize64 cursor
  if minimum = 0 then
    .error .resourceRefused
  else if count * minimum ≤ afterCount.remaining then
    if count ≤ budget then
      readCountedLoop count readElement afterCount []
    else
      .error .resourceRefused
  else
    .error .truncated

/-- Append one valid opaque source span with a direct source-to-destination copy. -/
def appendOpaque (out : ByteArray) (span : Span) (bytes : ByteArray) : ByteArray :=
  bytes.copySlice span.start out out.size span.length false

end Zcash.Encoding.Fields
