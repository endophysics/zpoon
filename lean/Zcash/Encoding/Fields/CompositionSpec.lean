module

public import Zcash.Encoding.Fields.Spec

@[expose] public section

namespace Zcash.Encoding.Fields

/-- A half-open range into immutable wire bytes. -/
structure Span where
  start : Nat
  stop : Nat
deriving DecidableEq

namespace Span

/-- Number of bytes in a half-open range. -/
def length (span : Span) : Nat :=
  span.stop - span.start

/-- Materialize this source range. Callers establish bounds separately. -/
def extract (span : Span) (bytes : ByteArray) : ByteArray :=
  bytes.extract span.start span.stop

/-- A range is ordered and lies in its backing byte array. -/
def ValidFor (span : Span) (bytes : ByteArray) : Prop :=
  span.start ≤ span.stop ∧ span.stop ≤ bytes.size

/-- A range lies inside another half-open range. -/
def Within (span outer : Span) : Prop :=
  outer.start ≤ span.start ∧ span.stop ≤ outer.stop

/-- The backing arrays agree at every coordinate in this half-open range.
Use `ValidFor` or a bounded source relation to establish that the range fits. -/
def Agrees (span : Span) (left right : ByteArray) : Prop :=
  ∀ i, span.start ≤ i → i < span.stop → byteAt left i = byteAt right i

end Span

/-- A replacement view at the same start, with room for the original endpoint
and the same bytes on the consumed interval. The original source relation
establishes that its interval is ordered and in bounds. -/
structure Cursor.Replacement (cursor next replacement : Cursor) : Prop where
  valid : replacement.Valid
  start_eq : replacement.position = cursor.position
  fits : next.position ≤ replacement.limit
  agrees : (⟨cursor.position, next.position⟩ : Span).Agrees cursor.bytes replacement.bytes

/-- Exact meaning of a fixed-length opaque read. -/
def BytesSpec (count : Nat) (cursor : Cursor) (span : Span) (next : Cursor) : Prop :=
  cursor.Consumes next count ∧
  span.start = cursor.position ∧
  span.stop = next.position

/-- Exact meaning of a canonical CompactSize-prefixed opaque read. -/
def VarBytesSpec (cursor : Cursor) (span : Span) (next : Cursor) : Prop :=
  ∃ count afterCount,
    CompactSize64Spec cursor count afterCount ∧
    BytesSpec count afterCount span next

/-- A raw transparent-output field, retaining its opaque script as a source span.

This is a representation codec: the signed value is not subjected to a monetary
or standalone-parser policy bound. -/
structure RawOutput where
  value : Int
  script : Span
  next : Cursor
deriving DecidableEq

/-- Independent raw output framing: i64 value followed by opaque varbytes. -/
def RawOutputSpec (cursor : Cursor) (output : RawOutput) : Prop :=
  ∃ afterValue,
    I64Spec cursor output.value afterValue ∧
    VarBytesSpec afterValue output.script output.next

/-- An element relation advances at least this many bytes while preserving one cursor view. -/
def Cursor.AdvancesAtLeast (cursor next : Cursor) (width : Nat) : Prop :=
  cursor.Valid ∧
  next.bytes = cursor.bytes ∧
  next.limit = cursor.limit ∧
  cursor.position + width ≤ next.position ∧
  next.position ≤ cursor.limit

/-- The minimum serialized width promised by a source element relation. -/
def ElementMinimum {α : Type} (width : Nat)
    (elementSpec : Cursor → α → Cursor → Prop) : Prop :=
  ∀ {cursor value next}, elementSpec cursor value next →
    cursor.AdvancesAtLeast next width

/-- An ordered sequence of exactly `count` element relations. -/
inductive Steps {α : Type} (elementSpec : Cursor → α → Cursor → Prop) :
    Nat → Cursor → List α → Cursor → Prop where
  | nil (cursor : Cursor) : Steps elementSpec 0 cursor [] cursor
  | cons {count : Nat} {cursor after next : Cursor} {value : α} {values : List α} :
      elementSpec cursor value after →
      Steps elementSpec count after values next →
      Steps elementSpec (count + 1) cursor (value :: values) next

/-- Independent grammar for a canonical count followed by that many ordered elements.

This source relation deliberately has no operational resource budget. -/
def CountedSpec {α : Type} (elementSpec : Cursor → α → Cursor → Prop)
    (cursor : Cursor) (values : List α) (next : Cursor) : Prop :=
  ∃ count afterCount,
    CompactSize64Spec cursor count afterCount ∧
    values.length = count ∧
    Steps elementSpec count afterCount values next

/-- A value appender adds exactly the value's canonical bytes after its supplied prefix. -/
def AppendElementSpec {α : Type} (appendElement : ByteArray → α → ByteArray)
    (encodeElement : α → ByteArray) : Prop :=
  ∀ out value, appendElement out value = out ++ encodeElement value

/-- Declarative result of appending an opaque source span to an output buffer. -/
def AppendOpaqueSpec (out : ByteArray) (span : Span) (bytes result : ByteArray) : Prop :=
  span.ValidFor bytes ∧ result = out ++ span.extract bytes

end Zcash.Encoding.Fields
