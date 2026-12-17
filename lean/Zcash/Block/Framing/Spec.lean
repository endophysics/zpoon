module

public import Zcash.Header.Wire.Spec

@[expose] public section

namespace Zcash.Block.Framing

open Zcash.Encoding.Fields
open Zcash.Header

/-- One bounded block payload. The header and count are distinct wire fields;
transaction views retain their own original positions. -/
structure View (α : Type) where
  cursor : Cursor
  span : Span
  header : Wire.View
  countSpan : Span
  transactions : List α
  deriving DecidableEq

structure Value (α : Type) where
  header : Wire.Value
  transactions : List α
  deriving DecidableEq

def View.next (view : View α) : Cursor :=
  { view.cursor with position := view.span.stop }

def View.materialize (materialize : α → β) (view : View α) : Value β :=
  ⟨view.header.materialize, view.transactions.map materialize⟩

/-- An independent header followed by a canonical CompactSize count and exactly
that many ordered elements. A zero count is representable. No work budget or
admission condition appears in the grammar. -/
def WireSpec {α : Type} (elementSpec : Cursor → α → Cursor → Prop)
    (cursor : Cursor) (view : View α) (next : Cursor) : Prop :=
  view.cursor = cursor ∧ view.span.start = cursor.position ∧ view.span.stop = next.position ∧
    ∃ afterHeader, Wire.RawHeaderWireSpec cursor view.header afterHeader ∧
      CountedSpec elementSpec afterHeader view.transactions next ∧
      view.countSpan = ⟨afterHeader.position,
        afterHeader.position + compactSizeWidth view.transactions.length⟩

/-- Widen the type of the ordered elements without changing any framing fields. -/
def View.mapElements (embed : α → β) (view : View α) : View β :=
  ⟨view.cursor, view.span, view.header, view.countSpan, view.transactions.map embed⟩

def Value.mapElements (embed : α → β) (value : Value α) : Value β :=
  ⟨value.header, value.transactions.map embed⟩

/-- An indexed original span in an independently and exactly framed payload. -/
def Occurs {α : Type} (elementSpec : Cursor → α → Cursor → Prop)
    (spanOf : α → Span) (raw : ByteArray) (index : Nat) (span : Span) : Prop :=
  ∃ (view : View α) (item : α),
    WireSpec elementSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩ ∧
      view.transactions[index]? = some item ∧ spanOf item = span

/-- Reusable value-level encoder domain. Element representation (not admission)
is a choice of the caller, as is the independent element relation. -/
def Value.WellFormed (elementDomain : α → Prop) (value : Value α) : Prop :=
  value.header.WellFormed ∧ value.transactions.length ≤ maxCompactSize64 ∧
    ∀ tx ∈ value.transactions, elementDomain tx

/-- Ordered, adjacent, nonempty spans that partition one consumed interval. -/
inductive Covers : Nat → List Span → Nat → Prop where
  | nil (point : Nat) : Covers point [] point
  | cons {span : Span} {rest stop} :
      span.start < span.stop → Covers span.stop rest stop → Covers span.start (span :: rest) stop

/-- A lawful element view names exactly the range its source relation consumed. -/
def ElementSpan {α : Type} (elementSpec : Cursor → α → Cursor → Prop)
    (span : α → Span) : Prop :=
  ∀ {cursor value next}, elementSpec cursor value next →
    (span value).start = cursor.position ∧ (span value).stop = next.position

/-- Distinguish malformed bytes, unsupported element formats (reported by the
reader), and a local element-count budget refusal. -/
inductive Error (ε : Type) where
  | malformed (error : DecodeError)
  | transaction (index : Nat) (error : ε)
  | resourceRefused
  deriving DecidableEq, Repr

end Zcash.Block.Framing
