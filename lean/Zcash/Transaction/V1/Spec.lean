module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Transaction.VersionWord.Spec
public import Zcash.Transaction.Transparent.Wire.Spec

@[expose] public section

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields hiding Output
open Zcash.Encoding.Words Zcash.Transaction.Transparent.Wire

/-- The complete value-level V1 transaction representation. -/
structure Value where
  version : VersionWord.Word
  inputs : List Input
  outputs : List Output
  lockTime : UInt32
deriving DecidableEq

/-- A decoded V1 transaction retains its original bounded source view and ranges.
The cursor is the start of the transaction; `span.stop` is its endpoint. -/
structure View where
  cursor : Cursor
  span : Span
  version : VersionWord.Word
  inputs : List InputView
  outputs : List OutputView
  lockTime : UInt32
deriving DecidableEq

namespace View

/-- The backing bytes of this source view. -/
def bytes (view : View) : ByteArray :=
  view.cursor.bytes

/-- The endpoint of this transaction in its original bounded view. -/
def next (view : View) : Cursor :=
  { view.cursor with position := view.span.stop }

/-- Materialize opaque scripts only at the caller's request. -/
def materialize (view : View) : Value :=
  { version := view.version
    inputs := view.inputs.map (InputView.materialize view.bytes)
    outputs := view.outputs.map (OutputView.materialize view.bytes)
    lockTime := view.lockTime }

end View

/-- A V1 body is selected only by the unflagged raw version-word one. -/
def SelectsV1 (word : VersionWord.Word) : Prop :=
  word.overwintered = false ∧ word.raw = 1

instance (word : VersionWord.Word) : Decidable (SelectsV1 word) :=
  inferInstanceAs (Decidable (word.overwintered = false ∧ word.raw = 1))

/-- A resource budget is operational only; it is not a transaction-consensus limit. -/
structure Budget where
  inputs : Nat
  outputs : Nat
deriving DecidableEq

/-- A budget sufficient for every V1 body that can fit in this bounded cursor.
It is derived only from positive wire minima, not a native or consensus cap. -/
def Budget.forCursor (cursor : Cursor) : Budget :=
  { inputs := cursor.remaining / 41
    outputs := cursor.remaining / 9 }

/-- V1 parse outcomes distinguish structural bytes, format support, and local resources. -/
inductive Error where
  | malformed (error : DecodeError)
  | unsupportedVersion (word : VersionWord.Word)
  | resourceRefused
deriving Repr, DecidableEq

/-- The independent complete V1 source-view grammar. The two `CountedSpec`
instances include canonical full-u64 CompactSize counts and exact ordered
element counts. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterVersion afterInputs afterOutputs,
    VersionWord.WireSpec cursor view.version afterVersion ∧
    SelectsV1 view.version ∧
    CountedSpec InputWireSpec afterVersion view.inputs afterInputs ∧
    CountedSpec OutputWireSpec afterInputs view.outputs afterOutputs ∧
    UInt32WireSpec afterOutputs view.lockTime next

/-- The independent complete V1 value grammar, connected to exact opaque
script ranges through a source view rather than through parser success. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

/-- A range lies entirely inside another exact source range. -/
def SpanWithin (outer inner : Span) : Prop :=
  outer.start ≤ inner.start ∧ inner.stop ≤ outer.stop

/-- Every opaque script range belongs to the decoded transaction range. -/
def View.ScriptSpansWithin (view : View) : Prop :=
  (∀ input, input ∈ view.inputs → SpanWithin view.span input.scriptSig) ∧
  ∀ output, output ∈ view.outputs → SpanWithin view.span output.scriptPubKey

/-- Value-domain conditions for the checked public encoder. -/
def Value.WellFormed (value : Value) : Prop :=
  SelectsV1 value.version ∧
  value.inputs.length ≤ maxCompactSize64 ∧
  value.outputs.length ≤ maxCompactSize64 ∧
  (∀ input, input ∈ value.inputs → input.scriptSig.size ≤ maxCompactSize64) ∧
  (∀ output, output ∈ value.outputs →
    I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64)

instance (value : Value) : Decidable value.WellFormed := by
  change Decidable (
    SelectsV1 value.version ∧
    value.inputs.length ≤ maxCompactSize64 ∧
    value.outputs.length ≤ maxCompactSize64 ∧
    (∀ input, input ∈ value.inputs → input.scriptSig.size ≤ maxCompactSize64) ∧
    (∀ output, output ∈ value.outputs →
      I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64))
  infer_instance

end Zcash.Transaction.V1
