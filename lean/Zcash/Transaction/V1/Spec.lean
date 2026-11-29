import Zcash.Encoding.Fields.CompositionSpec
import Zcash.Transaction.VersionWord.Spec
import Zcash.Types

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields

/-- A V1 transparent input after opaque script materialization. -/
structure Input where
  previousOutput : OutPoint
  scriptSig : ByteArray
  sequence : UInt32
deriving DecidableEq

/-- A V1 transparent output after opaque script materialization. -/
structure Output where
  value : Int
  scriptPubKey : ByteArray
deriving DecidableEq

/-- The complete value-level V1 transaction representation. -/
structure Value where
  version : VersionWord.Word
  inputs : List Input
  outputs : List Output
  lockTime : UInt32
deriving DecidableEq

/-- An input whose script remains an exact range of the source bytes. -/
structure InputView where
  previousOutput : OutPoint
  scriptSig : Span
  sequence : UInt32
deriving DecidableEq

/-- An output whose script remains an exact range of the source bytes. -/
structure OutputView where
  value : Int
  scriptPubKey : Span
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
    inputs := view.inputs.map fun input =>
      { previousOutput := input.previousOutput
        scriptSig := input.scriptSig.extract view.bytes
        sequence := input.sequence }
    outputs := view.outputs.map fun output =>
      { value := output.value
        scriptPubKey := output.scriptPubKey.extract view.bytes }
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

/-- The raw four-byte unsigned field relation for a `UInt32`. The witness is
the direct little-endian integer, before construction of the bounded value. -/
def UInt32WireSpec (cursor : Cursor) (value : UInt32) (next : Cursor) : Prop :=
  ∃ raw, LESpec 4 cursor raw next ∧ value = UInt32.ofNat raw

/-- The raw 32-byte little-endian identity relation. The numeric witness avoids
any display-hex convention and preserves the direct wire representation. -/
def Hash32WireSpec (cursor : Cursor) (hash : Hash32) (next : Cursor) : Prop :=
  ∃ value, LESpec 32 cursor value next ∧ hash = BitVec.ofNat 256 value

/-- Independent ordered grammar for one transparent V1 input. -/
def InputWireSpec (cursor : Cursor) (input : InputView) (next : Cursor) : Prop :=
  ∃ afterHash afterIndex afterScript,
    Hash32WireSpec cursor input.previousOutput.hash afterHash ∧
    UInt32WireSpec afterHash input.previousOutput.index afterIndex ∧
    VarBytesSpec afterIndex input.scriptSig afterScript ∧
    UInt32WireSpec afterScript input.sequence next

/-- Independent ordered grammar for one transparent V1 output. This reuses the
raw framing relation, so negative signed-i64 values remain representable at
this layer. -/
def OutputWireSpec (cursor : Cursor) (output : OutputView) (next : Cursor) : Prop :=
  RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next }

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

/-- Signed values representable by the raw i64 field. -/
abbrev I64Representable (value : Int) : Prop :=
  I64InRange value

/-- Value-domain conditions for the checked public encoder. -/
def Value.WellFormed (value : Value) : Prop :=
  SelectsV1 value.version ∧
  value.inputs.length ≤ maxCompactSize64 ∧
  value.outputs.length ≤ maxCompactSize64 ∧
  (∀ input, input ∈ value.inputs → input.scriptSig.size ≤ maxCompactSize64) ∧
  (∀ output, output ∈ value.outputs →
    I64Representable output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64)

instance (value : Value) : Decidable value.WellFormed := by
  change Decidable (
    SelectsV1 value.version ∧
    value.inputs.length ≤ maxCompactSize64 ∧
    value.outputs.length ≤ maxCompactSize64 ∧
    (∀ input, input ∈ value.inputs → input.scriptSig.size ≤ maxCompactSize64) ∧
    (∀ output, output ∈ value.outputs →
      I64Representable output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64))
  infer_instance

end Zcash.Transaction.V1
