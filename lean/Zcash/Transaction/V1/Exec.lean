module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Transaction.Transparent.Wire.Exec
public import Zcash.Transaction.V1.Spec
public import Zcash.Transaction.VersionWord.Exec

@[expose] public section

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields hiding Output
open Zcash.Encoding.Words Zcash.Transaction.Transparent.Wire

/-- Executable selector matching the version-word package's exact V1 selector. -/
def selectsV1 (word : VersionWord.Word) : Bool :=
  VersionWord.selectsV1 word

/-- Translate reusable field failures into the public V1 outcome space. -/
def liftFieldError {α : Type} : Except DecodeError α → Except Error α
  | .ok value => .ok value
  | .error .resourceRefused => .error .resourceRefused
  | .error error => .error (.malformed error)

/-- Decode the transparent body after the caller has read and selected the V1 word.
The initial cursor is retained to bind the original four version bytes. -/
def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (afterVersion : Cursor) : Except Error (View × Cursor) := do
  let (inputs, afterInputs) ← liftFieldError (readCounted 41 budget.inputs readInput afterVersion)
  let (outputs, afterOutputs) ← liftFieldError (readCounted 9 budget.outputs readOutput afterInputs)
  let (lockTime, next) ← liftFieldError (readUInt32 afterOutputs)
  let view : View :=
    { cursor
      span := { start := cursor.position, stop := next.position }
      version
      inputs
      outputs
      lockTime }
  pure (view, next)

/-- Decode one V1 transaction prefix under an explicit operational count budget. -/
def decodePrefixWithBudget (budget : Budget) (cursor : Cursor) : Except Error (View × Cursor) := do
  let (version, afterVersion) ← liftFieldError (VersionWord.read cursor)
  if selectsV1 version then decodeSelected budget cursor version afterVersion
  else throw (.unsupportedVersion version)

/-- Decode one V1 transaction prefix with a resource budget derived solely from
its bounded source view and the positive element wire minima. -/
def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  decodePrefixWithBudget (Budget.forCursor cursor) cursor

/-- Decode exactly one V1 transaction in a bounded source view under an explicit budget. -/
def decodeExactWithBudget (budget : Budget) (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefixWithBudget budget cursor
  if next.position = cursor.limit then
    pure view
  else
    throw (.malformed .trailingBytes)

/-- Decode exactly one V1 transaction in its whole bounded source view. -/
def decodeExact (cursor : Cursor) : Except Error View :=
  decodeExactWithBudget (Budget.forCursor cursor) cursor

/-- Append a V1 value into the supplied accumulator. Callers establish the
field-domain premises before using this raw writer. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := VersionWord.append out value.version
  let out := appendCounted out appendInput value.inputs
  let out := appendCounted out appendOutput value.outputs
  appendUInt32 out value.lockTime

/-- Canonically encode a well-formed V1 value. Values outside a field's numeric
representation domain are refused rather than silently truncated. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.V1
