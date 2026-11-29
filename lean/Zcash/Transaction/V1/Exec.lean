import Zcash.Encoding.Fields.CompositionExec
import Zcash.Transaction.V1.Spec
import Zcash.Transaction.VersionWord.Exec

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields

/-- Executable selector matching the version-word package's exact V1 selector. -/
def selectsV1 (word : VersionWord.Word) : Bool :=
  VersionWord.selectsV1 word

/-- Translate reusable field failures into the public V1 outcome space. -/
def liftFieldError {α : Type} : Except DecodeError α → Except Error α
  | .ok value => .ok value
  | .error .resourceRefused => .error .resourceRefused
  | .error error => .error (.malformed error)

/-- Read an unsigned four-byte field without truncating it to a host integer. -/
def readUInt32 (cursor : Cursor) : Except DecodeError (UInt32 × Cursor) := do
  let (value, next) ← readLE 4 cursor
  pure (UInt32.ofNat value, next)

/-- Read the raw little-endian 32-byte transaction identity directly to `Hash32`. -/
def readHash32 (cursor : Cursor) : Except DecodeError (Hash32 × Cursor) := do
  let (value, next) ← readLE 32 cursor
  pure (BitVec.ofNat 256 value, next)

/-- Read one raw V1 input, keeping its script as a source span. -/
def readInput (cursor : Cursor) : Except DecodeError (InputView × Cursor) := do
  let (hash, afterHash) ← readHash32 cursor
  let (index, afterIndex) ← readUInt32 afterHash
  let (scriptSig, afterScript) ← readVarBytes afterIndex
  let (sequence, next) ← readUInt32 afterScript
  pure ({ previousOutput := { hash, index }, scriptSig, sequence }, next)

/-- Read one raw V1 output using the reusable raw framing reader, never the
monetary- or standalone-script-checked output wrapper. -/
def readOutput (cursor : Cursor) : Except DecodeError (OutputView × Cursor) := do
  let output ← readRawOutput cursor
  pure ({ value := output.value, scriptPubKey := output.script }, output.next)

/-- Decode one V1 transaction prefix under an explicit operational count budget.
The counted readers establish feasible byte minima before allocating or traversing
an untrusted vector count. -/
def decodePrefixWithBudget (budget : Budget) (cursor : Cursor) : Except Error (View × Cursor) := do
  let (version, afterVersion) ← liftFieldError (VersionWord.read cursor)
  if !selectsV1 version then
    throw (.unsupportedVersion version)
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

/-- Append one unsigned four-byte wire word. -/
def appendUInt32 (out : ByteArray) (value : UInt32) : ByteArray :=
  appendLE out 4 value.toNat

/-- Append one V1 input into an existing wire accumulator. -/
def appendInput (out : ByteArray) (input : Input) : ByteArray :=
  let out := Hash32.appendWireBytes out input.previousOutput.hash
  let out := appendUInt32 out input.previousOutput.index
  let out := appendVarBytes out input.scriptSig
  appendUInt32 out input.sequence

/-- Append one raw V1 output into an existing wire accumulator. -/
def appendOutput (out : ByteArray) (output : Output) : ByteArray :=
  let out := appendI64 out output.value
  appendVarBytes out output.scriptPubKey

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
