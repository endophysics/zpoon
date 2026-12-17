module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Sprout.Wire.Exec
public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.JoinSplitAuthorization.Exec
public import Zcash.Transaction.Transparent.Wire.Exec
public import Zcash.Transaction.V3.Spec
public import Zcash.Transaction.VersionWord.Exec

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- The executable V3 selector is the envelope selector on the retained source
word and group identifier. -/
def selectsV3 (version : VersionWord.Word) (groupId : UInt32) : Bool :=
  Envelope.selectsV3 version groupId

/-- Translate reusable body-field failures while preserving a local resource
refusal as distinct from malformed source bytes. -/
def liftFieldError {α : Type} : Except DecodeError α → Except Error α
  | .ok value => .ok value
  | .error .resourceRefused => .error .resourceRefused
  | .error error => .error (.malformed error)

/-- Decode an already complete, selected envelope's body.  `cursor` remains the
transaction origin, while `afterEnvelope` is the exact eight-byte handoff. -/
def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) : Except Error (View × Cursor) := do
  if !selectsV3 version groupId then
    throw (.unsupported { version, groupId := some groupId })
  let (inputs, afterInputs) ←
    liftFieldError (readCounted 41 budget.inputs Transparent.Wire.readInput afterEnvelope)
  let (outputs, afterOutputs) ←
    liftFieldError (readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs)
  let (lockTime, afterLockTime) ← liftFieldError (Words.readUInt32 afterOutputs)
  let (expiryHeight, afterExpiry) ← liftFieldError (Words.readUInt32 afterLockTime)
  let (joinSplits, afterJoinSplits) ←
    liftFieldError (readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterExpiry)
  let (authorization, next) ← liftFieldError (readAuthorizationOption joinSplits afterJoinSplits)
  let view : View :=
    { cursor
      span := { start := cursor.position, stop := next.position }
      version
      groupId
      inputs
      outputs
      lockTime
      expiryStart := afterLockTime.position
      expiryHeight
      joinSplits
      authorization }
  pure (view, next)

/-- Decode one V3 transaction prefix under explicit operational element budgets. -/
def decodePrefixWithBudget (budget : Budget) (cursor : Cursor) : Except Error (View × Cursor) := do
  let (envelope, afterEnvelope) ← (Envelope.read cursor).mapError Error.envelope
  match envelope.value.groupId with
  | none => throw (.unsupported envelope.value)
  | some groupId => decodeSelected budget cursor envelope.value.version groupId afterEnvelope

/-- Decode one V3 transaction prefix using only byte-derived traversal bounds. -/
def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  decodePrefixWithBudget (Budget.forCursor cursor) cursor

/-- Decode exactly one V3 transaction under explicit operational budgets. -/
def decodeExactWithBudget (budget : Budget) (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefixWithBudget budget cursor
  if next.position = cursor.limit then
    pure view
  else
    throw (.malformed .trailingBytes)

/-- Decode exactly one V3 transaction in its whole bounded cursor. -/
def decodeExact (cursor : Cursor) : Except Error View :=
  decodeExactWithBudget (Budget.forCursor cursor) cursor

/-- Append all V3 fields in their protocol order, retaining the actual source
word, group identifier, and expiry field supplied by the value. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := Envelope.append out { version := value.version, groupId := some value.groupId }
  let out := appendCounted out Transparent.Wire.appendInput value.inputs
  let out := appendCounted out Transparent.Wire.appendOutput value.outputs
  let out := Words.appendUInt32 out value.lockTime
  let out := Words.appendUInt32 out value.expiryHeight
  let out := appendCounted out Pools.Sprout.Wire.append value.joinSplits
  appendAuthorizationOption out value.authorization

/-- Canonically encode a representation-domain-valid V3 value. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.V3
