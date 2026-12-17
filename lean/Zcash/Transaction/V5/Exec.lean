module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Pools.Orchard.WireV5.Exec
public import Zcash.Pools.Sapling.WireV5.Exec
public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.Transparent.Wire.Exec
public import Zcash.Transaction.V5.Spec

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools

def selectsV5 (version : VersionWord.Word) (groupId : UInt32) : Bool :=
  version.overwintered && decide (version.raw = 5) && decide (groupId = nu5GroupId)

def fieldError : DecodeError → Error
  | .resourceRefused => .resourceRefused
  | error => .malformed error

/-- The envelope has already selected the V5 body; offsets are in the original backing array. -/
def readBody (budget : Budget) (origin : Cursor) (version : VersionWord.Word) (groupId : UInt32)
    (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (branchId, afterBranch) ← Words.readUInt32 cursor
  let (lockTime, afterLock) ← Words.readUInt32 afterBranch
  let (expiryHeight, afterExpiry) ← Words.readUInt32 afterLock
  let (inputs, afterInputs) ← readCounted 41 budget.inputs Transparent.Wire.readInput afterExpiry
  let (outputs, afterOutputs) ← readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs
  let (sapling, afterSapling) ← Sapling.WireV5.read budget.spends budget.saplingOutputs afterOutputs
  let (orchard, next) ← Orchard.WireV5.read budget.actions budget.orchardProofBytes afterSapling
  let view : View :=
    { cursor := origin
      span := ⟨origin.position, next.position⟩
      version := version
      groupId := groupId
      branchId := branchId
      lockTime := lockTime
      expiryHeight := expiryHeight
      inputs := inputs
      outputs := outputs
      sapling := sapling
      orchard := orchard }
  pure (view, next)

def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) : Except Error (View × Cursor) :=
  if selectsV5 version groupId then (readBody budget cursor version groupId afterEnvelope).mapError fieldError
  else .error (.unsupported ⟨version, some groupId⟩)

def decodePrefixWithBudget (budget : Budget) (cursor : Cursor) : Except Error (View × Cursor) := do
  let (envelope, afterEnvelope) ← (Envelope.read cursor).mapError Error.envelope
  match envelope.value.groupId with
  | none => throw (.unsupported envelope.value)
  | some groupId => decodeSelected budget cursor envelope.value.version groupId afterEnvelope

def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  decodePrefixWithBudget (Budget.forCursor cursor) cursor

def decodeExactWithBudget (budget : Budget) (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefixWithBudget budget cursor
  if next.position = cursor.limit then pure view else throw (.malformed .trailingBytes)

def decodeExact (cursor : Cursor) : Except Error View :=
  decodeExactWithBudget (Budget.forCursor cursor) cursor

/-- Preserve the actual branch word and all authorization bytes; no normalization. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := Envelope.append out ⟨value.version, some value.groupId⟩
  let out := Words.appendUInt32 out value.branchId
  let out := Words.appendUInt32 out value.lockTime
  let out := Words.appendUInt32 out value.expiryHeight
  let out := appendCounted out Transparent.Wire.appendInput value.inputs
  let out := appendCounted out Transparent.Wire.appendOutput value.outputs
  let out := Sapling.WireV5.append out value.sapling
  Orchard.WireV5.append out value.orchard

def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.V5
