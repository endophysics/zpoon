module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Pools.Sapling.WireV4.Exec
public import Zcash.Pools.Sprout.Groth16Wire.Exec
public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.JoinSplitAuthorization.Exec
public import Zcash.Transaction.Transparent.Wire.Exec
public import Zcash.Transaction.V4.Spec

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Pools
open Zcash.Transaction.JoinSplitAuthorization

def selectsV4 (version : VersionWord.Word) (groupId : UInt32) : Bool :=
  version.overwintered && decide (version.raw = 4) && decide (groupId = saplingV4GroupId)

def readBinding (present : Bool) (cursor : Cursor) : Except DecodeError (Option Span × Cursor) := do
  if present then
    let (signature, next) ← readBytes 64 cursor
    pure (some signature, next)
  else
    pure (none, cursor)

/-- Read the two ordered tails using independent presence conditions. -/
@[inline] def readTails (saplingPresent : Bool) (joinSplits : List α) (cursor : Cursor) :
    Except DecodeError (Option AuthorizationView × Option Span × Cursor) := do
  let (authorization, afterAuthorization) ← readAuthorizationOption joinSplits cursor
  let (bindingSig, next) ← readBinding saplingPresent afterAuthorization
  pure (authorization, bindingSig, next)

def appendBinding (out : ByteArray) : Option ByteArray → ByteArray
  | none => out
  | some signature => appendBytes out signature

private def fieldError : DecodeError → Error
  | .resourceRefused => .resourceRefused
  | error => .malformed error

/-- The body reader is called only after the actual envelope has selected V4. -/
def readBody (budget : Budget) (origin : Cursor) (version : VersionWord.Word) (groupId : UInt32)
    (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (inputs, afterInputs) ← readCounted 41 budget.inputs Transparent.Wire.readInput cursor
  let (outputs, afterOutputs) ← readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs
  let (lockTime, afterLock) ← Words.readUInt32 afterOutputs
  let (expiryHeight, afterExpiry) ← Words.readUInt32 afterLock
  let (saplingBalance, afterBalance) ← readI64 afterExpiry
  let (spends, afterSpends) ← readCounted 384 budget.spends Sapling.WireV4.Spend.read afterBalance
  let (saplingOutputs, afterSaplingOutputs) ←
    readCounted 948 budget.saplingOutputs Sapling.WireV4.Output.read afterSpends
  let (joinSplits, afterJoinSplits) ←
    readCounted 1698 budget.joinSplits Sprout.Groth16Wire.read afterSaplingOutputs
  let (authorization, bindingSig, next) ←
    readTails (!spends.isEmpty || !saplingOutputs.isEmpty) joinSplits afterJoinSplits
  pure ({ cursor := origin, span := ⟨origin.position, next.position⟩,
          version, groupId, inputs, outputs, lockTime, expiryStart := afterLock.position, expiryHeight,
          balanceStart := afterExpiry.position, saplingBalance, spends, saplingOutputs,
          joinSplits, authorization, bindingSig }, next)

@[no_expose]
def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) : Except Error (View × Cursor) :=
  if selectsV4 version groupId then (readBody budget cursor version groupId afterEnvelope).mapError fieldError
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

/-- Append the ordered source values without converting public amounts or normalizing balance. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := Envelope.append out ⟨value.version, some value.groupId⟩
  let out := appendCounted out Transparent.Wire.appendInput value.inputs
  let out := appendCounted out Transparent.Wire.appendOutput value.outputs
  let out := Words.appendUInt32 out value.lockTime
  let out := Words.appendUInt32 out value.expiryHeight
  let out := appendI64 out value.saplingBalance
  let out := appendCounted out Sapling.WireV4.Spend.append value.spends
  let out := appendCounted out Sapling.WireV4.Output.append value.saplingOutputs
  let out := appendCounted out Sprout.Groth16Wire.append value.joinSplits
  let out := appendAuthorizationOption out value.authorization
  appendBinding out value.bindingSig

def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.V4
