module

public import Zcash.Pools.Orchard.WireV5.Exec
public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.V5.Exec
public import Zcash.Transaction.V6.Spec

@[expose] public section

namespace Zcash.Transaction.V6

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools

def selectsV6 (version : VersionWord.Word) (groupId : UInt32) : Bool :=
  version.overwintered && decide (version.raw = 6) && decide (groupId = nu6GroupId)

def fieldError : DecodeError → Error
  | .resourceRefused => .resourceRefused
  | error => .malformed error

/-- Read the shared physical front with its actual V6 envelope, then the
separate Ironwood component. -/
def readBody (budget : Budget) (origin : Cursor) (version : VersionWord.Word) (groupId : UInt32)
    (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (common, afterOrchard) ← V5.readBody budget.common origin version groupId cursor
  let (ironwood, next) ← Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes afterOrchard
  let view : View := { common, ironwood, stop := next.position }
  pure (view, next)

def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) : Except Error (View × Cursor) :=
  if selectsV6 version groupId then (readBody budget cursor version groupId afterEnvelope).mapError fieldError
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

/-- Append the actual V6 envelope/common front and then Ironwood. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  Orchard.WireV5.append (V5.append out value.common) value.ironwood

def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.V6
