module

public import Zcash.Experimental.NU8.Block.WireSpec
public import Zcash.Block.Framing.Exec
public import Zcash.Transaction.Supported.Exec
public import Zcash.Transaction.V7.Envelope.Exec
public import Zcash.Transaction.V7.Envelope.Writer

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Wire

open Zcash.Encoding.Fields
open Zcash.Transaction

inductive TxError where
  | old (error : Zcash.Transaction.Supported.Error)
  | v7 (error : Zcash.Transaction.V7.Envelope.Error)
  deriving DecidableEq, Repr

abbrev Error := Zcash.Block.Framing.Error TxError

/-- The old selector runs unchanged; only its complete unsupported V7 pair is
handed to the V7 body reader. In particular unflagged aliases remain old. -/
def decodeTxPrefix (cursor : Cursor) : Except TxError (Tx × Cursor) :=
  match Supported.decodePrefix cursor with
  | .ok (v, n) => .ok (.old v, n)
  | .error (.unsupported envelope) =>
    if envelope.version.original = 0x80000007 ∧ envelope.groupId = some 0x8787a320 then
      (V7.Envelope.decodePrefix cursor).map (fun (v, n) => (.v7 v, n)) |>.mapError TxError.v7
    else .error (.old (.unsupported envelope))
  | .error error => .error (.old error)

def minimumTransactionBytes : Nat := 10

def decodePrefixWithBudget (countCap : Nat) (cursor : Cursor) : Except Error (View × Cursor) :=
  Zcash.Block.Framing.decodePrefixWithBudget minimumTransactionBytes countCap decodeTxPrefix cursor

def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  Zcash.Block.Framing.decodePrefix minimumTransactionBytes decodeTxPrefix cursor

def decodeExactWithBudget (countCap : Nat) (cursor : Cursor) : Except Error View :=
  Zcash.Block.Framing.decodeExactWithBudget minimumTransactionBytes countCap decodeTxPrefix cursor

def decodeExact (cursor : Cursor) : Except Error View :=
  Zcash.Block.Framing.decodeExact minimumTransactionBytes decodeTxPrefix cursor

def TxValue.valid : TxValue → Bool
  | .old v => decide v.WellFormed
  | .v7 v => V7.Envelope.validValue v

def appendTx (out : ByteArray) : TxValue → ByteArray
  | .old v => Supported.append out v
  | .v7 v => V7.Envelope.append out v

def encode (value : Value) : Option ByteArray :=
  if value.header.WellFormed ∧ value.transactions.length ≤ maxCompactSize64 ∧
      value.transactions.all TxValue.valid then
    some (Zcash.Block.Framing.append appendTx ByteArray.empty value)
  else none

end Zcash.Experimental.NU8.Block.Wire
