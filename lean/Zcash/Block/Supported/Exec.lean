module

public import Zcash.Block.Framing.Exec
public import Zcash.Block.Supported.Spec
public import Zcash.Transaction.Supported.Exec

@[expose] public section

namespace Zcash.Block.Supported

open Zcash.Encoding.Fields

/-- V1 remains represented, so the common lower wire minimum is ten bytes. -/
def minimumTransactionBytes : Nat := 10

def decodePrefixWithBudget (budget : Nat) (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefixWithBudget minimumTransactionBytes budget Transaction.Supported.decodePrefix cursor

def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefix minimumTransactionBytes Transaction.Supported.decodePrefix cursor

def decodeExactWithBudget (budget : Nat) (cursor : Cursor) : Except Error View :=
  Framing.decodeExactWithBudget minimumTransactionBytes budget Transaction.Supported.decodePrefix cursor

def decodeExact (cursor : Cursor) : Except Error View :=
  Framing.decodeExact minimumTransactionBytes Transaction.Supported.decodePrefix cursor

/-- Encode one structurally representable mixed block.  This does not decide
network or height admission. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then
    some (Framing.append Transaction.Supported.append ByteArray.empty value)
  else none

end Zcash.Block.Supported
