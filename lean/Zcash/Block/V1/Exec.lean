module

public import Zcash.Block.Framing.Exec
public import Zcash.Block.V1.Spec
public import Zcash.Transaction.V1.Exec

@[expose] public section

namespace Zcash.Block.V1

open Zcash.Encoding.Fields

/-- Syntactic V1 minimum: four version bytes, two empty-vector counts, and
four lock-time bytes. This is not a minimum for consensus-admitted transactions. -/
def minimumTransactionBytes : Nat := 10

def decodePrefixWithBudget (budget : Nat) (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefixWithBudget minimumTransactionBytes budget Transaction.V1.decodePrefix cursor

def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefix minimumTransactionBytes Transaction.V1.decodePrefix cursor

def decodeExactWithBudget (budget : Nat) (cursor : Cursor) : Except Error View :=
  Framing.decodeExactWithBudget minimumTransactionBytes budget Transaction.V1.decodePrefix cursor

def decodeExact (cursor : Cursor) : Except Error View :=
  Framing.decodeExact minimumTransactionBytes Transaction.V1.decodePrefix cursor

/-- Encode one representable all-V1 block payload. There is no admission or
block-size policy in the value domain. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (Framing.append Transaction.V1.append ByteArray.empty value)
  else none

end Zcash.Block.V1
