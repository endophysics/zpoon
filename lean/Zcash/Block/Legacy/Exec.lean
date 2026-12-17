module

public import Zcash.Block.Framing.Exec
public import Zcash.Block.Legacy.Spec
public import Zcash.Transaction.Legacy.Exec

@[expose] public section

namespace Zcash.Block.Legacy

open Zcash.Encoding.Fields

/-- The union still includes the ten-byte minimal V1 representation. -/
def minimumTransactionBytes : Nat := 10

def decodePrefixWithBudget (budget : Nat) (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefixWithBudget minimumTransactionBytes budget Transaction.Legacy.decodePrefix cursor

def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  Framing.decodePrefix minimumTransactionBytes Transaction.Legacy.decodePrefix cursor

def decodeExactWithBudget (budget : Nat) (cursor : Cursor) : Except Error View :=
  Framing.decodeExactWithBudget minimumTransactionBytes budget Transaction.Legacy.decodePrefix cursor

def decodeExact (cursor : Cursor) : Except Error View :=
  Framing.decodeExact minimumTransactionBytes Transaction.Legacy.decodePrefix cursor

/-- Encode one representable mixed legacy block payload. There is no admission or
block-size policy in the value domain. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (Framing.append Transaction.Legacy.append ByteArray.empty value)
  else none

end Zcash.Block.Legacy
