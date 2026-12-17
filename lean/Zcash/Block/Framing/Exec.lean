module

public import Zcash.Block.Framing.Spec
public import Zcash.Header.Wire.Exec
public import Zcash.Encoding.Fields.CompositionExec

@[expose] public section

namespace Zcash.Block.Framing

open Zcash.Encoding.Fields
open Zcash.Header

def fieldError : DecodeError → Error ε
  | .resourceRefused => .resourceRefused
  | error => .malformed error

def elementError (reversed : List α) (error : ε) : Error ε :=
  .transaction reversed.length error

/-- Read one block payload prefix with a caller-supplied transaction count
budget. A feasible wire count is checked before traversing the transaction list. -/
def decodePrefixWithBudget (minimum budget : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) (cursor : Cursor) :
    Except (Error ε) (View α × Cursor) := do
  let (header, afterHeader) ← (Wire.decodePrefix cursor).mapError fieldError
  let (count, afterCount) ← (readCompactSize64 afterHeader).mapError fieldError
  let (transactions, next) ← readCountedBody minimum budget count readElement elementError
    fieldError afterCount
  pure (⟨cursor, ⟨cursor.position, next.position⟩, header,
    ⟨afterHeader.position, afterCount.position⟩, transactions⟩, next)

/-- Use a budget sufficient for every transaction list fitting this bounded view
when `minimum` is a proven positive element width. -/
def decodePrefix (minimum : Nat) (readElement : Cursor → Except ε (α × Cursor))
    (cursor : Cursor) : Except (Error ε) (View α × Cursor) :=
  decodePrefixWithBudget minimum (cursor.remaining / minimum) readElement cursor

def decodeExactWithBudget (minimum budget : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) (cursor : Cursor) : Except (Error ε) (View α) := do
  let (view, next) ← decodePrefixWithBudget minimum budget readElement cursor
  if next.position = cursor.limit then pure view else throw (.malformed .trailingBytes)

def decodeExact (minimum : Nat) (readElement : Cursor → Except ε (α × Cursor))
    (cursor : Cursor) : Except (Error ε) (View α) :=
  decodeExactWithBudget minimum (cursor.remaining / minimum) readElement cursor

/-- Accumulate header, canonical count, and transactions directly into the
output; checked encoders establish each element's representability first. -/
def append (appendElement : ByteArray → α → ByteArray) (out : ByteArray) (value : Value α) : ByteArray :=
  appendCounted (Wire.append out value.header) appendElement value.transactions

end Zcash.Block.Framing
