module

public import Zcash.Transaction.V7.Shielded.ProjectionSpec
public import Zcash.Transaction.V7.Shielded.Exec
public import Zcash.Transaction.V7.Envelope.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

inductive Error where
  | envelope (error : Envelope.Error)
  | missingCounterpart (typeId : Nat)
  | payload (typeId : Nat) (error : BodyError)
  deriving DecidableEq, Repr

def select {α} (v : Envelope.View) (t : Nat)
    (read : Cursor → Cursor → Except BodyError α) : Except Error (Option (Owned α)) := do
  let j := v.join t
  if j.variant = some 0 then
    match j.effect, j.auth with
    | some effect, some auth =>
      let o : Owner := ⟨v,effect,auth,j.delta⟩
      let body ← (read o.effectCursor o.authCursor).mapError (.payload t)
      return some ⟨o, body⟩
    | _, _ => .error (.missingCounterpart t)
  else .ok none

/-- Exact selected-payload projection, not a transaction validity decision. -/
def decodeWithBudget (b : Budget) (c : Cursor) : Except Error Projection := do
  let (v, _) ← (Envelope.decodeExactWithBudget b.outer c).mapError Error.envelope
  let s ← select v 2 (Sapling.decode b.items)
  let left := b.items - cost saplingCost s
  let o ← select v 3 (Protocol.decode .orchard left)
  let i ← select v 4 (Protocol.decode .ironwood (left - cost protocolCost o))
  return ⟨v, s, o, i⟩

end Zcash.Transaction.V7.Shielded
