module

public import Zcash.Transaction.V7.Transparent.ProjectionSpec
public import Zcash.Transaction.V7.Transparent.Exec
public import Zcash.Transaction.V7.Envelope.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields

inductive Error where
  | envelope (error : Envelope.Error)
  | missingEffect
  | payload (error : BodyError)
  deriving DecidableEq, Repr

def select (cap : Nat) (v : Envelope.View) : Except Error Selection := do
  let j := v.join 0
  match j.variant with
  | none => .ok .absent
  | some k =>
    if k = 0 then
      match j.effect with
      | none => .error .missingEffect
      | some effect =>
        let owner : Owner := ⟨v, effect, j.auth, j.delta⟩
        let body ← (decode cap owner.effectCursor owner.authCursor).mapError Error.payload
        return .projected ⟨owner, body⟩
    else .ok (.opaque k)

/-- The executable surface cannot inject a different envelope, count, delta or payload cursor. -/
def decodeWithBudget (b : Budget) (c : Cursor) : Except Error Projection := do
  let (v, _) ← (Envelope.decodeExactWithBudget b.outer c).mapError Error.envelope
  let x ← select b.items v
  return ⟨v, x⟩

end Zcash.Transaction.V7.Transparent
