module

public import Zcash.Primitives.RedPallas.Exec
public import Zcash.Validation.Historical.ActionAuthorizationSpec

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Types Zcash.Encoding.Fields ActionAuthorization
open Zcash.Primitives.RedPallas (Role verify)

inductive Failure where
  | spend (ordinal : Nat)
  | binding
  deriving Repr, DecidableEq

def Failure.role : Failure → Role
  | .spend _ => .spendAuth
  | .binding => .binding

/-- The order and site of the first invalid signature are retained. The
executable traversal does not allocate a separate signature inventory. -/
@[specialize]
private def verifySpends {α : Type} (message : ByteArray) (ordinal : Nat → α → Nat)
    (key : α → Hash32) (signature : α → ByteArray) : Nat → List α → Except Failure Unit
  | _, [] => .ok ()
  | i, action :: actions =>
    if verify .spendAuth (key action).toWireBytes message (signature action) then
      verifySpends message ordinal key signature (i + 1) actions
    else
      .error (.spend (ordinal i action))

private def verifyBinding (key : Hash32) (message signature : ByteArray) : Except Failure Unit :=
  if verify .binding key.toWireBytes message signature then .ok () else .error .binding

/-- Check locally constructed inputs, without materializing
SDK-only fields, proof bytes or circuit instances a second time. -/
@[no_expose]
def verifyPlan (source : Occurrence) (plan : Plan) : Except Failure Unit := do
  verifySpends plan.message.val (fun i _ => i) (·.inputs.rk.representation)
    (fun use : ActionUse => use.signature.extract source.transaction.bytes) 0 plan.actions
  verifyBinding plan.bindingKey.representation plan.message.val source.bindingSignature

end Zcash.Validation.Historical.RedPallas
