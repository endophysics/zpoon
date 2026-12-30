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
def verifySpends {α : Type} (message : α → ByteArray) (ordinal : Nat → α → Nat)
    (key : α → Hash32) (signature : α → ByteArray) : Nat → List α → Except Failure Unit
  | _, [] => .ok ()
  | i, action :: actions =>
    if verify .spendAuth (key action).toWireBytes (message action) (signature action) then
      verifySpends message ordinal key signature (i + 1) actions
    else
      .error (.spend (ordinal i action))

theorem verifySpends_ok {α : Type} {message : α → ByteArray} {ordinal : Nat → α → Nat}
    {key : α → Hash32} {signature : α → ByteArray} {i : Nat} {actions : List α}
    (ok : verifySpends message ordinal key signature i actions = .ok ()) :
    ∀ a ∈ actions, verify .spendAuth (key a).toWireBytes (message a) (signature a) = true := by
  induction actions generalizing i with
  | nil => simp
  | cons a rest ih =>
    unfold verifySpends at ok
    split at ok
    · rename_i valid
      intro x member
      rcases List.mem_cons.mp member with rfl | later
      · exact valid
      · exact ih ok x later
    · contradiction

def verifyBinding (key : Hash32) (message signature : ByteArray) : Except Failure Unit :=
  if verify .binding key.toWireBytes message signature then .ok () else .error .binding

theorem verifyBinding_ok {key message signature}
    (ok : verifyBinding key message signature = .ok ()) :
    verify .binding key.toWireBytes message signature = true := by
  unfold verifyBinding at ok
  split at ok
  · assumption
  · contradiction

/-- Check locally constructed inputs, without materializing
SDK-only fields, proof bytes or circuit instances a second time. -/
@[no_expose]
def verifyResolvedPlan (source : BundleSource) (plan : Plan) : Except Failure Unit := do
  verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
    (fun use : ActionUse => use.signature.extract source.transaction.bytes) 0 plan.actions
  verifyBinding plan.bindingKey.representation plan.message.val source.bindingSignature

@[no_expose]
def verifyPlan (source : Occurrence) (plan : Plan) : Except Failure Unit :=
  verifyResolvedPlan source.bundle plan

theorem verifyPlan_resolved (source : Occurrence) (plan : Plan) :
    verifyPlan source plan = verifyResolvedPlan source.bundle plan := by
  unfold verifyPlan
  rfl

theorem verifyResolvedPlan_ok {source plan} (ok : verifyResolvedPlan source plan = .ok ()) :
    (∀ a ∈ plan.actions, verify .spendAuth a.inputs.rk.representation.toWireBytes plan.message.val
      (a.signature.extract source.transaction.bytes) = true) ∧
    verify .binding plan.bindingKey.representation.toWireBytes plan.message.val source.bindingSignature = true := by
  unfold verifyResolvedPlan at ok
  cases h : verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract source.transaction.bytes) 0 plan.actions with
  | error e => simp [h, bind, Except.bind] at ok
  | ok x =>
    cases x
    simp only [h, bind, Except.bind] at ok
    exact ⟨verifySpends_ok h, verifyBinding_ok ok⟩

end Zcash.Validation.Historical.RedPallas
