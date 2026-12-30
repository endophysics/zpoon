module

import all Zcash.Validation.Historical.RedPallas.PlanCheck
public import Zcash.Validation.Historical.RedPallas.PlanCheck
public import Zcash.Primitives.RedPallas
public import Zcash.Validation.Historical.Pallas.Plan

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Types Zcash.Encoding.Fields ActionAuthorization
open Zcash.Primitives.RedPallas (Valid verify verify_iff)

/-- This low-level check authenticates only the supplied bytes. Authorization
of an original bundle uses the readback of its selected, checked source plan. -/
@[no_expose]
def verifyInputs (inputs : Pallas.SdkInputs) : Except Failure Unit := do
  verifySpends (fun _ => inputs.sighash.val) (fun _ => Pallas.ActionCall.ordinal) (·.rk) (·.signature) 0 inputs.actions
  verifyBinding inputs.bindingKey inputs.sighash.val inputs.bindingSignature

theorem verifyPlan_eq (source : Occurrence) (plan : Plan) :
    verifyPlan source plan = verifyInputs (Pallas.readback source plan) := by
  have spends (i j : Nat) (uses : List ActionUse) :
      verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
        (fun use : ActionUse => use.signature.extract source.transaction.bytes) i uses =
      verifySpends (fun _ => plan.message.val) (fun _ => Pallas.ActionCall.ordinal) (·.rk) (·.signature) j
        ((uses.zipIdx i).map fun pair => Pallas.ActionCall.ofUse source.transaction.bytes pair.1 pair.2) := by
    induction uses generalizing i j with
    | nil => rfl
    | cons use rest ih =>
      simp only [List.zipIdx_cons, List.map_cons, verifySpends]
      rw [ih (i + 1) (j + 1)]
      rfl
  simp only [verifyPlan, verifyResolvedPlan, Occurrence.bundle, BundleSource.bindingSignature,
    Occurrence.bindingSignature, verifyInputs, Pallas.readback]
  rw [spends 0 0]

private theorem verifySpends_iff {α : Type} (message : α → ByteArray) (ordinal : Nat → α → Nat)
    (key : α → Hash32) (signature : α → ByteArray) (i : Nat) (actions : List α) :
    verifySpends message ordinal key signature i actions = .ok () ↔
      ∀ action ∈ actions, Valid .spendAuth (key action).toWireBytes (message action) (signature action) := by
  induction actions generalizing i with
  | nil => simp [verifySpends]
  | cons action actions ih =>
    by_cases valid : verify .spendAuth (key action).toWireBytes (message action) (signature action) = true
    · have accepted := (verify_iff _ _ _ _).mp valid
      simp [verifySpends, valid, accepted, ih]
    · have rejected := mt (verify_iff _ _ _ _).mpr valid
      simp [verifySpends, valid, rejected]

theorem verifyInputs_iff (inputs : Pallas.SdkInputs) : verifyInputs inputs = .ok () ↔
    (∀ action ∈ inputs.actions,
      Valid .spendAuth action.rk.toWireBytes inputs.sighash.val action.signature) ∧
    Valid .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature := by
  rw [← verifySpends_iff, ← verify_iff]
  cases eq : verifySpends (fun _ => inputs.sighash.val) (fun _ => Pallas.ActionCall.ordinal) (·.rk) (·.signature) 0 inputs.actions with
  | error failure => simp [verifyInputs, eq, bind, Except.bind]
  | ok value =>
    cases value
    cases sig : verify .binding inputs.bindingKey.toWireBytes inputs.sighash.val inputs.bindingSignature <;>
      simp [verifyInputs, verifyBinding, eq, sig, bind, Except.bind]

end Zcash.Validation.Historical.RedPallas
