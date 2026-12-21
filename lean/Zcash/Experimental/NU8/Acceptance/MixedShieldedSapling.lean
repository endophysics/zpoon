module

public import Zcash.Experimental.NU8.Acceptance.MixedShielded
public import Zcash.Experimental.NU8.Authorization.Shielded.SaplingCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Validation.Historical.SaplingAuthorization

/-- The native proof row is only a coordinate hint. The historical point
reader checks canonical encodings, field bounds, curve and small order. -/
def oldSpendCalls (raw : ByteArray) (message : Zcash.Primitives.Blake2b256.Digest)
    (anchor : Option Hash32) : Nat → List Zcash.Pools.Sapling.WireV5.Spend.View →
    List Zcash.Encoding.Fields.Span → List Zcash.Encoding.Fields.Span → List Receipt →
    Option (List SpendInputs × List Call × List Receipt)
  | _, [], [], [], rest => some ([], [], rest)
  | i, effect :: effects, proof :: proofs, sig :: sigs,
      receipt :: signature :: rest => do
    let .proof [row] _ := receipt.call.args | none
    let .ok input := spend Coordinates.group anchor effect (row.map (·.value)) | none
    let (tail, calls, remaining) ← oldSpendCalls raw message anchor (i + 1) effects proofs sigs rest
    let proofCall : Call := ⟨.spendProof i, .proof [input.val.instanceValues.map encodeBase] (proof.extract raw)⟩
    let signatureCall : Call := ⟨.spendSignature i, .signature input.val.rk.representation message (sig.extract raw)⟩
    if receipt.call ≠ proofCall ∨ signature.call ≠ signatureCall then none
    else some (input.val :: tail, proofCall :: signatureCall :: calls, remaining)
  | _, _, _, _, _ => none

theorem oldSpendCalls_source {raw message anchor i effects proofs sigs receipts inputs calls rest}
    (ok : oldSpendCalls raw message anchor i effects proofs sigs receipts = some (inputs,calls,rest)) :
    Rows (SpendSource Coordinates.group anchor) effects inputs := by
  induction effects generalizing i proofs sigs receipts inputs calls rest with
  | nil =>
    cases proofs <;> cases sigs <;> simp_all [oldSpendCalls, Rows.nil]
  | cons effect effects ih =>
    cases proofs with
    | nil => simp [oldSpendCalls] at ok
    | cons proof proofs =>
      cases sigs with
      | nil => simp [oldSpendCalls] at ok
      | cons sig sigs =>
        cases receipts with
        | nil => simp [oldSpendCalls] at ok
        | cons receipt receipts =>
          cases receipts with
          | nil => simp [oldSpendCalls] at ok
          | cons signature receipts =>
            cases hargs : receipt.call.args with
            | signature key msg bytes => simp [oldSpendCalls, hargs] at ok
            | proof rows bytes =>
              cases rows with
              | nil => simp [oldSpendCalls, hargs] at ok
              | cons first rows =>
                cases rows with
                | cons second rows => simp [oldSpendCalls, hargs] at ok
                | nil =>
                  cases hread : spend Coordinates.group anchor effect (first.map (·.value)) with
                  | error error => simp [oldSpendCalls, hargs, hread] at ok
                  | ok input =>
                    cases htail : oldSpendCalls raw message anchor (i+1) effects proofs sigs receipts with
                    | none => simp [oldSpendCalls, hargs, hread, htail] at ok
                    | some tuple =>
                      rcases tuple with ⟨tail, cs, remaining⟩
                      simp only [oldSpendCalls, hargs, hread, htail, bind, Option.bind] at ok
                      split at ok
                      · contradiction
                      · simp only [Option.some.injEq, Prod.mk.injEq] at ok
                        obtain ⟨rfl, _, _⟩ := ok
                        exact .cons input.property (ih htail)

def oldOutputCalls (raw : ByteArray) : Nat → List Zcash.Pools.Sapling.WireV5.Output.View →
    List Zcash.Encoding.Fields.Span → List Receipt → Option (List OutputInputs × List Call × List Receipt)
  | _, [], [], rest => some ([], [], rest)
  | i, effect :: effects, proof :: proofs, receipt :: rest => do
    let .proof [row] _ := receipt.call.args | none
    let .ok input := output Coordinates.group effect (row.map (·.value)) | none
    let (tail, calls, remaining) ← oldOutputCalls raw (i + 1) effects proofs rest
    let call : Call := ⟨.outputProof i, .proof [input.val.instanceValues.map encodeBase] (proof.extract raw)⟩
    if receipt.call ≠ call then none else some (input.val :: tail, call :: calls, remaining)
  | _, _, _, _ => none

theorem oldOutputCalls_source {raw i effects proofs receipts inputs calls rest}
    (ok : oldOutputCalls raw i effects proofs receipts = some (inputs,calls,rest)) :
    Rows (OutputSource Coordinates.group) effects inputs := by
  induction effects generalizing i proofs receipts inputs calls rest with
  | nil => cases proofs <;> simp_all [oldOutputCalls, Rows.nil]
  | cons effect effects ih =>
    cases proofs with
    | nil => simp [oldOutputCalls] at ok
    | cons proof proofs =>
      cases receipts with
      | nil => simp [oldOutputCalls] at ok
      | cons receipt receipts =>
        cases hargs : receipt.call.args with
        | signature key msg bytes => simp [oldOutputCalls, hargs] at ok
        | proof rows bytes =>
          cases rows with
          | nil => simp [oldOutputCalls, hargs] at ok
          | cons first rows =>
            cases rows with
            | cons second rows => simp [oldOutputCalls, hargs] at ok
            | nil =>
              cases hread : output Coordinates.group effect (first.map (·.value)) with
              | error error => simp [oldOutputCalls, hargs, hread] at ok
              | ok input =>
                cases htail : oldOutputCalls raw (i+1) effects proofs receipts with
                | none => simp [oldOutputCalls, hargs, hread, htail] at ok
                | some tuple =>
                  rcases tuple with ⟨tail, cs, remaining⟩
                  simp only [oldOutputCalls, hargs, hread, htail, bind, Option.bind] at ok
                  split at ok
                  · contradiction
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ok
                    obtain ⟨rfl, _, _⟩ := ok
                    exact .cons input.property (ih htail)

/-- This checks exact call arguments and recomputes the Sapling binding key;
accepted bits are checked independently, and need granular native meanings. -/
def checkOldSapling (r : OldRow) (derived : Hash32) (receipts : List Receipt) : Bool := Id.run do
  let source := componentOf r.view
  let some (balance, _) := source.balance | return false
  let some binding := source.bindingSig | return false
  let raw := r.view.bytes
  let some (spends, spendCalls, rest) := oldSpendCalls raw r.message (source.anchor.map Prod.fst)
    0 source.spends source.spendProofs source.spendAuthSigs receipts | return false
  let some (outputs, outputCalls, rest) := oldOutputCalls raw 0 source.outputs source.outputProofs rest | return false
  let key := Coordinates.group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance
  let bindingCall : Call := ⟨.binding, .signature key.representation r.message (binding.extract raw)⟩
  return decide (key.representation = derived ∧ rest.map Receipt.call = [bindingCall] ∧
    receipts.map Receipt.call = spendCalls ++ outputCalls ++ [bindingCall])

/-- Successful readback reconstructs both historical representation relations
and the actual binding fold directly from the original effects. -/
theorem checkOldSapling_source {r derived receipts}
    (checked : checkOldSapling r derived receipts = true) :
    ∃ balance span binding spends outputs,
      (componentOf r.view).balance = some (balance,span) ∧
      (componentOf r.view).bindingSig = some binding ∧
      Rows (SpendSource Coordinates.group ((componentOf r.view).anchor.map Prod.fst))
        (componentOf r.view).spends spends ∧
      Rows (OutputSource Coordinates.group) (componentOf r.view).outputs outputs ∧
      (Coordinates.group.bindingKey (spends.map (·.cv)) (outputs.map (·.cv)) balance).representation = derived := by
  cases balanceAt : (componentOf r.view).balance with
  | none => simp [checkOldSapling, balanceAt] at checked
  | some value =>
    rcases value with ⟨balance, span⟩
    cases bindingAt : (componentOf r.view).bindingSig with
    | none => simp [checkOldSapling, balanceAt, bindingAt] at checked
    | some binding =>
      cases spendsAt : oldSpendCalls r.view.bytes r.message ((componentOf r.view).anchor.map Prod.fst)
          0 (componentOf r.view).spends (componentOf r.view).spendProofs
          (componentOf r.view).spendAuthSigs receipts with
      | none => simp [checkOldSapling, balanceAt, bindingAt, spendsAt] at checked
      | some triple =>
        rcases triple with ⟨spends, spendCalls, rest⟩
        cases outputsAt : oldOutputCalls r.view.bytes 0 (componentOf r.view).outputs
            (componentOf r.view).outputProofs rest with
        | none => simp [checkOldSapling, balanceAt, bindingAt, spendsAt, outputsAt] at checked
        | some triple =>
          rcases triple with ⟨outputs, outputCalls, remaining⟩
          simp [checkOldSapling, balanceAt, bindingAt, spendsAt, outputsAt] at checked
          exact ⟨balance,span,binding,spends,outputs,rfl,rfl,
            oldSpendCalls_source spendsAt,oldOutputCalls_source outputsAt,checked.1⟩

end Zcash.Experimental.NU8.Acceptance.MixedShielded
