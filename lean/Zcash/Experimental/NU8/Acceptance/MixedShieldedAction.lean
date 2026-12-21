module

public import Zcash.Experimental.NU8.Acceptance.MixedShielded
public import Zcash.Experimental.NU8.Authorization.Shielded.ActionCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.MixedShielded
open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Validation.Historical.ActionAuthorization

/-- The selected post-NU6.3 aggregate input row, associated to the
original Action, shared anchor and flags. -/
def oldActionRow (ironwood : Bool) (tail : Zcash.Pools.Orchard.WireV5.Tail.View)
    (a : Zcash.Pools.Orchard.WireV5.Action.View) : List Hash32 → Bool
  | [anchor, cx, cy, nf, rx, ry, cmx, spends, outputs, cross] =>
    decide (anchor = tail.anchor ∧ anchor.value < pallasQ ∧
      nf = a.nullifier ∧ nf.value < pallasQ ∧ cmx = a.cmx ∧ cmx.value < pallasQ ∧
      spends = BitVec.ofNat 256 (if Zcash.Validation.Historical.V6Projection.Body.enableSpends tail.flags then 1 else 0) ∧
      outputs = BitVec.ofNat 256 (if Zcash.Validation.Historical.V6Projection.Body.enableOutputs tail.flags then 1 else 0) ∧
      cross = BitVec.ofNat 256 (if (if ironwood then
        !Zcash.Validation.Historical.V6Projection.Body.enableCrossAddress tail.flags else true) then 1 else 0)) &&
      actionPointCoordinates a.cv cx cy && (a.rk != 0) && actionPointCoordinates a.rk rx ry
  | _ => false

def oldActionRows (ironwood : Bool) (tail : Zcash.Pools.Orchard.WireV5.Tail.View) :
    List Zcash.Pools.Orchard.WireV5.Action.View → List (List Hash32) → Bool
  | [], [] => true
  | a :: actions, row :: rows => oldActionRow ironwood tail a row && oldActionRows ironwood tail actions rows
  | _, _ => false

theorem oldActionRows_length {ironwood tail actions rows}
    (valid : oldActionRows ironwood tail actions rows = true) :
    actions.length = rows.length := by
  induction actions generalizing rows with
  | nil => cases rows <;> simp_all [oldActionRows]
  | cons a actions ih =>
    cases rows with
    | nil => simp [oldActionRows] at valid
    | cons row rows =>
      simp only [oldActionRows, Bool.and_eq_true] at valid
      simp only [List.length_cons]
      exact congrArg Nat.succ (ih valid.2)

theorem oldActionRows_at {ironwood tail actions rows}
    (valid : oldActionRows ironwood tail actions rows = true)
    {i : Nat} {a row} (ha : actions[i]? = some a) (hr : rows[i]? = some row) :
    oldActionRow ironwood tail a row = true := by
  induction actions generalizing rows i with
  | nil => simp at ha
  | cons a actions ih =>
    cases rows with
    | nil => simp [oldActionRows] at valid
    | cons row rows =>
      simp only [oldActionRows, Bool.and_eq_true] at valid
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hr
        subst a
        subst row
        exact valid.1
      | succ i => exact ih valid.2 (by simpa using ha) (by simpa using hr)

/-- Checks the exact aggregate, every original Action signature and the
binding signature. As with the V7 Action checker, the native commitment-fold
correspondence is an explicit primitive interpretation, not an echo theorem. -/
def checkOldAction (r : OldRow) (ironwood : Bool) (derived : Hash32) (receipts : List Receipt) : Bool := Id.run do
  let pool := if ironwood then Pool.ironwood else Pool.orchard
  let some component := r.view.region pool | return false
  let some tail := component.tail | return false
  let first :: _ := receipts | return false
  let .proof rows _ := first.call.args | return false
  if component.actions.length ≠ tail.actionSigs.length then return false
  let raw := r.view.bytes
  let aggregate : Call := ⟨.aggregateProof, .proof rows (tail.proof.extract raw)⟩
  let sigs := ((component.actions.zip tail.actionSigs).zipIdx).map fun ((a, sig), i) =>
    Call.mk (.actionSignature i) (.signature a.rk r.message (sig.extract raw))
  let binding : Call := ⟨.binding, .signature derived r.message (tail.bindingSig.extract raw)⟩
  return decide (0 < component.actions.length ∧ component.actions.length < 65536 ∧
      tail.flags.toNat < (if ironwood then 8 else 4) ∧
      receipts.map Receipt.call = aggregate :: (sigs ++ [binding])) &&
    oldActionRows ironwood tail component.actions rows

/-- The selected aggregate matrix and every signature call are read back
against the original old-format bundle, in wire order. -/
theorem checkOldAction_source {r ironwood derived receipts}
    (checked : checkOldAction r ironwood derived receipts = true) :
    ∃ component tail rows,
      r.view.region (if ironwood then Pool.ironwood else Pool.orchard) = some component ∧
      component.tail = some tail ∧
      component.actions.length = tail.actionSigs.length ∧
      oldActionRows ironwood tail component.actions rows = true ∧
      component.actions.length = rows.length ∧
      receipts.map Receipt.call =
        (⟨.aggregateProof, .proof rows (tail.proof.extract r.view.bytes)⟩ : Call) ::
        (((component.actions.zip tail.actionSigs).zipIdx.map fun ((a, sig), i) =>
          Call.mk (.actionSignature i) (.signature a.rk r.message (sig.extract r.view.bytes))) ++
          [⟨.binding, .signature derived r.message (tail.bindingSig.extract r.view.bytes)⟩]) := by
  cases componentAt : r.view.region (if ironwood then Pool.ironwood else Pool.orchard) with
  | none => simp [checkOldAction, componentAt] at checked
  | some component =>
    cases tailAt : component.tail with
    | none => simp [checkOldAction, componentAt, tailAt] at checked
    | some tail =>
      cases receipts with
      | nil => simp [checkOldAction, componentAt, tailAt] at checked
      | cons first receipts =>
        cases argsAt : first.call.args with
        | signature key msg bytes => simp [checkOldAction, componentAt, tailAt, argsAt] at checked
        | proof rows bytes =>
          by_cases sizes : component.actions.length = tail.actionSigs.length
          · simp [checkOldAction, componentAt, tailAt, argsAt, sizes] at checked
            refine ⟨component,tail,rows,rfl,tailAt,sizes,checked.2,
              oldActionRows_length checked.2,?_⟩
            simp [checked.1.2.2.2.1, checked.1.2.2.2.2]
          · simp [checkOldAction, componentAt, tailAt, argsAt, sizes] at checked

end Zcash.Experimental.NU8.Acceptance.MixedShielded
