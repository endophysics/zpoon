module

public import Zcash.Experimental.NU8.Authorization.Shielded.Action

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded

open Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Transaction.V7.Shielded

/-- Check the affine coordinates reported in a proof instance against the
original compressed Pallas encoding. This is representation admission, not
point decompression, scalar multiplication, or a signature/proof verifier.
The identity has exactly the circuit coordinates (0,0). -/
def actionPointCoordinates (raw x y : Hash32) : Bool :=
  if raw == 0 then x == 0 && y == 0 else
    decide (x.value < pallasQ ∧ y.value < pallasQ ∧ x.value ≠ 0 ∧ y.value ≠ 0 ∧
      (y.value * y.value) % pallasQ =
        (x.value * x.value * x.value + 5) % pallasQ ∧
      raw = BitVec.ofNat 256 (x.value + 2^255 * (y.value % 2)))

/-- The selected revision has ten fields, in circuit order. All field values
and both reported point coordinates are checked against the original Action,
anchor and pool flags rather than trusted as an observer's instance vector. -/
def actionRowValid (p : ActionPlan) (flags : UInt8) (a : Action) : List Hash32 → Bool
  | [anchor, cx, cy, nf, rx, ry, cmx, spends, outputs, cross] =>
    decide (anchor.value < pallasQ ∧
      anchor.toWireBytes = p.source.body.auth.anchor.extract p.source.owner.authCursor.bytes ∧
      nf = a.effect.nullifier ∧ nf.value < pallasQ ∧
      cmx = a.effect.cmx ∧ cmx.value < pallasQ ∧
      spends = BitVec.ofNat 256 (if Protocol.enableSpends flags then 1 else 0) ∧
      outputs = BitVec.ofNat 256 (if Protocol.enableOutputs flags then 1 else 0) ∧
      cross = BitVec.ofNat 256 (if (match p.pool with
        | .orchard => true
        | .ironwood => !Protocol.enableCrossAddress flags) then 1 else 0)) &&
      actionPointCoordinates a.effect.cv cx cy &&
      (a.effect.rk != 0) && actionPointCoordinates a.effect.rk rx ry
  | _ => false

/-- Simultaneous traversal rejects missing and surplus Actions and rows. -/
def actionRowsValid (p : ActionPlan) (flags : UInt8) : List Action → List (List Hash32) → Bool
  | [], [] => true
  | a :: actions, row :: rows => actionRowValid p flags a row && actionRowsValid p flags actions rows
  | _, _ => false

theorem actionRowsValid_length {p flags actions rows}
    (valid : actionRowsValid p flags actions rows = true) : actions.length = rows.length := by
  induction actions generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons row rest => simp [actionRowsValid] at valid
  | cons a actions ih =>
    cases rows with
    | nil => simp [actionRowsValid] at valid
    | cons row rows =>
      simp only [actionRowsValid, Bool.and_eq_true] at valid
      simp only [List.length_cons]
      exact congrArg Nat.succ (ih valid.2)

/-- Every ordinal is checked against that exact source Action, including
duplicate-valued Actions. -/
theorem actionRowsValid_at {p flags actions rows}
    (valid : actionRowsValid p flags actions rows = true)
    {i : Nat} {a : Action} {row : List Hash32}
    (actionAt : actions[i]? = some a) (rowAt : rows[i]? = some row) :
    actionRowValid p flags a row = true := by
  induction actions generalizing rows i with
  | nil => simp at actionAt
  | cons first actions ih =>
    cases rows with
    | nil => simp [actionRowsValid] at valid
    | cons firstRow rows =>
      simp only [actionRowsValid, Bool.and_eq_true] at valid
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at actionAt rowAt
        subst a
        subst row
        exact valid.1
      | succ i =>
        exact ih valid.2 (by simpa using actionAt) (by simpa using rowAt)

/-- Local ordinals, not action values, select rows. Equal Actions remain
separate occurrences; no lookup or equality-based deduplication is used. -/
def actionAdapterFromRows (rows : List (List Hash32)) (derived : Hash32) : ActionAdapter where
  row := fun _ i _ => (rows[i]?).getD []
  bindingKey := fun _ => derived

def actionReceiptRows : List Receipt → Option (List (List Hash32))
  | ⟨⟨_, .proof rows _⟩, _⟩ :: _ => some rows
  | _ => none

def actionCallRows : List Call → Option (List (List Hash32))
  | ⟨_, .proof rows _⟩ :: _ => some rows
  | _ => none

theorem actionCallRows_map (receipts : List Receipt) :
    actionCallRows (receipts.map (·.call)) = actionReceiptRows receipts := by
  cases receipts with
  | nil => rfl
  | cons r rest =>
    cases r with
    | mk call accepted =>
      cases call with
      | mk role args =>
        cases args <;> rfl

/-- `derived` is the separately returned source-bound native commitment-fold
result, not a binding key taken from a signature receipt. The caller supplies
its correspondence to the Pallas group operation independently. This check
does not interpret or require the accepted bits. -/
def checkAction (derived : Hash32) (p : ActionPlan) (receipts : List Receipt) : Bool :=
  match actionReceiptRows receipts, p.source.body.effects.flags with
  | some rows, some flags =>
    decide (Protocol.FlagsShape p.pool flags) &&
      actionRowsValid p flags p.actions rows &&
      decide (receipts.map (·.call) = p.calls (actionAdapterFromRows rows derived))
  | _, _ => false

/-- Sound readback preserves the exact physical proof/role order, all raw
signature arguments and the independently supplied binding key. The row check
is also retained as a separate premise for representation correspondence. -/
theorem checkAction_sound {derived : Hash32} {p : ActionPlan} {receipts : List Receipt}
    (checked : checkAction derived p receipts = true) :
    ∃ flags rows, p.source.body.effects.flags = some flags ∧
      actionReceiptRows receipts = some rows ∧ Protocol.FlagsShape p.pool flags ∧
      actionRowsValid p flags p.actions rows = true ∧
      receipts.map (·.call) = p.calls (actionAdapterFromRows rows derived) ∧
      (actionAdapterFromRows rows derived).bindingKey p = derived := by
  cases rowsAt : actionReceiptRows receipts with
  | none => simp [checkAction, rowsAt] at checked
  | some rows =>
    cases flagsAt : p.source.body.effects.flags with
    | none => simp [checkAction, rowsAt, flagsAt] at checked
    | some flags =>
      simp [checkAction, rowsAt, flagsAt] at checked
      exact ⟨flags, rows, rfl, rfl, checked.1.1, checked.1.2, checked.2, rfl⟩

/-- The matrix returned by the owning aggregate receipt is precisely the
indexed matrix consumed by the constructed adapter, not merely another list
whose elements happen to have admissible representations. -/
theorem checkAction_matrix {derived : Hash32} {p : ActionPlan} {receipts : List Receipt}
    (checked : checkAction derived p receipts = true) :
    ∃ flags rows, p.source.body.effects.flags = some flags ∧
      actionReceiptRows receipts = some rows ∧
      actionRowsValid p flags p.actions rows = true ∧
      p.actions.zipIdx.map (fun (a, i) => (actionAdapterFromRows rows derived).row p i a) = rows := by
  obtain ⟨flags, rows, flagsAt, rowsAt, _, valid, calls, _⟩ := checkAction_sound checked
  have matrix := congrArg actionCallRows calls
  rw [actionCallRows_map, rowsAt] at matrix
  simp only [ActionPlan.calls, ActionPlan.callsWith, actionCallRows, Option.some.injEq] at matrix
  exact ⟨flags, rows, flagsAt, rowsAt, valid, matrix.symm⟩

/-- Construction succeeds exactly when the selected rows are admitted and
the complete ordered calls match; primitive validity is intentionally absent. -/
theorem checkAction_iff {derived : Hash32} {p : ActionPlan} {receipts : List Receipt} :
    checkAction derived p receipts = true ↔
      ∃ flags rows, p.source.body.effects.flags = some flags ∧
        actionReceiptRows receipts = some rows ∧ Protocol.FlagsShape p.pool flags ∧
        actionRowsValid p flags p.actions rows = true ∧
        receipts.map (·.call) = p.calls (actionAdapterFromRows rows derived) := by
  constructor
  · intro checked
    obtain ⟨flags, rows, hf, hr, shape, valid, calls, _⟩ := checkAction_sound checked
    exact ⟨flags, rows, hf, hr, shape, valid, calls⟩
  · rintro ⟨flags, rows, hf, hr, shape, valid, calls⟩
    simp [checkAction, hf, hr, shape, valid, calls]

end Zcash.Experimental.NU8.Authorization.Shielded
