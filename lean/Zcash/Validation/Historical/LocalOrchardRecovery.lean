module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Pools.Orchard.Recovery.V2

@[expose] public section

namespace Zcash.Validation.Historical.LocalOrchardRecovery

open Zcash.Encoding.Fields Zcash.Pools.Orchard Zcash.Primitives.Historical
open Zcash.Upgrades.Historical

inductive Error where
  | source
  | note (index : Nat) (stop : Recovery.LocalExec.Stop)
  deriving DecidableEq

/-- An authentication refusal belongs to the candidate; a malformed source
association or primitive execution contract is not a negative native reply. -/
def Error.toHistorical : Error → MixedBlockValidation.Error
  | .source => .completion .receipt
  | .note _ stop =>
    if stop.stage = .transcript ∨ stop.stage = .actionWidth then .completion .receipt
    else .completion .nativeInvalid

structure Row where
  index : Nat
  action : WireV5.Action.View
  note : Recovery.Note
  calls : List Recovery.Call

structure Witness where
  job : Job
  view : Zcash.Transaction.V5.View
  rows : List Row

def Witness.recoveredOutputs (w : Witness) : List RecoveredOutput :=
  w.rows.map fun row => row.note.project row.index

/-- Completion consumes the summary. The returned receipt also retains the
authenticated plaintexts, while the typed witness binds them to the exact
Action coordinates and primitive calls. -/
def Witness.receipt (w : Witness) : Receipt where
  job := w.job
  ok := true
  code := .ok
  sigops := 0
  merkleRoot := none
  mutated := false
  sproutRoot := none
  sproutFrontier := none
  saplingRoot := none
  saplingFrontier := none
  anchorTrace := []
  history := none
  recoveredOutputs := w.recoveredOutputs
  orchardPlaintexts := w.rows.map (·.note.plaintext)
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0

theorem Witness.receipt_unsigned (w : Witness) : w.receipt.sproutSignature = none := rfl

/-- V5 and a present Orchard bundle only. In particular V6 Ironwood's
identically shaped component can never supply an Orchard recovery row. -/
def selected (projection : MixedBlockProjection.Projection) : Option Zcash.Transaction.V5.View :=
  match projection.view.transactions with
  | .v5 v :: _ => if v.orchard.actions.isEmpty || v.orchard.tail.isNone then none else some v
  | _ => none

def expected (prepared : Prepared) : Job :=
  baseJob prepared.before prepared.block .orchardCoinbaseRecovery 0 0 [] ByteArray.empty ByteArray.empty [] none

def recoveryJobs (prepared : Prepared) : List Job :=
  prepared.jobs.filter fun j => decide (j.kind = .orchardCoinbaseRecovery)

/-- The selected policy and flags belong to `PreparedSource`. Check that the
prepared DTO and the original projection designate the same recovery count
at the first coinbase, in addition to the job and branch association. -/
structure Bound (scope : MixedBlockValidation.Prepared) (job : Job) (v : Zcash.Transaction.V5.View) : Prop where
  expected : job = expected scope.prepared
  jobs : recoveryJobs scope.prepared = [job]
  active : scope.prepared.era.hasOrchard = true
  beforeCutoff : scope.prepared.era.hasIronwood = false
  branch : v.branchId.toNat = branchId scope.prepared.era
  valid : v.cursor.Valid
  limit : v.span.stop ≤ v.cursor.limit
  coinbase : scope.prepared.block.transactions.head?.any
    (fun tx => isCoinbase tx && Historical.actionCount tx.orchard == v.orchard.actions.length) = true

instance (scope : MixedBlockValidation.Prepared) (job : Job) (v : Zcash.Transaction.V5.View) :
    Decidable (Bound scope job v) :=
  decidable_of_iff
    (job = expected scope.prepared ∧ recoveryJobs scope.prepared = [job] ∧
      scope.prepared.era.hasOrchard = true ∧ scope.prepared.era.hasIronwood = false ∧
      v.branchId.toNat = branchId scope.prepared.era ∧ v.cursor.Valid ∧ v.span.stop ≤ v.cursor.limit ∧
      scope.prepared.block.transactions.head?.any
        (fun tx => isCoinbase tx && Historical.actionCount tx.orchard == v.orchard.actions.length) = true)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
      fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- All bytes come from the original transaction backing array, and both
ciphertexts are the exact fixed suffixes of this same physical Action. -/
def InCoinbase (v : Zcash.Transaction.V5.View) (a : WireV5.Action.View) : Prop :=
  v.span.start ≤ a.span.start ∧ a.span.stop ≤ v.span.stop ∧
  a.span.stop = a.span.start + WireV5.Action.wireBytes ∧
  a.encCiphertext.start = a.span.start + 160 ∧ a.encCiphertext.stop = a.span.start + 740 ∧
  a.outCiphertext.start = a.encCiphertext.stop ∧ a.outCiphertext.stop = a.span.stop

instance (v : Zcash.Transaction.V5.View) (a : WireV5.Action.View) : Decidable (InCoinbase v a) := by
  unfold InCoinbase
  infer_instance

def runRows (v : Zcash.Transaction.V5.View) (i : Nat) : List WireV5.Action.View → Except Error (List Row)
  | [] => .ok []
  | a :: as =>
    if ¬ InCoinbase v a then .error .source else
      match Recovery.V2.recover (a.materialize v.bytes) with
      | .error stop => .error (.note i stop)
      | .ok (note, calls) =>
        (runRows v (i + 1) as).map (fun rest => ⟨i, a, note, calls⟩ :: rest)

/-- The canonical job is emitted by preparation only for the first coinbase.
Recover every listed Action, including dummies; no prefix can authorize. -/
def produce (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Witness :=
  match selected scope.commitments.projection with
  | none => .error .source
  | some v =>
    if Bound scope job v then (runRows v 0 v.orchard.actions).map (fun rows => ⟨job, v, rows⟩)
    else .error .source

end Zcash.Validation.Historical.LocalOrchardRecovery
