module

public import Zcash.Validation.Historical.RedPallas.Bundle
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical.ActionAuthorization
open Zcash.Primitives.Blake2b256 renaming hash → h256
open Zcash.Encoding.Fields (Cursor)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open MixedBlockValidation (Accepted)

/-- One slot per *receipt*, including non-Action jobs. There is no independent
list of keys, signatures or messages at the verification boundary. -/
abbrev Attachments := List (Option Pallas.SdkInputs)

structure Item where
  job : Job
  inputs : Pallas.SdkInputs
  nativeOk : Bool

inductive Error where
  | association
  | source (failure : Pallas.Error)
  | invalid (job : Job) (failure : Failure)
  | disagreement (job : Job) (failure : Failure)
  | nativeItem (job : Job)
  | validation (error : MixedBlockValidation.Error)

/-- Use the view already parsed by mixed preparation. Job selection and
resolved prevouts are authenticated by the accepted-step ownership theorem. -/
def select (scope : MixedBlockValidation.Prepared) (job : Job) : Option Occurrence := do
  let pool ← match job.kind with
    | .orchardVerify => some Pool.orchard
    | .ironwoodVerify => some Pool.ironwood
    | _ => none
  let revision ← pool.revision scope.prepared.era
  let view ← scope.commitments.projection.view.transactions[job.txIndex]?
  let tx ← match view with
    | .v5 tx => some (TxView.v5 tx)
    | .v6 tx => some (TxView.v6 tx)
    | _ => none
  let component ← tx.region pool
  let tail ← component.tail
  return ⟨job, pool, revision, tx, component, tail⟩

/-- Local computation comes first. The SDK observation can veto the result,
but cannot supply any input to the verifier. -/
def derive (scope : MixedBlockValidation.Prepared) (job : Job) : Except Error Pallas.SdkInputs := do
  let some source := select scope job | throw (.source .sourceOccurrence)
  let plan ← (Pallas.preflightOccurrence Pallas.realization h256 source).mapError Error.source
  return Pallas.readback source plan.checked.val

/-- Read the original Action job from a dispatched one, retaining all
occurrence fields. Only the proof-only schedule creates signature jobs. -/
def originalJob? (mode : MixedBlockValidation.ReceiptMode) (job : Job) : Option Job :=
  if isActionVerify job then some job
  else if let .actionLocal _ := mode then
    match job.kind with
    | .orchardSignatures => some { job with kind := .orchardVerify }
    | .ironwoodSignatures => some { job with kind := .ironwoodVerify }
    | _ => none
  else none

/-- Explicit lockstep, including exhaustion of all three streams. Only the
original jobs control which slots require a report. -/
def collect (scope : MixedBlockValidation.Prepared) (jobs : List Job) (receipts : List Receipt)
    (reports : Attachments) (mode : MixedBlockValidation.ReceiptMode := .native) : Except Error (List Item) :=
  match jobs, receipts, reports with
  | [], [], [] => .ok []
  | job :: jobs, receipt :: receipts, report :: reports =>
    if receipt.job ≠ job then .error .association
    else if isActionVerify job then
      match derive scope job with
      | .error e => .error e
      | .ok inputs =>
        if report = some inputs then
          (collect scope jobs receipts reports mode).map (⟨job, inputs, receipt.ok⟩ :: ·)
        else .error .association
    else if report.isSome then .error .association
    else
      -- A signature receipt supplies only the verdict. The item keeps
      -- its residual job, while the plan uses the original source.
      match originalJob? mode job with
      | some sourceJob =>
        match derive scope sourceJob with
        | .error e => .error e
        | .ok inputs => (collect scope jobs receipts reports mode).map (⟨job, inputs, receipt.ok⟩ :: ·)
      | none => collect scope jobs receipts reports mode
  | _, _, _ => .error .association

/-- The SDK Item also checks a proof. Its refusal alone does not identify a
signature failure. An affirmative Item contradicting local verification is
an operational disagreement, not a consensus rejection. -/
def checkItems : List Item → Except Error Unit
  | [] => .ok ()
  | row :: rest =>
    match verifyInputs row.inputs with
    | .error e => .error (if row.nativeOk then .disagreement row.job e else .invalid row.job e)
    | .ok () => if row.nativeOk then checkItems rest else .error (.nativeItem row.job)

structure Decision where
  items : List Item
  verdict : Except Error Unit

def inspect (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (reports : Attachments) : Decision :=
  match collect scope scope.prepared.jobs receipts reports with
  | .error e => ⟨[], .error e⟩
  | .ok items => ⟨items, checkItems items⟩

/-- Both routes stop before history installation on any local refusal. -/
def finish (sinsemilla : Sinsemilla) (pedersen : Pedersen) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) (reports : Attachments) : Except Error Accepted := do
  (inspect scope receipts reports).verdict
  (MixedBlockValidation.finish h256 sinsemilla pedersen scope receipts).mapError Error.validation

def finishM [Monad m] (blake : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (reports : Attachments) : m (Except Error Accepted) := do
  match (inspect scope receipts reports).verdict with
  | .error e => return .error e
  | .ok () => return (← MixedBlockValidation.finishM blake history note sapling job noteJob scope receipts).mapError .validation

def validateExact (sinsemilla : Sinsemilla) (pedersen : Pedersen) (before : State) (cursor : Cursor)
    (receivedAt : Nat) (receipts : Prepared → List Receipt) (reports : Attachments) : Except Error Accepted := do
  let scope ← (MixedBlockValidation.prepare Zcash.Primitives.Sha256.hash h256 before cursor receivedAt).mapError Error.validation
  finish sinsemilla pedersen scope (receipts scope.prepared) reports

def validateExactM [Monad m]
    (sha : List Zcash.Primitives.Sha256.Batch.Request → m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blake : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (before : State) (cursor : Cursor) (receivedAt : Nat)
    (receipts : Prepared → List Receipt) (reports : Attachments) : m (Except Error Accepted) := do
  match ← MixedBlockValidation.prepareExactM sha blake job before cursor receivedAt with
  | .error e => return .error (.validation e)
  | .ok scope => finishM blake history note sapling job noteJob scope (receipts scope.prepared) reports

end Zcash.Validation.Historical.RedPallas
