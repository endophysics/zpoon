module

public import Zcash.Pools.Sapling.Recovery.Local
public import Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.LocalSaplingRecovery

open Zcash.Encoding.Fields (Span)
open Zcash.Primitives.Historical Zcash.Pools.Sapling Zcash.Upgrades.Historical
open SaplingAuthorization (componentOf format)

/-- The selected wire output, including its original interval. A V4 output
includes its proof in the interval; V5/V6 carry that proof elsewhere. -/
inductive OutputView where
  | v4 (view : WireV4.Output.View)
  | modern (view : WireV5.Output.View)
  deriving DecidableEq

def OutputView.span : OutputView → Span
  | .v4 v => v.span
  | .modern v => v.span

def OutputView.width : OutputView → Nat
  | .v4 _ => WireV4.Output.wireBytes
  | .modern _ => WireV5.Output.wireBytes

def OutputView.commitment : OutputView → Zcash.Types.Hash32
  | .v4 v => v.cmu
  | .modern v => v.cmu

/-- Project only the five recovery fields; never reserialize the transaction,
materialize the V4 proof or pretend its wire interval is a V5 description. -/
def OutputView.input (raw : ByteArray) : OutputView → Recovery.Input
  | .v4 v => ⟨v.cv, v.cmu, v.ephemeralKey, v.encCiphertextSpan.extract raw, v.outCiphertextSpan.extract raw⟩
  | .modern v => v.materialize raw

inductive TransactionView where
  | v4 (view : Zcash.Transaction.V4.View)
  | modern (view : ActionAuthorization.TxView)

def TransactionView.original : TransactionView → Zcash.Transaction.Supported.View
  | .v4 v => .v4 v
  | .modern (.v5 v) => .v5 v
  | .modern (.v6 v) => .v6 v

def TransactionView.select : Zcash.Transaction.Supported.View → Option TransactionView
  | .v4 v => some (.v4 v)
  | .v5 v => some (.modern (.v5 v))
  | .v6 v => some (.modern (.v6 v))
  | _ => none

def TransactionView.outputs : TransactionView → List OutputView
  | .v4 v => v.saplingOutputs.map .v4
  | .modern v => (componentOf v).outputs.map .modern

def TransactionView.format : TransactionView → Nat
  | .v4 _ => 4
  | .modern v => SaplingAuthorization.format v

def TransactionView.isCoinbase (tx : TransactionView) : Bool :=
  match tx.original.inputs with
  | [input] => input.previousOutput.isNull
  | _ => false

def TransactionView.allows (tx : TransactionView) (branch : Nat) (version : Recovery.Local.Version) : Prop :=
  match tx with
  | .v4 _ => True
  | .modern v => v.branch = branch ∧ version = .v2

instance (tx : TransactionView) (branch : Nat) (version : Recovery.Local.Version) :
    Decidable (tx.allows branch version) := by cases tx <;> unfold TransactionView.allows <;> infer_instance

structure Occurrence where
  transaction : TransactionView
  version : Recovery.Local.Version
  branch : Nat

/-- The validation scope owns the prepared deployment, parent and occurrence.
There is no independent input for plaintext policy, coordinates, or ciphertext. -/
def Bound (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job)
    (tx : Transaction) (source : Occurrence) : Prop :=
  job = SaplingRecovery.expected prepared ∧ SaplingRecovery.jobs prepared = [job] ∧
  prepared.block.hash = projection.block.hash ∧ prepared.block.rawSha256 = projection.block.rawSha256 ∧
  projection.block.transactions.head? = some tx ∧ isCoinbase tx = true ∧
  selectPolicy prepared.before.profile (MixedBlockValidation.candidate prepared.before) = .selected prepared.effective ∧
  prepared.effective.sapling.coinbaseNotes = true ∧
  prepared.effective.sapling.plaintextVersion = source.version.tag ∧
  source.branch = branchId prepared.era ∧ source.transaction.allows source.branch source.version ∧
  prepared.effective.format.acceptsVersion source.transaction.original.version.raw
    source.transaction.original.version.overwintered (source.transaction.original.groupId.getD 0).toNat 0 = true ∧
  source.transaction.isCoinbase = true ∧
  source.transaction.original.cursor.bytes = projection.view.cursor.bytes ∧
  source.transaction.original.span.Within projection.view.span ∧
  source.transaction.original.span.ValidFor source.transaction.original.cursor.bytes ∧
  source.transaction.outputs.map OutputView.commitment = tx.saplingCommitments ∧ tx.saplingCommitments ≠ []

instance (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job)
    (tx : Transaction) (source : Occurrence) : Decidable (Bound projection prepared job tx source) := by
  unfold Bound Span.Within Span.ValidFor
  infer_instance

structure SelectedSource (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job)
    (source : Occurrence) : Prop where
  original : projection.view.transactions.head? = some source.transaction.original
  projected : ∃ tx, prepared.block.transactions.head? = some tx ∧ Bound projection prepared job tx source

inductive Refusal where
  | source (index : Option Nat)
  | note (index : Nat) (stop : Recovery.Local.Stop)
  deriving DecidableEq

def Refusal.toHistorical : Refusal → MixedBlockValidation.Error
  | .source _ => .saplingRecovery .association
  | .note _ stop =>
    if stop.contractFailure then .saplingRecovery (.primitive stop.stage)
    else .completion .nativeInvalid

theorem TransactionView.select_original {tx : Zcash.Transaction.Supported.View} {selected : TransactionView}
    (h : TransactionView.select tx = some selected) : tx = selected.original := by
  cases tx <;> simp [TransactionView.select] at h <;> subst selected <;> rfl

def select (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job) :
    Except Refusal {source : Occurrence // SelectedSource projection prepared job source} :=
  match hOriginal : projection.view.transactions.head?, hTx : prepared.block.transactions.head? with
  | some original, some tx =>
    match hView : TransactionView.select original with
    | none => .error (.source none)
    | some v =>
      let version : Recovery.Local.Version := if prepared.effective.sapling.plaintextVersion = 2 then .v2 else .v1
      let source : Occurrence := ⟨v, version, branchId prepared.era⟩
      if h : Bound projection prepared job tx source then
        .ok ⟨source, hOriginal.trans (congrArg some (TransactionView.select_original hView)), tx, hTx, h⟩
      else .error (.source none)
  | _, _ => .error (.source none)

structure Row where
  index : Nat
  output : OutputView
  note : Recovery.Note
  calls : List Recovery.Call
  deriving DecidableEq

def Row.project (r : Row) : RecoveredOutput := r.note.project r.index

def Row.trace (source : Occurrence) (rawSha256 : Zcash.Types.Hash32) (row : Row) : Recovery.Trace :=
  ⟨rawSha256, source.branch, source.transaction.format, row.index, row.output.span.start,
    row.output.span.extract source.transaction.original.cursor.bytes, row.calls, row.note.plaintext⟩

abbrev InTransaction (source : Occurrence) (output : OutputView) : Prop :=
  output.span.Within source.transaction.original.span ∧ output.span.length = output.width

instance (source : Occurrence) (output : OutputView) : Decidable (InTransaction source output) := by
  unfold InTransaction Span.Within
  infer_instance

def runRows (source : Occurrence) (index : Nat) : List OutputView → Except Refusal (List Row)
  | [] => .ok []
  | out :: rest =>
    if ¬ InTransaction source out then .error (.source (some index)) else
    match Recovery.Local.recover source.version (out.input source.transaction.original.cursor.bytes) with
    | .error stop => .error (.note index stop)
    | .ok (note, calls) => (runRows source (index + 1) rest).map (⟨index, out, note, calls⟩ :: ·)

structure Produced where
  job : Job
  source : Occurrence
  rows : List Row

def Produced.outputs (p : Produced) : List RecoveredOutput := p.rows.map Row.project

/-- A compatibility row for the existing completion fold, not an external
observation. Modern rows retain the exact locally computed plaintext in the
legacy transcript slot. The native V4 comparison contract has no such slot;
its locally authenticated notes remain in `rows`. -/
def Produced.receipt (p : Produced) : Receipt where
  job := p.job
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
  recoveredOutputs := p.outputs
  proofs := 0
  spendSignatures := 0
  bindingSignatures := 0
  saplingRecovery := match p.source.transaction with
    | .v4 _ => []
    | .modern _ => p.rows.map (Row.trace p.source p.job.rawSha256)

@[simp] theorem Produced.receipt_job (p : Produced) : p.receipt.job = p.job := rfl
@[simp] theorem Produced.receipt_ok (p : Produced) : p.receipt.ok = true := rfl
@[simp] theorem Produced.receipt_outputs (p : Produced) : p.receipt.recoveredOutputs = p.outputs := rfl

/-- One producer invocation for an original scheduled recovery slot. An
absent bundle schedules no such invocation and needs no compatibility row. -/
def produce (projection : MixedBlockProjection.Projection) (prepared : Prepared) (job : Job) :
    Except Refusal Produced := do
  let source ← select projection prepared job
  let rows ← runRows source.val 0 source.val.transaction.outputs
  return ⟨job, source.val, rows⟩

end Zcash.Validation.Historical.LocalSaplingRecovery
