module
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.HistoryExec

public import Zcash.Runtime.NU8HistoricalFinishModel
public import Zcash.Runtime.NU8HistoricalFinishDigests
public import Zcash.Runtime.NU8HistoricalFinishHistory
public import Zcash.Runtime.NU8HistoricalFinishReceipts
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.NoteTreeCompleteness
public import Zcash.Validation.Historical.SaplingTreeCompleteness

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalFinish

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives
open Zcash.Commitments.History (Plan)

/-- The selected history windows and pure two-phase reconstruction of the
same receipt-derived completion, with independent bounds for the exact call
ranges and node widths in each phase. -/
def HistoryInputs (scope : MixedBlockValidation.Prepared) (result : Accepted) : Prop :=
  ∃ windows parent next,
    CheckedHistory.selectWindows scope.prepared = .ok windows ∧
    CheckedHistory.planCompleted scope.prepared windows result.completion result.checked.combined = .ok parent ∧
    Plan.eval Blake2b256.Model.hash parent = .ok next ∧
    Plan.eval Blake2b256.Model.hash next = .ok (.ok result.after) ∧
    HistoryStaged.PlanGeometry Blake2b256.Model.hash .parent HistoryStaged.maxRounds parent ∧
    HistoryStaged.PlanGeometry Blake2b256.Model.hash .next HistoryStaged.maxRounds next

/-- Pure source/receipt facts plus the production preflights. The receipt
fold is over exactly the selected mode and is not an authorization verdict.
Note preflights supply the inclusive tree geometry and bounded counts; the
nonlocal Sapling authorization digest retains its independent 16 MiB limit.
No staged success, provider delivery or Script capture replay is assumed. -/
structure Inputs (m : Meaning) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (result : Accepted) : Prop where
  scope_eq : result.checked.scope = scope
  receipts_eq : result.receipts = receipts
  header : HeaderSource Blake2b256.Model.hash result.checked
  fold : SourceReceiptCompletion scope.prepared (mode.jobs scope) receipts 0 result.completion
  sigops : Sigops.agrees scope.commitments.projection scope.prepared receipts = true
  ironwoodRecovery : IronwoodRecovery.check scope.commitments.projection scope.prepared receipts
    result.completion.ironwoodRecovered = .ok ()
  saplingRecovery : SaplingRecovery.check scope.commitments.projection scope.prepared receipts
    result.completion.recovered = .ok ()
  orchard : ∃ inputs, NoteTreeValidation.prepare scope.prepared scope.commitments.projection = .ok inputs ∧
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Orchard.NoteTree.combine m.sinsemilla)
      (NoteTreeValidation.plan inputs result.completion) = .ok result.completion
  sapling : ∃ input, SaplingTreeValidation.prepare scope.prepared scope.commitments.projection = .ok input ∧
    Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine m.pedersen)
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok result.completion.sapling
  modern : checkModernFor mode Blake2b256.Model.hash scope receipts = .ok ()
  nonlocalSaplingBudget : mode.localSapling = false →
    ∀ receipt ∈ receipts, SaplingAuthorization.Budget scope.commitments.projection receipt
  v4 : checkV4For mode Blake2b256.Model.hash scope receipts = .ok ()
  script : ScriptExecution.check Blake2b256.Model.hash scope.commitments.projection scope.prepared receipts = .ok ()
  joinSplit : ∃ inventory, JoinSplitPlan.check Sha256.hash Blake2b256.Model.hash scope.prepared
    scope.commitments.projection receipts = .ok inventory
  joinSplitBudget : JoinSplitPlan.Budget Blake2b256.Model.hash scope.prepared scope.commitments.projection
  history : HistoryInputs scope result
  historyJob : job < HistoryStaged.jobBound
  treeJob : noteJob < 2 ^ 64

private theorem headerChecked {checked : HeaderChecked}
    (source : HeaderSource Blake2b256.Model.hash checked) :
    checkHeader Blake2b256.Model.hash checked.scope = .ok checked := by
  obtain ⟨scope, combined⟩ := checked
  cases rule : scope.selected.headerRoot <;> simp only [HeaderSource, rule] at source
  case historyAndAuthorization =>
    obtain ⟨parent, digest, retained, rfl, agrees, header⟩ := source
    rw [Zcash.Commitments.HistoryAuthorization.Spec.combine_eq agrees] at header ⊢
    simp [checkHeader, rule, retained, header]
  all_goals subst combined; simp [checkHeader, rule]

private theorem mapId (f : α → β) (value : Id α) : f <$> value = f value := rfl

set_option maxHeartbeats 1500000 in
/-- The selected guarded finish returns the original accepted occurrence
when its independent source checks and bounded plans hold. -/
theorem Inputs.selected (h : Inputs m mode job noteJob scope receipts result) :
    model m mode job noteJob scope receipts = .ok result := by
  obtain ⟨windows, parent, next, windowsEq, historyPlan, parentEval, nextEval, parentFit, nextFit⟩ := h.history
  obtain ⟨noteInputs, notePreflight, noteEval⟩ := h.orchard
  obtain ⟨saplingInput, saplingPreflight, saplingEval⟩ := h.sapling
  obtain ⟨inventory, joinSplit⟩ := h.joinSplit
  have ⟨foldEq, notFailed⟩ := h.fold.finishFacts
  let notes : NoteFinalization := ⟨windows, noteInputs, result.completion⟩
  have notesEq : planNotesFor mode scope receipts = .ok notes := by
    cases last : receipts.getLast? <;>
      simp [planNotesFor, windowsEq, notePreflight, NoteTreeValidation.failedAppendFor, notFailed,
        saplingRefusedFor, last, CheckedHistory.readCompletionFor, foldEq, h.sigops,
        h.ironwoodRecovery, h.saplingRecovery, notes, bind, Except.bind, pure, Except.pure, Except.mapError]
  have header : checkHeaderM (m := Id) ConcreteBlake.exchange job scope = .ok result.checked := by
    rw [checkHeaderM_truthful Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth]
    exact h.scope_eq ▸ headerChecked h.header
  have saplingRun := SaplingTreeValidation.prepare_run_ideal m.pedersen (saplingContext noteJob scope)
    h.treeJob scope.prepared scope.commitments.projection saplingInput saplingPreflight
  rw [saplingEval] at saplingRun
  have noteRun := NoteTreeValidation.prepare_run_ideal m.sinsemilla (noteContext noteJob scope)
    h.treeJob scope.prepared scope.commitments.projection noteInputs result.completion notePreflight
  rw [noteEval] at noteRun
  have modern : checkModernForM (m := Id) mode ConcreteBlake.exchange job scope receipts = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [checkModernForM, checkModernFor, localMode, pure] using h.modern
    | false =>
      simpa [checkModernForM, localMode] using
        SaplingAuthorization.checkM_complete Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
          job scope.commitments.projection receipts (h.nonlocalSaplingBudget localMode)
          (by simpa [checkModernFor, localMode] using h.modern)
  have v4 : checkV4ForM (m := Id) mode ConcreteBlake.exchange job scope receipts = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [checkV4ForM, checkV4For, localMode, pure] using h.v4
    | false =>
      simpa [checkV4ForM, checkV4For, localMode,
        SaplingV4.checkM_refines Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth] using h.v4
  have script := (ScriptExecution.checkM_eq_pure Blake2b256.Model.hash ConcreteBlake.exchange
    ConcreteBlake.exchange_truth job scope.commitments.projection scope.prepared receipts).trans h.script
  have joined := (JoinSplitPlan.checkM_eq_pure Sha256.hash Blake2b256.Model.hash joinSplitSha ConcreteBlake.exchange
    (Sha256.Batch.ideal_truthful _) ConcreteBlake.exchange_truth job scope.prepared scope.commitments.projection
    receipts h.joinSplitBudget).trans joinSplit
  have planned : planHistory result.checked notes result.completion = .ok parent := by
    simp [planHistory, h.scope_eq, notes, historyPlan, Except.mapError]
  have parentRun := HistoryStaged.run_concrete h.historyJob parentFit
  have nextRun := HistoryStaged.run_concrete h.historyJob nextFit
  rw [parentEval] at parentRun
  rw [nextEval] at nextRun
  have compare : compareSapling result.completion result.completion.sapling = .ok result.completion := by
    cases result; simp [compareSapling]
  have noteRun' : NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla)
      (noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) = .ok (.ok result.completion) :=
    noteRun
  have accepted : (⟨⟨scope, result.checked.combined⟩, receipts, result.completion, result.after⟩ : Accepted) = result := by
    obtain ⟨⟨resultScope, combined⟩, resultReceipts, completion, after⟩ := result
    cases h.scope_eq
    cases h.receipts_eq
    rfl
  simp [model, finishForM, finishBoundM, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    ExceptT.pure, pure, mapId, header, saplingRun, notesEq, modern, script, v4, joined, noteRun', compare,
    planned, parentRun, nextRun, Except.mapError, Except.map, accepted]

end Zcash.Runtime.NU8Capacity.HistoricalFinish
