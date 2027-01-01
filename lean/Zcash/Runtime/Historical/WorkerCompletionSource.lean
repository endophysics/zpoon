module

import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.HistoryExec
public import Zcash.Runtime.Historical.WorkerCompletionAuthorizationSource
public import Zcash.Runtime.Historical.WorkerCompletionDigests
public import Zcash.Runtime.Historical.WorkerCompletionHistorySource
public import Zcash.Runtime.Historical.WorkerCompletionReceiptSource
public import Zcash.Runtime.Historical.WorkerCompletionScriptSource
public import Zcash.Runtime.Historical.WorkerCompletionTreeExtent
public import Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives Zcash.Primitives.Historical

/-- The selected Sprout writer may restore its local caches only after both
independent native observations agree. No whole completion check is a premise. -/
def SproutAgreement {scope : MixedBlockValidation.Prepared} (sprout : Option (SproutReady scope))
    (native selected : Completion) : Prop :=
  match sprout with
  | none => selected = native
  | some ready => sproutNativeCurrent ready.result = some native.sprout ∧
      native.trace = ready.result.nativeTrace ∧
      selected = { native with sprout := ready.result.current, trace := ready.result.trace }

private theorem SproutAgreement.checked {scope sprout native selected}
    (agreement : SproutAgreement (scope := scope) sprout native selected) :
    selectSprout sprout native = .ok selected := by
  cases sprout with
  | none => exact congrArg Except.ok agreement.symm
  | some ready =>
    obtain ⟨tree, trace, rfl⟩ := agreement
    simp [selectSprout, compareSprout, tree, trace]

/-- Source meaning of the exact occurrence selected for staged completion.
The receipt fold names the unmodified native output; the accepted occurrence
may differ only by the independently selected Sprout writer. Tree, History,
recovery and authorization evidence concern original data and primitives,
not outcomes of the staged checker. -/
structure Source (p : Interpreters) (mode : ReceiptMode) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (sprout : Option (SproutReady scope)) (result : Accepted) : Prop where
  scope_eq : result.checked.scope = scope
  receipts_eq : result.receipts = rows
  accepted : ∃ before cursor receivedAt, SourceWith mode p.sha p.blake before cursor receivedAt result
  preparedFold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared
  sigops : SigopsEvidence scope rows
  ironwoodRecovery : ∃ prim, Ironwood.Source prim scope rows result.completion.ironwoodRecovered
  saplingRecovery : Sapling.Source scope rows result.completion.recovered
  trees : ∀ native, SourceReceiptCompletion scope.prepared (mode.jobs scope) rows 0 native →
    NoteSource p scope.prepared scope.commitments.projection native ∧
    SaplingSource p scope.prepared scope.commitments.projection native ∧
    SproutAgreement sprout native result.completion
  authorization : AuthorizationSource p.blake mode scope rows
  script : ScriptEvidence p.blake scope rows
  joinSplit : JoinSplitSource p scope rows
  history : HistorySource p.blake scope result

private theorem HeaderSource.checked {hash checked} (source : HeaderSource hash checked) :
    checkHeader hash checked.scope = .ok checked := by
  obtain ⟨scope, combined⟩ := checked
  cases rule : scope.selected.headerRoot <;> simp only [HeaderSource, rule] at source
  case historyAndAuthorization =>
    obtain ⟨parent, digest, retained, rfl, agrees, header⟩ := source
    rw [Zcash.Commitments.HistoryAuthorization.Spec.combine_eq agrees] at header ⊢
    simp [checkHeader, rule, retained, header]
  all_goals subst combined; simp [checkHeader, rule]

private theorem mapId (f : α → β) (value : Id α) : f <$> value = f value := rfl

private theorem Source.fold {p mode scope rows sprout result} (source : Source p mode scope rows sprout result) :
    ∃ native, SourceReceiptCompletion scope.prepared (mode.jobs scope) rows 0 native ∧
      result.completion = { native with sprout := result.completion.sprout, trace := result.completion.trace } := by
  obtain ⟨_, _, _, _, _, fold, _⟩ := source.accepted
  simpa only [Accepted.prepared, source.scope_eq, source.receipts_eq] using fold

/-- An independent successful receipt fold rules out the local Sprout path's
terminal native refusal without assuming any finisher result. -/
theorem Source.noSproutRefusal {p mode scope rows sprout result}
    (source : Source p mode scope rows sprout result) :
    checkSproutRefusalFor mode scope rows = .ok () := by
  obtain ⟨_, fold, _⟩ := source.fold
  have no := fold.finishFacts.2
  cases last : rows.getLast? <;> simp [checkSproutRefusalFor, last, no]

@[no_expose] def boundModel (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) (sprout : Option (SproutReady scope)) :
    Except Error { result : Accepted // result.checked.scope = scope } :=
  MixedBlockValidation.finishBoundM (m := Id) mode (Blake2b256.Batch.ideal p.blake) (HistoryStaged.idealExchange p.blake)
    (NoteTreeStaged.idealExchange p.sinsemilla) (SaplingTreeStaged.idealExchange p.pedersen)
    job noteJob scope rows sprout

set_option maxHeartbeats 1500000 in
/-- Independent accepted-source and primitive facts establish the exact result
of the production staged checker for every admissible pair of ABI jobs. -/
theorem Source.bound {p mode scope rows sprout result}
    (h : Source p mode scope rows sprout result) {job noteJob : Nat}
    (historyABI : job < HistoryStaged.jobBound) (treeABI : noteJob < 2 ^ 64) :
    boundModel p mode job noteJob scope rows sprout = .ok ⟨result, h.scope_eq⟩ := by
  obtain ⟨_, _, _, preparation, headerSource, _, _⟩ := h.accepted
  rw [h.scope_eq] at preparation
  have blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes := preparation.admission.shape.1
  obtain ⟨actionBytes, outputBytes⟩ :=
    treeExtents preparation.commitments.projection preparation.binding.2.1 h.preparedFold
  obtain ⟨native, fold, completionEq⟩ := h.fold
  obtain ⟨noteSource, saplingSource, sproutSource⟩ := h.trees native fold
  obtain ⟨windows, parent, next, windowsEq, historyPlan, parentEval, nextEval, parentFit, nextFit⟩ := h.history.plans
  obtain ⟨noteInputs, notePreflight, noteEval⟩ := noteSource.complete blockSize actionBytes
  obtain ⟨saplingInput, saplingPreflight, saplingEval⟩ := saplingSource.complete blockSize outputBytes
  obtain ⟨inventory, joinSplit⟩ := h.joinSplit.checked
  have ⟨foldEq, notFailed⟩ := fold.finishFacts
  let notes : NoteFinalization := ⟨windows, noteInputs, native⟩
  obtain ⟨prim, recoverIronwood⟩ := h.ironwoodRecovery
  have recovered : result.completion.recovered = native.recovered := by
    have same := congrArg Completion.recovered completionEq
    exact same
  have recoveredIronwood : result.completion.ironwoodRecovered = native.ironwoodRecovered := by
    have same := congrArg Completion.ironwoodRecovered completionEq
    exact same
  have notesEq : MixedBlockValidation.planNotesFor mode scope rows = .ok notes := by
    cases last : rows.getLast? <;>
      simp [MixedBlockValidation.planNotesFor, windowsEq, notePreflight, NoteTreeValidation.failedAppendFor, notFailed,
        MixedBlockValidation.saplingRefusedFor, last, CheckedHistory.readCompletionFor, foldEq, h.sigops.checked,
        ← recoveredIronwood, ← recovered, recoverIronwood.checked, h.saplingRecovery.checked, notes,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  let ideal := Blake2b256.Batch.ideal p.blake
  have ideal_eq : Blake2b256.Batch.ideal p.blake = ideal := rfl
  have truth := Blake2b256.Batch.ideal_truthful p.blake
  have header : checkHeaderM (m := Id) ideal job scope = .ok result.checked := by
    rw [checkHeaderM_truthful p.blake _ truth]
    exact h.scope_eq ▸ HeaderSource.checked headerSource
  have saplingRun := SaplingTreeValidation.prepare_run_ideal p.pedersen (saplingContext noteJob scope)
    treeABI scope.prepared scope.commitments.projection saplingInput saplingPreflight
  rw [saplingEval] at saplingRun
  have noteRun := NoteTreeValidation.prepare_run_ideal p.sinsemilla (noteContext noteJob scope)
    treeABI scope.prepared scope.commitments.projection noteInputs native notePreflight
  rw [noteEval] at noteRun
  have modern : MixedBlockValidation.checkModernForM (m := Id) mode ideal job scope rows = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [MixedBlockValidation.checkModernForM, checkModernFor, localMode, pure] using h.authorization.modern
    | false =>
      simpa [MixedBlockValidation.checkModernForM, localMode] using
        SaplingAuthorization.checkM_complete p.blake ideal truth job scope.commitments.projection rows
          (by simpa [checkModernFor, localMode] using h.authorization.modern)
  have v4 : MixedBlockValidation.checkV4ForM (m := Id) mode ideal job scope rows = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [MixedBlockValidation.checkV4ForM, checkV4For, localMode, pure] using h.authorization.legacy
    | false =>
      simpa [MixedBlockValidation.checkV4ForM, checkV4For, localMode,
        SaplingV4.checkM_refines p.blake ideal truth] using h.authorization.legacy
  have joined := (JoinSplitPlan.checkM_eq_pure Sha256.hash p.blake joinSplitSha ideal
    (Sha256.Batch.ideal_truthful _) truth job scope.prepared scope.commitments.projection
    rows (JoinSplitPlan.budget_of_source p.blake preparation.commitments.projection blockSize)).trans joinSplit
  have script := (ScriptExecution.checkM_eq_pure p.blake ideal truth job scope.commitments.projection
    scope.prepared rows).trans h.script.checked
  have planned : planHistory result.checked notes result.completion = .ok parent := by
    simp [planHistory, h.scope_eq, notes, historyPlan, Except.mapError]
  have parentRun := HistoryStaged.run_ideal historyABI parentFit
  have nextRun := HistoryStaged.run_ideal historyABI nextFit
  rw [parentEval] at parentRun
  rw [nextEval] at nextRun
  have compare : compareSapling native native.sapling = .ok native := by
    cases native; simp [compareSapling]
  have noteRun' : NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange p.sinsemilla)
      (noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) = .ok (.ok native) := noteRun
  have accepted : (⟨⟨scope, result.checked.combined⟩, rows, result.completion, result.after⟩ : Accepted) = result := by
    obtain ⟨⟨resultScope, combined⟩, resultReceipts, completion, after⟩ := result
    cases h.scope_eq
    cases h.receipts_eq
    rfl
  simp [boundModel, MixedBlockValidation.finishBoundM, MixedBlockValidation.withHistoryPlanM, bind, ExceptT.bind,
    ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    ExceptT.pure, pure, mapId, ideal_eq, header, saplingRun, notesEq, modern, script, v4, joined, noteRun', compare,
    sproutSource.checked, planned, parentRun, nextRun, Except.mapError, accepted]

/-- Source success for the shared native/local receipt checker. -/
theorem Source.finishForM_ideal {p mode scope rows sprout result}
    (source : Source p mode scope rows sprout result) {job noteJob : Nat}
    (historyABI : job < HistoryStaged.jobBound) (treeABI : noteJob < 2 ^ 64) :
    finishForM (m := Id) mode (Blake2b256.Batch.ideal p.blake) (HistoryStaged.idealExchange p.blake)
      (NoteTreeStaged.idealExchange p.sinsemilla) (SaplingTreeStaged.idealExchange p.pedersen)
      job noteJob scope rows sprout = .ok result := by
  change (boundModel p mode job noteJob scope rows sprout).map Subtype.val = .ok result
  rw [source.bound historyABI treeABI]
  rfl

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
