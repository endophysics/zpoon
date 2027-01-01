module
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.HistoryExec

public import Zcash.Runtime.NU8HistoricalFinishModel
public import Zcash.Runtime.NU8HistoricalFinishDigests
public import Zcash.Runtime.NU8HistoricalFinishHistorySource
public import Zcash.Runtime.NU8HistoricalFinishTreeSource
public import Zcash.Runtime.NU8HistoricalFinishReceipts
public import Zcash.Runtime.NU8HistoricalFinishReceiptSource
public import Zcash.Runtime.NU8HistoricalFinishAuthorizationSource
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

/-- Pure finish facts for an already assembled receipt vector and its fold.
Note preflights are about inclusive tree geometry and bounded counts; no
staged success, provider delivery or Script capture replay is assumed. -/
structure Source (m : Meaning) (mode : ReceiptMode)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (result : Accepted)
    (folded : Completion := result.completion) : Prop where
  scope_eq : result.checked.scope = scope
  receipts_eq : result.receipts = receipts
  header : HeaderSource Blake2b256.Model.hash result.checked
  sigops : SigopsSource scope receipts
  ironwoodRecovery : Ironwood.Source m.recovery scope receipts folded.ironwoodRecovered
  saplingRecovery : Sapling.Source scope receipts folded.recovered
  orchard : NoteSource m scope.prepared scope.commitments.projection folded
  sapling : SaplingSource m scope.prepared scope.commitments.projection folded
  authorization : AuthorizationSource mode scope receipts
  joinSplit : JoinSplitSource m scope receipts
  history : HistorySource scope result

/-- The guarded finisher also needs the selected fold and the actual
allocated coordinates. The local producer establishes these separately. -/
structure Inputs (m : Meaning) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (result : Accepted)
    (folded : Completion := result.completion) : Prop
    extends Source m mode scope receipts result folded where
  fold : SourceReceiptCompletion scope.prepared (mode.jobs scope) receipts 0 folded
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

/-- The compatibility fold has the exact selected writer form. Restore the
local frontier and trace, leaving every other completion field unchanged. -/
inductive SproutSource (scope : MixedBlockValidation.Prepared) :
    Option (SproutReady scope) → Completion → Completion → Prop where
  | compatibility (c) : SproutSource scope none c c
  | selected {ready folded}
      (writer : sproutNativeCurrent ready.result = some folded.sprout)
      (trace : folded.trace = ready.result.nativeTrace) :
      SproutSource scope (some ready) folded
        {folded with sprout := ready.result.current, trace := ready.result.trace}

theorem SproutSource.complete {scope sprout folded result} (source : SproutSource scope sprout folded result) :
    selectSprout sprout folded = .ok result := by
  cases source with
  | compatibility => rfl
  | selected writer trace => simp [selectSprout, compareSprout, writer, trace]

set_option maxHeartbeats 1500000 in
/-- The guarded finish returns the original accepted occurrence from its
independent source checks, including the selected Sprout writer binding. -/
theorem Inputs.selectedWithSprout (h : Inputs m mode job noteJob scope receipts result folded)
    (sprout : SproutSource scope picked folded result.completion)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes)
    (script : ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job scope.commitments.projection
      scope.prepared receipts = .ok ()) :
    model m mode job noteJob scope receipts picked = .ok result := by
  obtain ⟨windows, parent, next, windowsEq, historyPlan, parentEval, nextEval, parentFit, nextFit⟩ := h.history.plans
  obtain ⟨noteInputs, notePreflight, noteEval⟩ := h.orchard.complete
  obtain ⟨saplingInput, saplingPreflight, saplingEval⟩ := h.sapling.complete
  obtain ⟨inventory, joinSplit⟩ := h.joinSplit.checked
  have ⟨foldEq, notFailed⟩ := h.fold.finishFacts
  let notes : NoteFinalization := ⟨windows, noteInputs, folded⟩
  have notesEq : planNotesFor mode scope receipts = .ok notes := by
    cases last : receipts.getLast? <;>
      simp [planNotesFor, windowsEq, notePreflight, NoteTreeValidation.failedAppendFor, notFailed,
        saplingRefusedFor, last, CheckedHistory.readCompletionFor, foldEq, h.sigops.checked,
        h.ironwoodRecovery.checked, h.saplingRecovery.checked, notes, bind, Except.bind, pure, Except.pure, Except.mapError]
  have header : checkHeaderM (m := Id) ConcreteBlake.exchange job scope = .ok result.checked := by
    rw [checkHeaderM_truthful Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth]
    exact h.scope_eq ▸ headerChecked h.header
  have saplingRun := SaplingTreeValidation.prepare_run_ideal m.pedersen (saplingContext noteJob scope)
    h.treeJob scope.prepared scope.commitments.projection saplingInput saplingPreflight
  rw [saplingEval] at saplingRun
  have noteRun := NoteTreeValidation.prepare_run_ideal m.sinsemilla (noteContext noteJob scope)
    h.treeJob scope.prepared scope.commitments.projection noteInputs folded notePreflight
  rw [noteEval] at noteRun
  have modern : checkModernForM (m := Id) mode ConcreteBlake.exchange job scope receipts = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [checkModernForM, checkModernFor, localMode, pure] using h.authorization.modern
    | false =>
      simpa [checkModernForM, localMode] using
        SaplingAuthorization.checkM_complete Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth
          job scope.commitments.projection receipts
          (by simpa [checkModernFor, localMode] using h.authorization.modern)
  have v4 : checkV4ForM (m := Id) mode ConcreteBlake.exchange job scope receipts = .ok () := by
    cases localMode : mode.localSapling with
    | true => simpa [checkV4ForM, checkV4For, localMode, pure] using h.authorization.legacy
    | false =>
      simpa [checkV4ForM, checkV4For, localMode,
        SaplingV4.checkM_refines Blake2b256.Model.hash ConcreteBlake.exchange ConcreteBlake.exchange_truth] using h.authorization.legacy
  obtain ⟨_, original⟩ := h.joinSplit.original
  have joined := (JoinSplitPlan.checkM_eq_pure Sha256.hash Blake2b256.Model.hash joinSplitSha ConcreteBlake.exchange
    (Sha256.Batch.ideal_truthful _) ConcreteBlake.exchange_truth job scope.prepared scope.commitments.projection
    receipts (JoinSplitPlan.budget_of_source Blake2b256.Model.hash original blockSize)).trans joinSplit
  have planned : planHistory result.checked notes result.completion = .ok parent := by
    simp [planHistory, h.scope_eq, notes, historyPlan, Except.mapError]
  have parentRun := HistoryStaged.run_concrete h.historyJob parentFit
  have nextRun := HistoryStaged.run_concrete h.historyJob nextFit
  rw [parentEval] at parentRun
  rw [nextEval] at nextRun
  have compare : compareSapling folded folded.sapling = .ok folded := by
    cases folded; simp [compareSapling]
  have noteRun' : NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange m.sinsemilla)
      (noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) = .ok (.ok folded) :=
    noteRun
  have accepted : (⟨⟨scope, result.checked.combined⟩, receipts, result.completion, result.after⟩ : Accepted) = result := by
    obtain ⟨⟨resultScope, combined⟩, resultReceipts, completion, after⟩ := result
    cases h.scope_eq
    cases h.receipts_eq
    rfl
  simp [model, finishForM, finishBoundM, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont,
    ExceptT.pure, pure, mapId, header, saplingRun, notesEq, modern, script, v4, joined, noteRun', compare,
    sprout.complete, planned, parentRun, nextRun, Except.mapError, Except.map, accepted]

/-- Compatibility schedules use the original fold without a local override. -/
theorem Inputs.selected (h : Inputs m mode job noteJob scope receipts result)
    (blockSize : scope.commitments.projection.block.rawSize ≤ Zcash.Types.maxBlockBytes)
    (script : ScriptExecution.checkM (m := Id) ConcreteBlake.exchange job scope.commitments.projection
      scope.prepared receipts = .ok ()) :
    model m mode job noteJob scope receipts = .ok result :=
  h.selectedWithSprout (.compatibility _) blockSize script

end Zcash.Runtime.NU8Capacity.HistoricalFinish
