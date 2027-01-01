module

public import Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Runtime.Historical.WorkerCompletionSource
public import Zcash.Validation.Historical.LocalCompletionFailure
public import Zcash.Validation.Historical.LocalTreesProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.HistoryExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Commitments.History (Plan)

/-- Independent old and next MMR source plans for the exact interpreted
completion. Neither phase is assumed to return a validation failure. -/
structure HistoryBeforeInstall (p : Interpreters) (scope : MixedBlockValidation.Prepared)
    (windows : CheckedHistory.Selection) (combined : Option Zcash.Types.Hash32) (completed : Completion) where
  retainedPlan : Plan Zcash.Commitments.History.Frontier
  retained : Zcash.Commitments.History.Frontier
  candidate : Option (CheckedHistory.Window × Zcash.Commitments.History.Node)
  agreement : combined.all (fun value => completed.blockCommitment == some value) = true
  commitment : expectedCommitment scope.prepared completed.sapling.root completed.blockCommitment = true
  shape : completedHistory scope.prepared completed = .ok completed.history
  old : CheckedHistory.retainedPlan scope.prepared.before windows.retained = .ok retainedPlan
  oldEval : Plan.eval p.blake retainedPlan = .ok retained
  leaf : CheckedHistory.candidateLeaf scope.prepared completed windows.next = .ok candidate
  newEval : Plan.eval p.blake (CheckedHistory.nextPlan (scope.prepared.before.height + 1) retained candidate) = .ok completed.history
  parentGeometry : ∀ parent, CheckedHistory.planCompleted scope.prepared windows completed combined = .ok parent →
    HistoryStaged.PlanGeometry p.blake .parent HistoryStaged.maxRounds parent
  nextGeometry : ∀ parent next, CheckedHistory.planCompleted scope.prepared windows completed combined = .ok parent →
    Plan.eval p.blake parent = .ok next → HistoryStaged.PlanGeometry p.blake .next HistoryStaged.maxRounds next

/-- Exact selected fold and preflight, before any final state check. -/
@[no_expose] def NotesBeforeInstall (mode : ReceiptMode) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (notes : NoteFinalization) : Prop :=
  planNotesFor mode scope rows = .ok notes

/-- The state-check prefix contains only independently reached component
results. In particular it contains neither `Allowed`, a successful final
installer, nor an assumed error of the finisher. -/
structure SigopsPrefix (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) (sprout : SproutReady scope)
    (completed : Completion) where
  header : HeaderChecked
  notes : NoteFinalization
  sapling : TreeState
  inventory : JoinSplitPlan.Inventory
  modernTrees : Completion
  compared : Completion
  headerChecked : checkHeaderM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope = .ok header
  saplingRun : SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange p.pedersen)
    (saplingContext noteJob scope) (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok (.ok sapling)
  notesPlan : NotesBeforeInstall mode scope rows notes
  modernAbsent : mode.localSapling = true
  modernRows : rows.all (fun r => r.saplingAuthorization.isNone) = true
  legacyRows : rows.all (fun r => r.saplingV4Authorization.isNone) = true
  script : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope.commitments.projection
    scope.prepared rows = .ok ()
  joins : JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha (Blake2b256.Batch.ideal p.blake)
    job scope.prepared scope.commitments.projection rows = .ok inventory
  noteRun : NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange p.sinsemilla)
    (noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) = .ok (.ok modernTrees)
  compare : compareSapling modernTrees sapling = .ok compared
  sproutSelected : selectSprout (some sprout) compared = .ok completed
  scopeBound : header.scope = scope
  history : HistoryBeforeInstall p scope notes.selected header.combined completed

private theorem install_sigops {prepared completed} (shape : completedHistory prepared completed = .ok completed.history)
    (excess : Zcash.Types.maxBlockSigops < completed.sigops) :
    CheckedHistory.install prepared completed completed.history = .error (.rejected .sigops) := by
  have same : { completed with history := completed.history } = completed := by cases completed; rfl
  unfold CheckedHistory.install
  rw [same]
  simp [shape, acceptPrepared_sigops_refusal excess, bind, Except.bind, Except.mapError]

set_option maxHeartbeats 1500000 in
/-- The mathematical count reaches the actual pure staged state installer,
which reports the precise consensus category after both checked MMR phases. -/
theorem SigopsPrefix.refuses {p mode job noteJob scope rows sprout completed}
    (reached : SigopsPrefix p mode job noteJob scope rows sprout completed)
    (abi : job < HistoryStaged.jobBound) (excess : Zcash.Types.maxBlockSigops < completed.sigops) :
    boundModel p mode job noteJob scope rows (some sprout) = .error (.completion .sigops) := by
  let source := reached.history
  let finish (retained : Zcash.Commitments.History.Frontier) :=
    (CheckedHistory.nextPlan (scope.prepared.before.height + 1) retained source.candidate).bind
      (fun built => .done (CheckedHistory.install scope.prepared completed built))
  let parent := source.retainedPlan.bind (fun retained => .done (finish retained))
  let next := finish source.retained
  have planned : CheckedHistory.planCompleted scope.prepared reached.notes.selected completed reached.header.combined = .ok parent := by
    simp [CheckedHistory.planCompleted, source.agreement, source.commitment, source.shape, source.old, source.leaf,
      parent, finish, require, bind, Except.bind, pure, Except.pure, Except.mapError]
  have first : Plan.eval p.blake parent = .ok next := by
    change Plan.eval p.blake (source.retainedPlan >>= fun retained => .done (finish retained)) = _
    rw [Plan.eval_bind, source.oldEval]
    rfl
  have last : Plan.eval p.blake next = .ok (.error (.rejected .sigops)) := by
    change Plan.eval p.blake (CheckedHistory.nextPlan (scope.prepared.before.height + 1) source.retained source.candidate >>=
      fun built => .done (CheckedHistory.install scope.prepared completed built)) = _
    rw [Plan.eval_bind, source.newEval]
    change Except.ok (CheckedHistory.install _ _ _) = _
    rw [install_sigops source.shape excess]
  have parentRun := HistoryStaged.run_ideal abi (source.parentGeometry parent planned)
  have nextRun := HistoryStaged.run_ideal abi (source.nextGeometry parent next planned first)
  rw [first] at parentRun
  rw [last] at nextRun
  have scheduled : planHistory reached.header reached.notes completed = .ok parent := by
    simp [planHistory, reached.scopeBound, planned, Except.mapError]
  have notePlan := reached.notesPlan
  unfold NotesBeforeInstall at notePlan
  simp [boundModel, MixedBlockValidation.finishBoundM, withHistoryPlanM, checkModernForM, checkV4ForM, checkNoAttachment,
    reached.modernAbsent, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure,
    reached.headerChecked, reached.saplingRun, notePlan, reached.modernRows, reached.script, reached.legacyRows,
    reached.joins, reached.noteRun, reached.compare, reached.sproutSelected, scheduled, parentRun, nextRun,
    Except.mapError, historyFailure, mapId]

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
