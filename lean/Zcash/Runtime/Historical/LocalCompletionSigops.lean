module

public import Zcash.Runtime.Historical.WorkerCompletionSource
public import Zcash.Runtime.Historical.LocalCompletionEconomics
public import Zcash.Runtime.Historical.LocalSourceHistory
import all Zcash.Runtime.Historical.LocalSourceHistory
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
structure BeforeHistory (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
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

structure SigopsPrefix (p : Interpreters) (mode : ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) (sprout : SproutReady scope)
    (completed : Completion) extends BeforeHistory p mode job noteJob scope rows sprout completed where
  history : HistoryBeforeInstall p scope notes.selected header.combined completed

/-- An installation failure is either the very first installer guard or a
reached economic rule. Its reason is independent of the installed result. -/
inductive InstallerRefusal (p : Zcash.Validation.Historical.Prepared) (completed : Completion) : RejectReason → Prop where
  | sigops : Zcash.Types.maxBlockSigops < completed.sigops → InstallerRefusal p completed .sigops
  | economic {reason} : EconomicRefusal p completed reason → InstallerRefusal p completed reason

theorem InstallerRefusal.run {prepared completed reason} (source : InstallerRefusal prepared completed reason) :
    acceptPrepared prepared completed = .error reason := by
  cases source with
  | sigops excess => exact acceptPrepared_sigops_refusal excess
  | economic bad => exact bad.check

private theorem install_refusal {prepared completed reason} (shape : completedHistory prepared completed = .ok completed.history)
    (source : InstallerRefusal prepared completed reason) :
    CheckedHistory.install prepared completed completed.history = .error (.rejected reason) := by
  have same : { completed with history := completed.history } = completed := by cases completed; rfl
  unfold CheckedHistory.install
  rw [same]
  simp [shape, source.run, bind, Except.bind, Except.mapError]

set_option maxHeartbeats 1500000 in
/-- A reached independent failure is lowered only after both selected MMR
phases and the exact installed history shape check. -/
theorem BeforeHistory.install_refuses {p mode job noteJob scope rows sprout completed reason}
    (reached : BeforeHistory p mode job noteJob scope rows sprout completed)
    (source : HistoryBeforeInstall p scope reached.notes.selected reached.header.combined completed)
    (abi : job < HistoryStaged.jobBound) (bad : InstallerRefusal scope.prepared completed reason) :
    boundModel p mode job noteJob scope rows (some sprout) = .error (.completion reason) := by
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
  have last : Plan.eval p.blake next = .ok (.error (.rejected reason)) := by
    change Plan.eval p.blake (CheckedHistory.nextPlan (scope.prepared.before.height + 1) source.retained source.candidate >>=
      fun built => .done (CheckedHistory.install scope.prepared completed built)) = _
    rw [Plan.eval_bind, source.newEval]
    change Except.ok (CheckedHistory.install _ _ _) = _
    rw [install_refusal source.shape bad]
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

theorem SigopsPrefix.refuses {p mode job noteJob scope rows sprout completed}
    (reached : SigopsPrefix p mode job noteJob scope rows sprout completed)
    (abi : job < HistoryStaged.jobBound) (excess : Zcash.Types.maxBlockSigops < completed.sigops) :
    boundModel p mode job noteJob scope rows (some sprout) = .error (.completion .sigops) :=
  reached.toBeforeHistory.install_refuses reached.history abi (.sigops excess)

set_option maxHeartbeats 1500000 in
/-- Pre-NU5 selected final commitments fail at history planning, before a
history request or installer is reached. The commitment reason is not a
claim that retained history is missing or that service failed. -/
theorem BeforeHistory.commitment_refuses {p mode job noteJob scope rows sprout completed}
    (reached : BeforeHistory p mode job noteJob scope rows sprout completed)
    (agreement : reached.header.combined.all (fun value => completed.blockCommitment == some value) = true)
    (bad : OriginalCommitmentMismatch scope.prepared completed.sapling.root) :
    boundModel p mode job noteJob scope rows (some sprout) = .error (.completion .commitment) := by
  obtain ⟨guard, cause⟩ := bad.check (combined := completed.blockCommitment)
  have scheduled : planHistory reached.header reached.notes completed = .error (.completion .commitment) := by
    unfold planHistory
    rw [reached.scopeBound]
    simp only [CheckedHistory.planCompleted, agreement, require, ↓reduceIte, bind, Except.bind, guard, Bool.false_eq_true]
    cases rule : scope.prepared.effective.headerRoot <;> cases kept : scope.prepared.before.history <;>
      simp [rule, kept, historyFailure, Except.mapError] at cause ⊢
  have notePlan := reached.notesPlan
  unfold NotesBeforeInstall at notePlan
  simp [boundModel, MixedBlockValidation.finishBoundM, withHistoryPlanM, checkModernForM, checkV4ForM, checkNoAttachment,
    reached.modernAbsent, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, pure,
    reached.headerChecked, reached.saplingRun, notePlan, reached.modernRows, reached.script, reached.legacyRows,
    reached.joins, reached.noteRun, reached.compare, reached.sproutSelected, scheduled, Except.mapError, mapId]

/-- At the finalization seam the selected first cause is either a source
commitment mismatch or a reached source-invalid installer rule. -/
inductive FinalizationRefusal {p mode job noteJob scope rows sprout completed}
    (prior : BeforeHistory p mode job noteJob scope rows sprout completed) : RejectReason → Prop where
  | commitment : prior.header.combined.all (fun value => completed.blockCommitment == some value) = true →
      OriginalCommitmentMismatch scope.prepared completed.sapling.root → FinalizationRefusal prior .commitment
  | install {reason} : HistoryBeforeInstall p scope prior.notes.selected prior.header.combined completed →
      InstallerRefusal scope.prepared completed reason → FinalizationRefusal prior reason

theorem FinalizationRefusal.run {p mode job noteJob scope rows sprout completed}
    {prior : BeforeHistory p mode job noteJob scope rows sprout completed} {reason}
    (source : FinalizationRefusal prior reason) (abi : job < HistoryStaged.jobBound) :
    boundModel p mode job noteJob scope rows (some sprout) = .error (.completion reason) := by
  cases source with
  | commitment agreement bad => exact prior.commitment_refuses agreement bad
  | install history bad => exact prior.install_refuses history abi bad

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Commitments.History
open Zcash.Validation.Historical.CheckedHistory (PoolRoots candidateLeafForRoots nextPlan)
open Zcash.Validation.Historical.HistoryStaged (PlanGeometry)
open Zcash.Primitives.Blake2b256 (hash)
open WorkerCompletion (AppendSource sourceWindows)

set_option maxHeartbeats 1500000 in
/-- Derive the two reached MMR phase shapes from the same independent scoped
ancestry and leaf source as the positive route. Installed balances and
funding are not inputs; both MMR phases can lead to any installer result. -/
theorem HistorySource.beforeInstall {p : Zcash.Chain.Historical.Branch.Interpreters}
    {scope : MixedBlockValidation.Prepared} {completed : Completion} {after : State} {combined}
    (source : HistorySource scope.prepared completed after) (blake : p.blake = hash)
    (header : SourceHeaderCommitment scope.prepared completed.sapling.root completed.blockCommitment)
    (history : SourceHistoryHandoff scope.prepared after)
    (agree : combined.all (fun value => completed.blockCommitment == some value) = true) :
    Nonempty (WorkerCompletion.HistoryBeforeInstall p scope (sourceWindows scope.prepared) combined completed) := by
  obtain ⟨windows, old, candidate, retained, selected, oldOk, oldEval, made, newEval⟩ := source.localTree
  have chosen : windows = sourceWindows scope.prepared := Except.ok.inj (selected.symm.trans source.windows.checked)
  subst windows
  obtain ⟨_, leaves, front, parent, edge⟩ := source.transition
  obtain ⟨prior, priorOk, priorEval⟩ := parent.planned
  have sameOld : prior = old := Except.ok.inj (priorOk.symm.trans oldOk)
  subst prior
  have sameFront : front = retained := Except.ok.inj (priorEval.symm.trans oldEval)
  subst retained
  let prepared := scope.prepared
  let windows := sourceWindows prepared
  have nextFit : HistoryStaged.PlanGeometry hash .next HistoryStaged.maxRounds
      (nextPlan (prepared.before.height+1) front candidate) := by
    change (match windows.next with | none => _ | some _ => _) at edge
    change candidateLeafForRoots prepared (PoolRoots.ofCompletion completed) windows.next = .ok candidate at made
    cases picked : windows.next with
    | none =>
      rw [picked] at made
      have absent : none = candidate := Except.ok.inj made
      rw [← absent]
      exact .done
    | some window =>
      rw [picked] at edge made
      by_cases reset : window.start = scope.prepared.before.height+1
      · have first : AppendSource hash scope.prepared completed window Frontier.empty [] after := by
          simpa only [reset, ↓reduceIte] using edge
        exact nextGeometry first (SourceFrontier.empty hash window.epoch) emptyCapacity
          (by simp only [prepared, reset, ↓reduceIte]) made
      · have later : SourceFrontier hash window.epoch leaves front ∧
            AppendSource hash scope.prepared completed window front leaves after := by
          simpa only [reset, ↓reduceIte] using edge
        exact nextGeometry later.2 later.1 (retainedCapacity parent)
          (by simp only [prepared, reset, ↓reduceIte]) made
  let step (retained : Frontier) : Plan (Except CheckedHistory.Error State) :=
    (nextPlan (prepared.before.height+1) retained candidate).bind
      (fun built => .done (CheckedHistory.install prepared completed built))
  let planned := old.bind (fun retained => .done (step retained))
  have completedShape : completedHistory prepared completed = .ok completed.history := by
    simpa only [source.stored] using history.checked source.stored
  have planEq : CheckedHistory.planCompleted prepared windows completed combined = .ok planned := by
    simp [CheckedHistory.planCompleted, prepared, windows, agree, header.checked, completedShape, oldOk,
      CheckedHistory.candidateLeaf, made, require, bind, Except.bind, Except.mapError, pure, Except.pure, planned, step]
  have nextEq : Plan.eval hash planned = .ok (step front) := by
    change Plan.eval hash (old >>= fun retained => .done (step retained)) = _
    rw [Plan.eval_bind, priorEval]
    rfl
  refine ⟨⟨old,front,candidate,agree,header.checked,completedShape,oldOk,by rwa [blake],made,by rwa [blake],?_,?_⟩⟩
  · intro plan supplied
    have same : planned = plan := Except.ok.inj (planEq.symm.trans supplied)
    rw [← same, blake]
    exact geometryBind (m := 0) (retainedGeometry parent oldOk) (fun _ _ => PlanGeometry.done)
  · intro plan next supplied evaluated
    have same : planned = plan := Except.ok.inj (planEq.symm.trans supplied)
    rw [blake] at evaluated ⊢
    have exactNext : step front = next := Except.ok.inj (nextEq.symm.trans (same.symm ▸ evaluated))
    rw [← exactNext]
    exact geometryBind (m := 0) nextFit (fun _ _ => PlanGeometry.done)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
