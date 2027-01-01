import Zcash.Runtime.Historical.LocalSourceFailure
import Zcash.Runtime.Historical.LocalLateSupply
import Zcash.Runtime.Historical.LocalOriginalFailuresSapling
import Zcash.Runtime.Historical.LocalCompletionAligned
import Zcash.Runtime.Historical.LocalCompletionSigops
import Zcash.Runtime.Historical.WorkerScriptDelivery

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt WorkerScriptReplay
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open JoinSplitPlan (Ed25519Deployment)

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- The selected original plans and receipt inventory needed to enter the
late portion. No Sapling or final verdict is part of this premise. -/
structure LatePrefix (sdk : Ed25519Deployment) (p : Providers) (parent : State) (x : Input)
    (scope : MixedBlockValidation.Prepared) (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) : Prop where
  prior : AuthorizationPrefix sdk parent x scope
  action : LocalOriginalGates.ActionSource scope
  trees : LocalTrees.InputSource scope
  rows : LocalOriginalRows.Source sdk phgr groth scope
  selectedProofRoute : p.proofRoute = ⟨.standalone groth, .standalone phgr⟩

/-- A final sigop failure must be reached on the exact woven rows, with all
strictly earlier component effects bound independently. -/
def ExcessSigops (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat), MixedBlockValidation.prepareSprout scope = .ok ready →
    job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound →
    ∃ completed, Nonempty (WorkerCompletion.SigopsPrefix Concrete p.receiptMode job noteJob scope
      rows.finishedRows ready completed) ∧ Zcash.Types.maxBlockSigops < completed.sigops

/-- Independently reached negative facts for two late phases of the
selected local worker. This relation requires no successful top verdict and
makes no claims about stages downstream of its first fault. -/
inductive LateInvalid (sdk : Ed25519Deployment) (p : Providers) (parent : State) (x : Input) : Failure → Prop where
  | sapling {scope keys phgr groth job error} : LatePrefix sdk p parent x scope phgr groth →
      p.localSapling = some keys → SaplingGroth16.ReachedRefusal keys scope job error →
      LateInvalid sdk p parent x (localSaplingFailure (.authorization (.authorization job error)))
  | sigops {scope keys phgr groth} : LatePrefix sdk p parent x scope phgr groth →
      p.localSapling = some keys → SaplingGroth16.Source keys scope → ExcessSigops p scope →
      LateInvalid sdk p parent x (.finish (.completion .sigops))

theorem LateInvalid.consensus {sdk p parent x f} (source : LateInvalid sdk p parent x f) :
    classify f = .rejected := by
  cases source with
  | sapling _ _ bad => exact bad.consensus
  | sigops => rfl

private theorem realize {sdk p parent x scope phgr groth}
    (selected : StartupSelection sdk p) (late : LatePrefix sdk p parent x scope phgr groth) :
    Nonempty (LocalOriginalRows.Realization p scope) := by
  have formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx := by
    intro tx ht
    have facts := late.prior.preparation.transactions tx (late.prior.preparation.original.binding.2.1 ▸ ht)
    exact ⟨facts.2.1, facts.2.2.1⟩
  exact LocalOriginalRows.realize selected.startup selected.script late.prior.preparation.original late.prior.era
    formats late.trees late.rows

private theorem readyToFinish {sdk p scope phgr groth b replay s entry} {c : Controller} {x : Candidate}
    (selected : StartupSelection sdk p) (late : LatePrefix sdk p c.active.state x.source scope phgr groth)
    (opened : backend p entry = .ok b s) (physical : FinishCapture p s)
    (empty : suppliedRows p replay x.receipts = []) :
    ∃ rows : LocalOriginalRows.Realization p scope, ∃ base, b = withSproutGroth16 p base ∧
      let capture := physical.capture rows.signedRows
      let calls := completedCalls p.state (callsFor p base.blake capture physical.rounds physical.identifier rows.signedRows)
        rows.finishedRows
      ((configured p false replay b).authorize scope x.receipts).run s = .ok (.ok calls) physical.finalWorld ∧
      calls.receipts = rows.finishedRows ∧ calls.noteJob = physical.identifier := by
  obtain ⟨rows⟩ := realize selected late
  have verdicts : p.state.verdicts = true := by rw [selected.startup.state]; rfl
  obtain ⟨base, route, ran, receipts, noteJob⟩ :=
    physical.authorize (rows := rows) opened verdicts selected.challenge (late.prior.eraCheck selected) empty
  exact ⟨rows,base,route,ran,receipts,noteJob⟩

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The raw worker returns precisely the selected physical cause. Signatures
and proofs are checked against original public inputs, and sigops rejection
runs the same staged state installer without accepting any successor. -/
theorem late_invalid_attempt_for {sdk providers} {c : Controller} {x : Candidate} {f s job limit replay}
    (selected : StartupSelection sdk providers) (source : LateInvalid sdk providers c.active.state x.source f)
    (noExternal : suppliedRows providers replay x.receipts = []) (room : c.generation < limit)
    (host : FinishIssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c x) s
      (fun out _ => out = .error f ∧ classify f = .rejected) := by
  obtain ⟨issuedHost⟩ := host
  have historyABI := issuedHost.historyABI
  obtain ⟨b, issued, issuedJob⟩ := backend_issue_at issuedHost.advance issuedHost.auditRef
  let opened : Returned (backend providers) b := ⟨s,issuedHost.issuedWorld,issued⟩
  let physical := issuedHost.capture
  let live := configured providers false replay b
  have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured providers false replay
  have prepared {scope} (reached : AuthorizationPrefix sdk c.active.state x.source scope) :
      (prepareM live c x.source).run issuedHost.issuedWorld = .ok (.ok (.ok scope)) issuedHost.issuedWorld :=
    prepare_at_local (p := Concrete) (b := live) (s := issuedHost.issuedWorld) (c := c) (x := x.source)
      reached.preparation.prepare reached.preparation.rawSize laws
  have era {scope} (reached : AuthorizationPrefix sdk c.active.state x.source scope) :
      providers.rejectsNextEra c.active.state = false :=
    selected_era_from_preparation reached.preparation.prepare (reached.eraCheck selected)
  have consensus := source.consensus
  cases source with
  | @sapling scope keys phgr groth j error reached selectedKey bad =>
    obtain ⟨ready, sprouted⟩ := reached.prior.sproutCheck
    obtain ⟨token, authorized⟩ := action_at selected reached.prior reached.action
    obtain ⟨rows, base, route, real, receipts, id⟩ := readyToFinish selected reached issued physical noExternal
    have gate := (congrArg providers.script.check receipts).trans rows.scriptCheck
    have checked := selected_sapling_error_at selected.startup.action selected.startup.sprout selectedKey
      (prepared reached.prior) sprouted authorized real gate bad.checkLocal
    exact ⟨_,_,local_refusal_at room (era reached.prior) issued (.inr checked),rfl,consensus⟩
  | @sigops scope keys phgr groth reached selectedKey authorizedSapling bad =>
    obtain ⟨ready, sprouted⟩ := reached.prior.sproutCheck
    obtain ⟨token, authorized⟩ := action_at selected reached.prior reached.action
    obtain ⟨rows, base, route, real, receipts, id⟩ := readyToFinish selected reached issued physical noExternal
    let capture := physical.capture rows.signedRows
    let calls := completedCalls providers.state (callsFor providers base.blake capture physical.rounds physical.identifier
      rows.signedRows) rows.finishedRows
    have verdicts : providers.state.verdicts = true := by rw [selected.startup.state]; rfl
    have trees : providers.state.trees = true := by rw [selected.startup.state]; rfl
    have mode : providers.actionMode.receiptMode providers.localSapling.isSome = providers.receiptMode := by
      rw [selected.startup.action, selected.startup.receiptMode, selectedKey]; rfl
    have jobEq : live.job = job + 1 := (configured_job providers false replay b).trans issuedJob
    obtain ⟨completed, ⟨prior⟩, excess⟩ := bad rows ready (job + 1) physical.identifier sprouted historyABI physical.note.abi
    have script := WorkerScriptDelivery.Captured.ofLocalState (job := job + 1)
      (scope := scope) (fallback := base.blake) (rounds := physical.rounds) (noteJob := physical.identifier)
      verdicts rows.scriptCheck physical.cells capture rfl (fun _ h => h)
    have aligned := LocalDelivery.InProcess.ofIssuedLocal (p := Concrete) (capture := capture)
      (rounds := physical.rounds) (noteJob := physical.identifier) (rows := rows.signedRows) (finished := rows.finishedRows)
      opened route selected.startup.localHash rfl rfl rfl rfl trees verdicts
    have receiptEq : calls.receipts = rows.finishedRows := receipts
    have scriptTurn : WorkerCompletion.PositiveAt (Indexed physical.cells capture 0) (Indexed physical.cells capture 0)
        (ScriptExecution.checkM calls.blake (job+1) scope.commitments.projection scope.prepared calls.receipts)
        (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Concrete.blake) (job+1)
          scope.commitments.projection scope.prepared calls.receipts) := by
      rw [receiptEq]
      exact script.turn.2.1
    have turns := (aligned.primitiveTurns (Indexed physical.cells capture 0) (Indexed physical.cells capture 0)
      (job + 1) scope).toTurns scriptTurn
    rw [← selected.startup.receiptMode] at turns
    have noRefusal : MixedBlockValidation.checkSproutRefusalFor providers.receiptMode scope calls.receipts = .ok () :=
      (congrArg (MixedBlockValidation.checkSproutRefusalFor providers.receiptMode scope) receiptEq).trans
        (realizedNoSproutRefusal rows)
    have invalid := prior.refuses historyABI excess
    have model : WorkerCompletion.boundModel Concrete providers.receiptMode (job + 1) calls.noteJob scope
        calls.receipts (some ready) = .error (.completion .sigops) := by
      rwa [receiptEq, show calls.noteJob = physical.identifier from id]
    have beforeScript : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal Concrete.blake) (job+1)
        scope.commitments.projection scope.prepared calls.receipts = .ok () := by
      rw [receiptEq]
      exact prior.script
    have alignedFinish := turns.finishPreauthorizedError (token := token) selected.startup.action selectedKey mode
      beforeScript noRefusal authorizedSapling.complete model
    have entry : Indexed physical.cells capture 0 physical.finalWorld := physical.ready
    obtain ⟨w, finalError, captured⟩ := alignedFinish physical.finalWorld entry
    have inspected : TransportAt (calls.inspect (.error (.completion .sigops))) () w physical.live :=
      physical.inspectSigops trees verdicts captured
    obtain ⟨u, inspection, _⟩ := inspected
    have checked := selected_completion_error_at selected.startup.action selected.startup.sprout
      (prepared reached.prior) sprouted authorized real ((congrArg providers.script.check receiptEq).trans rows.scriptCheck)
        (by simpa only [jobEq] using finalError) inspection
    exact ⟨_,u,local_refusal_at room (era reached.prior) issued (.inr checked),rfl,consensus⟩

theorem late_invalid_attempt_at {sdk providers c input f s job limit}
    (selected : StartupSelection sdk providers) (source : LateInvalid sdk providers c.active.state input f)
    (room : c.generation < limit) (host : FinishIssueAt providers job s) :
    At (attemptWith providers limit (configured providers false false) c (candidate input)) s
      (fun out _ => out = .error f ∧ classify f = .rejected) :=
  late_invalid_attempt_for selected source rfl room host

/-- The same invocation cannot both check an original candidate and reach
this source rejection. The state and ordinal are fixed by the same run. -/
theorem checked_excludes_late_invalid {sdk providers c x f s t job limit replay} {ok : Checked c x}
    (selected : StartupSelection sdk providers)
    (noExternal : suppliedRows providers replay x.receipts = []) (room : c.generation < limit)
    (host : FinishIssueAt providers job s)
    (actual : attemptWith providers limit (configured providers false replay) c x s = .ok (.ok ok) t) :
    ¬ LateInvalid sdk providers c.active.state x.source f := by
  intro invalid
  obtain ⟨_, _, ran, rfl, _⟩ := late_invalid_attempt_for selected invalid noExternal room host
  rw [actual] at ran
  cases ran

end Zcash.Runtime.Historical.BranchProbe.LocalSource
