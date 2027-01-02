import Zcash.Validator.Historical.DecisionDomain
import Zcash.Validator.Historical.Correspondence
import Zcash.Runtime.Historical.LocalLateDispatch

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay WorkerAuthorization WorkerPreparation

/-- For any fresh dedicated-local check on the independent readback domain,
absence of an allowed successor excludes a checked return. Unlike
`validate_no_allowed`, this broader exclusion does not force the error
category or assert that an interrupted host returns at all. -/
theorem no_allowed_excludes_checked {memory sdk root h i s x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (meaning : ParentRead path.state x.source)
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    ¬ ∃ r t, validate h x 1 s = .ok (.ok r) t := by
  rintro ⟨r,t,actual⟩
  obtain ⟨selected⟩ := current.selection
  obtain ⟨checked,ran⟩ := validate_worker_checked current received actual
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  exact no ⟨(recorded checked).after,LocalSource.allowed_of_checked_authorized selected ran
    meaning.sprout meaning.note meaning.history invariant LocalSource.actionReaderSound⟩

/-- Storage and cleanup at one issued check. This does not claim that a
check stops, succeeds, or meets any consensus or stage condition. The
storage obligation is for the bytes at the actual reached failure, and the
cleanup obligation is for reached IO exceptions only. -/
def DecisionDispatchHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context t →
    let c := parentController i path
    let raw := LocalSource.candidate x.source
    (∃ job, LocalSource.IssueAt i.provider job t) ∧
    LocalSource.DispatchCleanup i.provider (configured i.provider false false) c raw t ∧
    ∀ f u, attemptWith i.provider (i.generation + 1) (configured i.provider false false) c raw t =
        .ok (.error f) u →
      RefusalRows i x path f context spool failed u

/-- The selected worker's reached checker gate (or actual IO exception)
after successful preparation of this input on the retained parent. -/
def PreparedDispatchReadback (p : Providers) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (f : Failure) : Prop :=
  ∃ (c : Controller) (s : World), c.active.state = parent ∧
    LocalSource.PreparedDispatchFailure p (configured p false false) c (LocalSource.candidate input) scope s f

/-- The reached partition for the open host contract. A late certificate
identifies the original source obligation; the remaining alternative names
a reached checker gate or IO exception without asserting source invalidity. -/
inductive ReachedDecisionFailure (sdk : Deployment) (providers : Providers) (parent : State)
    (input : Input) (commitments : MixedBlockCommitments.Result) : Failure → Prop where
  | preparation {reason} : LocalSource.PreparationConsensus reason →
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason →
      ReachedDecisionFailure sdk providers parent input commitments (.prepare reason)
  | late {scope f} : LocalSource.Preparation parent input scope →
      LocalSource.LateInvalid sdk providers parent input f →
      PreparedDispatchReadback providers parent input scope f →
      ReachedDecisionFailure sdk providers parent input commitments f
  | otherPrepared {scope f} : LocalSource.Preparation parent input scope →
      ¬ LocalSource.LateInvalid sdk providers parent input f →
      PreparedDispatchReadback providers parent input scope f →
      ReachedDecisionFailure sdk providers parent input commitments f

private theorem stops (f : Failure) :
    Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked := by
  unfold Selection.classify
  split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide)

set_option maxHeartbeats 1000000 in
/-- No allowed source successor forces a public stop on the independent
domain. In the prepared branch, dispatch totality and success readback
eliminate the checked return. No earlier stage success, sigops bound,
selected cause, or expected checker answer is needed. The theorem preserves
the real public error (which need not be a semantic rejection in the
residual branch), and the actual live state and retained paths. -/
theorem validate_no_allowed_dispatch {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f, out = .error (checkError 1 f) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
      ReachedDecisionFailure sdk i.provider path.state x.source commitments f) := by
  classical
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  apply validatedStop (reason := ReachedDecisionFailure sdk i.provider path.state x.source commitments)
    current received _ finalize
  intro u spool failed ctx t lock started
  obtain ⟨⟨job,issue⟩,cleanup,rows⟩ := host u spool failed ctx t lock started
  rcases domain.prepare_cases invariant with ⟨scope,prep⟩ | ⟨reason,semantic,stopped⟩
  · obtain ⟨result,v,ran,gate⟩ := LocalSource.attempt_returns_reached (limit := i.generation + 1) cleanup
    cases result with
    | ok checked =>
      exact (no ⟨(recorded checked).after,LocalSource.allowed_of_checked_authorized selected ⟨t,v,ran⟩
        parent.sprout parent.note parent.history invariant LocalSource.actionReaderSound⟩).elim
    | error f =>
      refine ⟨f,v,ran,rows f v ran,?_,(stops f).1,(stops f).2⟩
      let c := parentController i path
      obtain ⟨_,u,_,advance,audit⟩ := issue.issue
      obtain ⟨b,issued,_⟩ := WorkerAttempt.backend_issue_at advance audit
      have digests := (issuedLocalDigests (p := WorkerLocalExecution.interpretations)
        selected.startup.localHash rfl rfl ⟨t,u,issued⟩).configured i.provider false false
      have prepared := domain.toDecisionFrame.prepareAt (c := c) (x := x.source) invariant digests rfl rfl u
      rw [(domain.toDecisionFrame.preparation_iff invariant).mp prep] at prepared
      obtain ⟨_,next,_⟩ := LocalSource.header_policy_of_source invariant.profile domain.deployment.1 domain.deployment.2.1.1
      have eligible : i.provider.rejectsNextEra c.active.state = false := by
        simp [c, Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
          ExecutionConfig.deployment, domain.deployment.2.2]
      have reached : PreparedDispatchReadback i.provider path.state x.source scope f := ⟨c,t,rfl,
        gate.preparedFailure (Nat.lt_succ_self _) eligible selected.startup.action selected.startup.sprout issued prepared⟩
      by_cases source : LocalSource.LateInvalid sdk i.provider path.state x.source f
      · exact .late prep source reached
      · exact .otherPrepared prep source reached
  · obtain ⟨_,v,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
      (c := parentController i path) selected invariant stopped (Nat.lt_succ_self _) issue
    exact ⟨_,v,ran,rows _ v ran,.preparation semantic stopped,(stops _).1,(stops _).2⟩

/-- Once an independent prepared scope is known, a public stop on the
open host contract identifies its reached post-preparation gate. This is
structural readback, not a claim that the error is a semantic rejection. -/
theorem validate_prepared_no_allowed_dispatch {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prepared : LocalSource.Preparation path.state x.source scope)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f,
      out = .error (checkError 1 f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
      PreparedDispatchReadback i.provider path.state x.source scope f) := by
  refine (validate_no_allowed_dispatch current received domain parent host finalize no).weaken ?_
  rintro _ _ ⟨j,f,out,live,refusal,reached⟩
  cases reached with
  | preparation _ failed =>
    have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    have ran := (domain.toDecisionFrame.preparation_iff invariant).mp prepared
    rw [failed] at ran
    cases ran
  | late prep _ reached | otherPrepared prep _ reached =>
    cases prepared.eq prep
    exact ⟨j,f,out,live,refusal,reached⟩

open WorkerAttempt WorkerCompletion WorkerScriptReplay

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Domain of the old commitment, funding and balance decision. Neither
agreement with the claimed commitment, funding, nor any balance rule is
assumed. History and the installer input need to be supplied only if the
commitment agrees. The original component schedules bind counts and trees
before any of these decisions. -/
structure OrdinaryFinalizationSupply (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop where
  historical : scope.prepared.effective.headerRoot ≠ .historyAndAuthorization
  retained : scope.prepared.effective.headerRoot = .parentHistory →
    scope.prepared.before.history.isSome = true
  stages : ∀ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat), MixedBlockValidation.prepareSprout scope = .ok ready →
    job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound →
    ∃ (completed : Completion) (prior : BeforeHistory Concrete p.receiptMode job noteJob
        scope rows.finishedRows ready completed),
      completed.sigops = (LocalSource.sigopsPlan scope).total ∧
      prior.header.combined.all (fun value => completed.blockCommitment == some value) = true ∧
      (expectedCommitment scope.prepared completed.sapling.root completed.blockCommitment = true →
        Nonempty (HistoryBeforeInstall Concrete scope prior.notes.selected prior.header.combined completed) ∧
        ∃ coinbase, BeforeFunding scope.prepared completed coinbase)

/-- Original, positively reached refusal on the ordinary-sigops
finalization domain. The certificate identifies the selected complete
prefix and the original failed rule, not just its error category. -/
structure OrdinaryFinalizationFailure (p : Providers) (scope : MixedBlockValidation.Prepared)
    (reason : RejectReason) : Prop where
  rule : reason = .commitment ∨ reason = .funding ∨ reason = .amount
  reached : ∃ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat) (completed : Completion)
    (prior : BeforeHistory Concrete p.receiptMode job noteJob scope rows.finishedRows ready completed),
      completed.sigops = (LocalSource.sigopsPlan scope).total ∧ FinalizationRefusal prior reason

private theorem OrdinaryFinalizationSupply.decide {p scope} (supply : OrdinaryFinalizationSupply p scope)
    {rows : LocalOriginalRows.Realization p scope} {ready : MixedBlockValidation.SproutReady scope} {job noteJob}
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (historyABI : job < HistoryStaged.jobBound) (treeABI : noteJob < NoteTree.Wire.jobBound) :
    ScriptExecution.checkM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal Concrete.blake) job
      scope.commitments.projection scope.prepared rows.finishedRows = .ok () ∧
    ((∃ bound, boundModel Concrete p.receiptMode job noteJob scope rows.finishedRows (some ready) = .ok bound) ∨
      ∃ reason, boundModel Concrete p.receiptMode job noteJob scope rows.finishedRows (some ready) =
        .error (.completion reason) ∧ OrdinaryFinalizationFailure p scope reason) := by
  obtain ⟨completed,prior,count,agreement,remaining⟩ := supply.stages rows ready job noteJob sprouted historyABI treeABI
  refine ⟨prior.script,?_⟩
  cases hc : expectedCommitment scope.prepared completed.sapling.root completed.blockCommitment with
  | false =>
    have bad : FinalizationRefusal prior .commitment :=
      .commitment agreement (OriginalCommitmentMismatch.of_check supply.historical supply.retained hc)
    exact .inr ⟨_,bad.run historyABI,⟨.inl rfl,rows,ready,job,noteJob,completed,prior,count,bad⟩⟩
  | true =>
    obtain ⟨⟨history⟩,coinbase,funding⟩ := remaining hc
    cases checked : acceptPrepared scope.prepared completed with
    | ok child =>
      exact .inl ⟨_,by rw [prior.boundModel_install history historyABI, checked]; rfl⟩
    | error reason =>
      have economics := EconomicRefusal.of_error funding checked
      have rule : reason = .funding ∨ reason = .amount := by
        cases economics
        · exact .inl rfl
        · exact .inr rfl
      have bad : FinalizationRefusal prior reason := .install history (.economic economics)
      exact .inr ⟨_,bad.run historyABI,⟨.inr rule,rows,ready,job,noteJob,completed,prior,count,bad⟩⟩

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ordinary_finalization_attempt {sdk p c input scope phgr groth keys s job limit}
    (selected : LocalSource.StartupSelection sdk p)
    (earlier : LocalSource.LatePrefix sdk p c.active.state input scope phgr groth)
    (keysAt : p.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (supply : OrdinaryFinalizationSupply p scope)
    (room : c.generation < limit) (host : LocalSource.FinishIssueAt p job s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s
      (fun out _ => (∃ ok, out = .ok ok) ∨ ∃ reason,
        out = .error (.finish (.completion reason)) ∧ OrdinaryFinalizationFailure p scope reason) := by
  obtain ⟨issuedHost⟩ := host
  obtain ⟨b, issued, issuedJob⟩ := backend_issue_at issuedHost.advance issuedHost.auditRef
  let x := LocalSource.candidate input
  let live := configured p false false b
  let physical := issuedHost.capture
  have opened : Returned (backend p) b := ⟨s,issuedHost.issuedWorld,issued⟩
  have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
  have prepared := prepare_at_local (p := Concrete) (b := live) (s := issuedHost.issuedWorld) (c := c) (x := input)
    earlier.prior.preparation.prepare earlier.prior.preparation.rawSize digests
  have era := earlier.prior.eraCheck selected
  have eligible := selected_era_from_preparation earlier.prior.preparation.prepare era
  obtain ⟨ready,sprouted⟩ := earlier.prior.sproutCheck
  obtain ⟨token,authorized⟩ := LocalSource.action_at selected earlier.prior earlier.action
  have formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx := by
    intro tx ht
    have facts := earlier.prior.preparation.transactions tx (earlier.prior.preparation.original.binding.2.1 ▸ ht)
    exact ⟨facts.2.1,facts.2.2.1⟩
  obtain ⟨rows⟩ := LocalOriginalRows.realize selected.startup selected.script earlier.prior.preparation.original
    earlier.prior.era formats earlier.trees earlier.rows
  have verdicts : p.state.verdicts = true := by rw [selected.startup.state]; rfl
  have trees : p.state.trees = true := by rw [selected.startup.state]; rfl
  obtain ⟨base, route, authorizedRows, receipts, noteJob⟩ :=
    physical.authorize (rows := rows) (original := x.receipts) (replay := false) issued verdicts selected.challenge era rfl
  let capture := physical.capture rows.signedRows
  let calls := completedCalls p.state (callsFor p base.blake capture physical.rounds physical.identifier rows.signedRows)
    rows.finishedRows
  have receiptEq : calls.receipts = rows.finishedRows := receipts
  have idEq : calls.noteJob = physical.identifier := noteJob
  have jobEq : live.job = job + 1 := (configured_job p false false b).trans issuedJob
  have captureSource := WorkerScriptDelivery.Captured.ofLocalState (job := job+1)
    (scope := scope) (fallback := base.blake) (rounds := physical.rounds) (noteJob := physical.identifier)
    verdicts rows.scriptCheck physical.cells capture rfl (fun _ h => h)
  have aligned := LocalDelivery.InProcess.ofIssuedLocal (p := Concrete) (capture := capture)
    (rounds := physical.rounds) (noteJob := physical.identifier) (rows := rows.signedRows) (finished := rows.finishedRows)
    opened route selected.startup.localHash rfl rfl rfl rfl trees verdicts
  have scriptTurn : PositiveAt (Indexed physical.cells capture 0) (Indexed physical.cells capture 0)
      (ScriptExecution.checkM calls.blake (job+1) scope.commitments.projection scope.prepared calls.receipts)
      (ScriptExecution.checkM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal Concrete.blake) (job+1)
        scope.commitments.projection scope.prepared calls.receipts) := by
    rw [receiptEq]
    exact captureSource.turn.2.1
  have turns := (aligned.primitiveTurns (Indexed physical.cells capture 0) (Indexed physical.cells capture 0)
    (job+1) scope).toTurns scriptTurn
  rw [← selected.startup.receiptMode] at turns
  have mode : p.actionMode.receiptMode p.localSapling.isSome = p.receiptMode := rfl
  have noRefusal : MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope calls.receipts = .ok () :=
    (congrArg (MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope) receiptEq).trans
      (LocalSource.realizedNoSproutRefusal rows)
  obtain ⟨script,decision⟩ := supply.decide (rows := rows) sprouted issuedHost.historyABI physical.note.abi
  have scriptOk : ScriptExecution.checkM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal Concrete.blake) (job+1)
      scope.commitments.projection scope.prepared calls.receipts = .ok () := by rwa [receiptEq]
  obtain ⟨finish,finishes,negative,positive⟩ := turns.finishPreauthorizedAligned (token := token)
    selected.startup.action keysAt mode scriptOk noRefusal sapling.complete
  have entry : Indexed physical.cells capture 0 physical.finalWorld := physical.ready
  obtain ⟨w,finished,after⟩ := finishes physical.finalWorld entry
  have gate := (congrArg p.script.check receiptEq).trans rows.scriptCheck
  rcases decision with ⟨bound,ok⟩ | ⟨reason,bad,cause⟩
  · obtain ⟨out,outEq⟩ := positive bound (by rwa [receiptEq,idEq])
    rw [outEq] at finished
    have inspected : TransportAt (calls.inspect (.ok out.result)) () w physical.live :=
      captureSource.turn.2.2 out.result w after
    obtain ⟨z,inspection,_⟩ := inspected
    have sprout : (if p.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) =
        .ok (some ready) := by simp [selected.startup.sprout,sprouted]
    have finishEq : (Ironwood.finishLocalProofsM p.checkAction p.actionMode p.localSapling
        calls.blake calls.history calls.note calls.sapling live.job calls.noteJob scope calls.receipts (some ready)).run
        physical.finalWorld = .ok (.ok (.ok out)) w := by
      rw [jobEq, ← Ironwood.finishPreauthorizedM_eq token]
      exact finished
    have supplied : (live.authorize scope x.receipts).run issuedHost.issuedWorld =
        .ok (.ok calls) physical.finalWorld := authorizedRows
    obtain ⟨ok,checked,_⟩ := local_at (providers := p) (b := live) (c := c) (x := x)
      (scope := scope) (calls := calls) (token := token) (out := out)
      (s := issuedHost.issuedWorld) (u := issuedHost.issuedWorld) (v := physical.finalWorld) (w := w) (z := z)
      prepared sprout authorized supplied gate finishEq inspection
    have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by
      rw [selected.startup.action]
      rfl
    have chosen : (selectedChecker p live c x).run issuedHost.issuedWorld = .ok (.ok (.ok ok)) z := by
      simpa only [selectedChecker, dispatch, ↓reduceIte] using checked
    obtain ⟨last,reported⟩ := reportAttempt_returns (p := p) ok z
    exact ⟨_,last,attempt_at room eligible issued chosen reported,.inl ⟨ok,rfl⟩⟩
  · have outEq := negative (.completion reason) (by rwa [receiptEq,idEq])
    rw [outEq] at finished
    have inspected : TransportAt (calls.inspect (.error (.completion reason))) () w physical.live :=
      physical.inspectCompletion trees verdicts after
    obtain ⟨z,inspection,_⟩ := inspected
    have supplied : (live.authorize scope x.receipts).run issuedHost.issuedWorld =
        .ok (.ok calls) physical.finalWorld := authorizedRows
    have checked := selected_completion_error_at (p := p) (b := live) (c := c) (x := x) (calls := calls)
      (scope := scope) (ready := ready) (token := token) selected.startup.action selected.startup.sprout
      prepared sprouted authorized supplied gate (by simpa only [jobEq] using finished) inspection
    exact ⟨_,z,local_refusal_at room eligible issued (.inr checked),.inr ⟨reason,rfl,cause⟩⟩

/-- Independent availability of the issued primitive capture and mandatory
refusal rows, on the reached original check. No validator or finalizer return
is part of this contract. -/
def OrdinaryFinalizationHost (memory : Memory) (entry : WorkerReplay.World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context t →
    (∃ job, LocalSource.FinishIssueAt i.provider job t) ∧
    ∀ reason u, attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (LocalSource.candidate x.source) t =
          .ok (.error (.finish (.completion reason))) u →
      RefusalRows i x path (.finish (.completion reason)) context spool failed u

/-- With adequate reached service, a prepared ordinary-sigops candidate
with no allowed successor semantically rejects at a reached old commitment,
funding, or balance rule. Nothing assumes a particular failing rule or that
the other finalization rules hold. Earlier scope/authorization and original
component support are explicit: this is not a theorem for every error
represented by the historical facade. -/
theorem validate_prepared_ordinary_no_allowed {memory sdk root h i s x path scope phgr groth keys}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (earlier : LocalSource.LatePrefix sdk i.provider path.state x.source scope phgr groth)
    (keysAt : i.provider.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (ordinary : (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops)
    (support : OrdinaryFinalizationSupply i.provider scope)
    (parent : ParentRead path.state x.source)
    (host : OrdinaryFinalizationHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j r,
      out = .error (.rejected (.finish (.completion r))) ∧ OrdinaryFinalizationFailure i.provider scope r ∧
      (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.finish (.completion r))) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  refine (validatedStop (reason := fun f => ∃ r, f = .finish (.completion r) ∧
     OrdinaryFinalizationFailure i.provider scope r) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨out,v,ran,reached⟩ := ordinary_finalization_attempt (c := parentController i path)
      selected earlier keysAt sapling support (Nat.lt_succ_self _) issue
    rcases reached with ⟨ok,rfl⟩ | ⟨r,rfl,source⟩
    · exact (no ⟨(recorded ok).after,LocalSource.allowed_of_checked_authorized selected ⟨t,v,ran⟩
        parent.sprout parent.note parent.history invariant LocalSource.actionReaderSound⟩).elim
    · exact ⟨_,v,ran,rows r v ran,⟨r,rfl,source⟩,(stops _).1,(stops _).2⟩
  · rintro _ _ ⟨j,f,out,live,refused,r,rfl,source⟩
    rcases source.rule with rfl | rfl | rfl <;> exact ⟨j,_,out,source,ordinary,live,refused⟩

/-- An observed public semantic rejection in the ordinary finalization
domain has the same reached original rule. This direction uses independently
adequate positive service to exclude an allowed source successor. -/
theorem validate_ordinary_finalization_rejection_source {memory sdk root h i s t x path scope phgr groth keys f}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (earlier : LocalSource.LatePrefix sdk i.provider path.state x.source scope phgr groth)
    (keysAt : i.provider.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (ordinary : (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops)
    (support : OrdinaryFinalizationSupply i.provider scope)
    (parent : ParentRead path.state x.source)
    (host : OrdinaryFinalizationHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected f)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧ ∃ j r,
      f = .finish (.completion r) ∧ OrdinaryFinalizationFailure i.provider scope r ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f := by
  have no := rejected_excludes_allowed current received actual positive finalize
  obtain ⟨_,u,ran,j,r,rfl,source,_,live,refused⟩ := validate_prepared_ordinary_no_allowed current received
    earlier keysAt sapling ordinary support parent host finalize no
  obtain ⟨returned,world⟩ := EST.Out.ok.inj (actual.symm.trans ran)
  cases world
  have same := Error.rejected.inj (Except.error.inj returned)
  exact ⟨no,j,r,same,source,live,same.symm ▸ refused⟩

/-- Healthy completion and every no-successor dispatch use the same parent,
original bytes, and public command. Adequacy on the source-valid path is
the existing measured primitive storage/capture contract, not an assumed
successful run. Neither validity nor any negative case is supplied. -/
theorem validate_decision_partition {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ child r j, out = .ok r ∧ ValidatedAt memory sdk root h i j x path child r t) ∨
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
        ∃ j f, out = .error (checkError 1 f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
          ReachedDecisionFailure sdk i.provider path.state x.source commitments f) := by
  classical
  by_cases allowed : ∃ child, LocalSource.Allowed sdk path.state x.source child
  · obtain ⟨child,source⟩ := allowed
    exact (validate_complete current received source (positive child source) finalize).weaken
      (by rintro _ _ ⟨r,j,out,checked⟩; exact .inl ⟨child,r,j,out,checked⟩)
  · exact (validate_no_allowed_dispatch current received domain parent host finalize allowed).weaken
      (fun _ _ result => .inr ⟨allowed,result⟩)

/-- With both primitive contracts, no source successor is equivalent to an
actual public error. This deliberately does not strengthen `Error` to
`Error.rejected`: an open contract can have a prepared nonsemantic stop. -/
theorem validate_error_iff_no_allowed_dispatch {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∃ e t, validate h x 1 s = .ok (.error e) t) ↔
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) := by
  constructor
  · rintro ⟨e,t,failed⟩ ⟨child,source⟩
    obtain ⟨_,u,ran,r,j,rfl,_⟩ := validate_complete current received source (positive child source) finalize
    cases (EST.Out.ok.inj (failed.symm.trans ran)).1
  · intro no
    obtain ⟨_,t,ran,j,f,rfl,_⟩ := validate_no_allowed_dispatch current received domain parent host finalize no
    exact ⟨checkError 1 f,t,ran⟩

private theorem validate_rejection_dispatch_mapped {memory sdk root h i s t x path era commitments error}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected error)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧ checkError 1 error = .rejected error ∧
      ∃ j, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        ReachedDecisionFailure sdk i.provider path.state x.source commitments error := by
  have no := rejected_excludes_allowed current received actual positive finalize
  obtain ⟨_,u,ran,j,f,rfl,live,refusal,reached⟩ :=
    validate_no_allowed_dispatch current received domain parent host finalize no
  obtain ⟨out,same⟩ := EST.Out.ok.inj (ran.symm.trans actual)
  cases same
  have mapped := Except.error.inj out
  have origin : error = f := by
    by_cases budget : f = .attemptBudget
    · subst f
      cases mapped
    · have adapter : checkError 1 f = branchError f := by
        cases f <;> first | rfl | exact (budget rfl).elim
      exact (rejected_site (adapter.symm.trans mapped)).1
  cases origin
  exact ⟨no,mapped,j,live,refusal,reached⟩

/-- An actual public semantic rejection in the larger domain excludes
every source successor and identifies the reached dispatch partition. -/
theorem validate_rejection_dispatch_source {memory sdk root h i s t x path era commitments error}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected error)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      ∃ j, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        ReachedDecisionFailure sdk i.provider path.state x.source commitments error := by
  obtain ⟨no,_,reached⟩ := validate_rejection_dispatch_mapped current received domain parent host positive finalize actual
  exact ⟨no,reached⟩

private theorem originalAction_of_preauthorize {sdk p parent input scope error}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (domain : LocalOriginalFailuresAction.Domain scope input.raw)
    (actual : Ironwood.preauthorize p.checkAction p.actionMode scope = .error error) :
    LocalOriginalFailuresAction.Failure scope error := by
  rw [selected.startup.checkAction, selected.startup.action] at actual
  cases checked : Ironwood.LocalAuthorization.runFor true Ironwood.LocalDecision.check scope with
  | ok inventory =>
    obtain ⟨token,ok⟩ := selected_action_ready checked
    rw [ok] at actual
    cases actual
  | error stop =>
    rw [selected_action_error checked] at actual
    cases Except.error.inj actual
    exact LocalOriginalFailuresAction.Failure.of_runFor prep.original prep.fold prep.transactions domain checked

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
attribute [local simp] MonadExceptOf.throw Except.pure in
private theorem signature_binding {deployment prepared jobs calls receipts} :
    match bindReceipts prepared (.standalone deployment) jobs calls receipts with
    | .error e => ∀ tx label input, e ≠ .localSignatureInvalid tx label input
    | .ok bound => ∀ call native rev, BoundReceipt.signature call native rev ∈ bound →
        native = none ∧ call ∈ calls := by
  induction jobs generalizing calls receipts with
  | nil => cases calls <;> cases receipts <;> simp [bindReceipts]
  | cons job jobs ih =>
    by_cases signed : job.kind = .joinSplitSignature
    · cases calls with
      | nil => simp [bindReceipts, signed, throw, throwThe]
      | cons call calls =>
        by_cases same : call.job = job
        · by_cases revision : call.input.revision = signatureRevision prepared.era
          · cases tail : bindReceipts prepared (.standalone deployment) jobs calls receipts with
            | error error =>
              have earlier := ih (calls := calls) (receipts := receipts)
              rw [tail] at earlier
              simpa [bindReceipts, signed, same, revision, tail, Except.map] using earlier
            | ok bound =>
              have earlier := ih (calls := calls) (receipts := receipts)
              rw [tail] at earlier
              simp only [bindReceipts, signed, same, revision, ↓reduceDIte, ↓reduceIte, Except.map, tail, List.mem_cons]
              intro current native rev mem
              rcases mem with eq | mem
              · cases eq
                exact ⟨rfl,.inl rfl⟩
              · obtain ⟨rfl,atCalls⟩ := earlier current native rev mem
                exact ⟨rfl,.inr atCalls⟩
          · simp [bindReceipts, signed, same, revision, throw, throwThe]
        · simp [bindReceipts, signed, same, throw, throwThe, bind, Except.bind]
    · cases receipts with
      | nil => simp [bindReceipts, signed, throw, throwThe]
      | cons receipt receipts =>
        by_cases unsigned : receipt.sproutSignature = none
        · cases yes : successfulReceiptFor prepared job receipt with
          | false =>
            by_cases stopped : (receipts.isEmpty && failedReceiptFor job receipt) = true <;>
              simp [bindReceipts, signed, unsigned, yes, stopped, throw, throwThe, pure]
          | true =>
            have rest := ih (calls := calls) (receipts := receipts)
            cases tail : bindReceipts prepared (.standalone deployment) jobs calls receipts <;>
              simpa [bindReceipts, signed, unsigned, yes, tail, Except.map] using rest
        · simp [bindReceipts, signed, unsigned, throw, throwThe]

open JoinSplitPlan LocalOriginalFailuresJoinSplit in
private def signaturePrefix (deployment : Deployment) (era : Zcash.Upgrades.Historical.Era) :
    BoundReceipt era → Prop
  | .other .. => True
  | .signature auth native _ => native = none ∧ SignatureValid deployment era auth

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
private theorem first_invalid_signature {deployment era tx label input}
    (rows : List (BoundReceipt era))
    (bound : ∀ call native rev, BoundReceipt.signature call native rev ∈ rows → native = none)
    (failed : rows.findSome? (BoundReceipt.signatureError Ed25519Adapter.verify deployment era) =
      some (.localSignatureInvalid tx label input)) :
    ∃ before after call rev, rows = before ++ .signature call none rev :: after ∧
      (∀ row ∈ before, signaturePrefix deployment era row) ∧
      deployment.supports era = true ∧ ¬ SignatureValid deployment era call ∧
      JoinSplitPlan.Error.localSignatureInvalid tx label input =
        .localSignatureInvalid call.job.txIndex (deployment.adapter era).label call.input := by
  induction rows with
  | nil => cases failed
  | cons head tail ih =>
    have later (passed : BoundReceipt.signatureError Ed25519Adapter.verify deployment era head = none)
        (positive : signaturePrefix deployment era head) :
        ∃ before after call rev, head :: tail = before ++ .signature call none rev :: after ∧
          (∀ row ∈ before, signaturePrefix deployment era row) ∧
          deployment.supports era = true ∧ ¬ SignatureValid deployment era call ∧
          JoinSplitPlan.Error.localSignatureInvalid tx label input =
            .localSignatureInvalid call.job.txIndex (deployment.adapter era).label call.input := by
      obtain ⟨before,after,call,rev,ordered,earlier,rest⟩ :=
        ih (fun c n r h => bound c n r (List.mem_cons_of_mem _ h))
          (by simpa only [List.findSome?,passed] using failed)
      exact ⟨head :: before,after,call,rev,congrArg (head :: ·) ordered,
        fun row mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ positive) (earlier row),rest⟩
    cases head with
    | other => exact later rfl trivial
    | signature call native rev =>
      have noNative := bound call native rev List.mem_cons_self
      subst native
      cases support : deployment.supports era with
      | false => simp [List.findSome?, BoundReceipt.signatureError, support] at failed
      | true =>
        cases checked : (deployment.adapter era).verify call.input with
        | true =>
          simpa only [support] using later (by simp [BoundReceipt.signatureError, support, checked])
            ⟨rfl,(Ed25519Adapter.verify_eq_true_iff _ _).mp checked⟩
        | false =>
          have same : JoinSplitPlan.Error.localSignatureInvalid tx label input =
              .localSignatureInvalid call.job.txIndex (deployment.adapter era).label call.input := by
            simpa [List.findSome?, BoundReceipt.signatureError, support, checked] using failed.symm
          exact ⟨[],tail,call,rev,rfl,by simp,rfl,
            fun valid => Bool.noConfusion (checked.symm.trans ((Ed25519Adapter.verify_eq_true_iff _ _).mpr valid)),same⟩

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
/-- The selected JoinSplit signature is attached to the original indexed
transaction, key and signature spans, and the independent signing digest. -/
def OriginalJoinSplitSignature (sdk : Deployment) (scope : MixedBlockValidation.Prepared)
    (raw : ByteArray) (reason : JoinSplitPlan.Error) : Prop :=
  ∃ jobs proofs call, ∃ view : JoinSplitPlan.TransactionView, SignatureFailure sdk scope jobs proofs call ∧
    scope.commitments.projection.view.transactions[call.job.txIndex]? = some view.supported ∧
    view.authorization = some call.authorization ∧
    call.input.key = call.authorization.publicKey.extract raw ∧
    call.input.signature = call.authorization.signature.extract raw ∧
    SigningSource Sha256.hash Blake2b256.hash scope.prepared.era view call.input.message ∧
    reason = .localSignatureInvalid call.job.txIndex (sdk.adapter scope.prepared.era).label call.input

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
private theorem originalJoinSplitSignature_of_error {sdk parent source scope proofs jobs tx label input}
    (prep : LocalSource.Preparation parent source scope)
    (actual : MixedBlockValidation.localSignatureReceipts (.standalone sdk) scope proofs jobs =
      .error (.joinSplitInputs (.localSignatureInvalid tx label input))) :
    OriginalJoinSplitSignature sdk scope source.raw (.localSignatureInvalid tx label input) := by
  obtain ⟨inventory,planned⟩ := plan_completeWith Sha256.hash Blake2b256.hash scope.prepared prep.original.commitments.projection
  have fromBinding := signature_binding (deployment := sdk) (prepared := scope.prepared)
    (jobs := jobs) (calls := inventory.map TransactionCalls.authorization) (receipts := proofs)
  have normalized : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify (.standalone sdk)
      scope.prepared scope.commitments.projection proofs jobs = .error (.localSignatureInvalid tx label input) := by
    unfold MixedBlockValidation.localSignatureReceipts at actual
    cases checked : JoinSplitPlan.normalizeSignatures Ed25519Adapter.verify (.standalone sdk)
        scope.prepared scope.commitments.projection proofs jobs with
    | ok rows => simp [checked,Except.mapError] at actual
    | error reason =>
      have same : reason = .localSignatureInvalid tx label input := by simpa [checked,Except.mapError] using actual
      rw [same]
  unfold normalizeSignatures at normalized
  rw [authorizations_of_plan planned] at normalized
  cases associated : bindReceipts scope.prepared (.standalone sdk) jobs
      (inventory.map TransactionCalls.authorization) proofs with
  | error e =>
    rw [associated] at fromBinding
    have eq : e = .localSignatureInvalid tx label input := by simpa [associated, bind, Except.bind] using normalized
    exact (fromBinding tx label input eq).elim
  | ok rows =>
    rw [associated] at fromBinding
    let check := BoundReceipt.signatureError Ed25519Adapter.verify sdk scope.prepared.era
    have failed : rows.findSome? check = some (.localSignatureInvalid tx label input) := by
      cases verdict : rows.findSome? check with
      | none => simp [associated, check, verdict, bind, Except.bind, pure, Except.pure,
          LocalSignatureMode.deployment] at normalized
      | some e => simpa [associated, check, verdict, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, LocalSignatureMode.deployment] using normalized
    obtain ⟨before,after,call,rev,ordered,earlier,support,invalid,eq⟩ :=
      first_invalid_signature rows (fun c n r h => (fromBinding c n r h).1) failed
    have member := (fromBinding call none rev (by rw [ordered]; simp)).2
    obtain ⟨transaction,listed,atCall⟩ := List.mem_map.mp member
    subst call
    obtain ⟨view,pos,auth,key,sig,message⟩ := authorization_source prep.original.commitments.projection planned listed
    refine ⟨jobs,proofs,transaction.authorization,view,?_,pos,auth,key,sig,message,eq⟩
    exact ⟨inventory,before,after,rev,planned,⟨transaction,listed,rfl⟩,support,
      associated.trans (congrArg Except.ok ordered),fun row mem => by
        cases row <;> exact earlier _ mem,invalid⟩

/-- Independent representations for any prepared original on this input.
No authorization gate, verifier result or negative rule is selected. -/
def ActionReadbackDomain (parent : State) (input : Input) : Prop :=
  ∀ scope, LocalSource.Preparation parent input scope → LocalOriginalFailuresAction.Domain scope input.raw

/-- The state and JoinSplit signature families covered by the original
authorizer source readback. The remaining authorizer diagnostics are
not certified by this relation. -/
inductive OriginalAuthorizerCause (sdk : Deployment) (p : Providers)
    (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : Failure → Prop where
  | commitment : LocalSource.StateCommitmentFailure ⟨p.state,p.receiptMode,scope⟩ →
      OriginalAuthorizerCause sdk p scope raw (.prepare .headerCommitment)
  | joinSplitSignature {reason} : OriginalJoinSplitSignature sdk scope raw reason →
      OriginalAuthorizerCause sdk p scope raw (.finish (.joinSplitInputs reason))

/-- The actual selected gate, with independent original-source negatives
for Action preauthorization and the covered state/JoinSplit authorizer
families. The structural branches do not certify a failed source rule. -/
inductive PreparedRejectionReadback (sdk : Deployment) (p : Providers)
    (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : Failure → Prop where
  | action {error} : LocalOriginalFailuresAction.Failure scope error →
      LocalOriginalFailuresAction.OriginalOccurrence scope raw error →
      PreparedRejectionReadback sdk p scope raw (.localAction error)
  | authorizer {f} : OriginalAuthorizerCause sdk p scope raw f →
      PreparedRejectionReadback sdk p scope raw f
  | otherAuthorizer {f} : LocalSource.AuthorizerStop p scope [] f →
      PreparedRejectionReadback sdk p scope raw f
  | sprout {error} : MixedBlockValidation.prepareSprout scope = .error error →
      PreparedRejectionReadback sdk p scope raw (.finish error)
  | script : PreparedRejectionReadback sdk p scope raw (.finish (.scriptExecution .association))
  | finish {calls s result f} : LocalSource.FinishStop p calls s result f →
      PreparedRejectionReadback sdk p scope raw f

private theorem preparedRejection_of_dispatch {sdk p parent input scope f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (era : sdk.supports scope.prepared.era = true) (fields : LocalOriginalFailuresAction.Domain scope input.raw)
    (mapped : checkError 1 f = .rejected f) (reached : PreparedDispatchReadback p parent input scope f) :
    PreparedRejectionReadback sdk p scope input.raw f := by
  obtain ⟨c,s,_,dispatch⟩ := reached
  cases dispatch with
  | fault => cases mapped
  | gate issued _ gate =>
    cases gate with
    | sprout failed => exact .sprout failed
    | action _ failed =>
      have source := originalAction_of_preauthorize selected prep fields failed
      exact .action source (source.originalOccurrence prep.original.commitments.projection)
    | script => exact .script
    | finish _ _ _ _ _ stopped => exact .finish stopped
    | authorize _ _ failed =>
      have enabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
      have config : p.config.isNone = false := by simp [selected.startup.selected]
      have owner : p.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
      have eligible : p.checkEra scope = .ok () := by
        simp [Providers.checkEra, selected.startup.selected, ExecutionConfig.supportsEra,
          ExecutionConfig.deployment, era, pure, Except.pure]
      have stopped := LocalSource.authorizerStop_of_return ⟨_,_,issued⟩ enabled config owner eligible
        selected.startup.signatures failed
      cases stopped with
      | @state reason state =>
        cases reason with
        | commitment job reason =>
          cases reason with
          | mismatch => exact .authorizer (.commitment (LocalSource.StateCommitmentFailure.of_produce state))
          | _ => exact .otherAuthorizer (.state state)
        | _ => exact .otherAuthorizer (.state state)
      | signature chosen signed =>
        cases Option.some.inj (selected.startup.signatures.symm.trans chosen)
        rename_i reason
        cases reason with
        | localSignatureInvalid => exact .authorizer (.joinSplitSignature (originalJoinSplitSignature_of_error prep signed))
        | _ => exact .otherAuthorizer (.signature selected.startup.signatures signed)
      | proof proved => exact .otherAuthorizer (.proof proved)
      | residual produced proved signatures signed issued actual =>
        exact .otherAuthorizer (.residual produced proved signatures signed issued actual)

/-- Read the original gate of an observed public rejection without naming
the failed rule or assuming that any rejecting gate returns an error.
Operational errors are not inputs to this correspondence. -/
theorem validate_rejection_original_source {memory sdk root h i s t x path era commitments error}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (fields : ActionReadbackDomain path.state x.source)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected error)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      ∃ j, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        ReachedDecisionFailure sdk i.provider path.state x.source commitments error ∧
        ((∃ reason, error = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadback sdk i.provider scope x.source.raw error) := by
  obtain ⟨no,mapped,j,live,refusal,reached⟩ :=
    validate_rejection_dispatch_mapped current received domain parent host positive finalize actual
  refine ⟨no,j,live,refusal,reached,?_⟩
  have readback {scope} (prep : LocalSource.Preparation path.state x.source scope)
      (dispatch : PreparedDispatchReadback i.provider path.state x.source scope error) :
      PreparedRejectionReadback sdk i.provider scope x.source.raw error := by
    obtain ⟨selected⟩ := current.selection
    have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
    exact preparedRejection_of_dispatch selected prep (same.symm ▸ domain.deployment.2.2)
      (fields scope prep) mapped dispatch
  cases reached with
  | preparation semantic stopped => exact .inl ⟨_,rfl,semantic,stopped⟩
  | late prep _ dispatch | otherPrepared prep _ dispatch => exact .inr ⟨_,prep,readback prep dispatch⟩

end Zcash.Validator.Historical.Proofs
