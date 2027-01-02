import Zcash.Validator.Historical.DecisionDomain
import Zcash.Validator.Historical.Correspondence
import Zcash.Validator.Historical.Capacity
import Zcash.Runtime.Historical.LocalLateDispatch
import Zcash.Validator.Historical.PreparedSaplingProofs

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
  ∃ (c : Controller) (s t : World), c.active.state = parent ∧
    attemptWith p (c.generation + 1) (configured p false false) c (LocalSource.candidate input) s = .ok (.error f) t ∧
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

/-- The issued check of this live command, on its retained parent controller.
The same storage allocation fixes the entry and stop worlds of the attempt. -/
def DecisionAttemptPrefix (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) (entry stop : World) (f : Failure) : Prop :=
  ∃ start spool failed context, CommandLock memory h s start ∧
    Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context entry ∧
    (∃ job, LocalSource.IssueAt i.provider job entry) ∧
    attemptWith i.provider (i.generation + 1) (configured i.provider false false) (parentController i path)
      (LocalSource.candidate x.source) entry = .ok (.error f) stop

private inductive DecisionFailureAt (p : Providers) (c : Controller) (input : Input)
    (commitments : MixedBlockCommitments.Result) (entry : World) : Failure → Prop where
  | preparation {reason} : LocalSource.PreparationConsensus reason →
      MixedBlockValidation.prepareFromResult c.active.state commitments input.receivedAt = .error reason →
      DecisionFailureAt p c input commitments entry (.prepare reason)
  | prepared {scope f} : LocalSource.Preparation c.active.state input scope →
      LocalSource.PreparedDispatchFailure p (configured p false false) c (LocalSource.candidate input) scope entry f →
      DecisionFailureAt p c input commitments entry f

private theorem DecisionFailureAt.readback {sdk p c input commitments entry stop f}
    (reached : DecisionFailureAt p c input commitments entry f)
    (ran : attemptWith p (c.generation + 1) (configured p false false) c
      (LocalSource.candidate input) entry = .ok (.error f) stop) :
    ReachedDecisionFailure sdk p c.active.state input commitments f := by
  classical
  cases reached with
  | preparation semantic stopped => exact .preparation semantic stopped
  | prepared prep dispatch =>
    have readback : PreparedDispatchReadback p c.active.state input _ f := ⟨c,entry,stop,rfl,ran,dispatch⟩
    by_cases source : LocalSource.LateInvalid sdk p c.active.state input f
    · exact .late prep source readback
    · exact .otherPrepared prep source readback

private theorem stops (f : Failure) :
    Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked := by
  unfold Selection.classify
  split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide)

set_option maxHeartbeats 1000000 in
private theorem validate_no_allowed_dispatch_at {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f, out = .error (checkError 1 f) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧ ∃ entry stop,
        DecisionAttemptPrefix memory s h i x path entry stop f ∧
        DecisionFailureAt i.provider (parentController i path) x.source commitments entry f) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  apply validatedStop current received _ finalize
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
      obtain ⟨_,issuedWorld,_,advance,audit⟩ := issue.issue
      obtain ⟨b,issued,_⟩ := WorkerAttempt.backend_issue_at advance audit
      have digests := (issuedLocalDigests (p := WorkerLocalExecution.interpretations)
        selected.startup.localHash rfl rfl ⟨t,issuedWorld,issued⟩).configured i.provider false false
      have prepared := domain.toDecisionFrame.prepareAt (c := c) (x := x.source) invariant digests rfl rfl issuedWorld
      rw [(domain.toDecisionFrame.preparation_iff invariant).mp prep] at prepared
      obtain ⟨_,next,_⟩ := LocalSource.header_policy_of_source invariant.profile domain.deployment.1 domain.deployment.2.1.1
      have eligible : i.provider.rejectsNextEra c.active.state = false := by
        simp [c, Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
          ExecutionConfig.deployment, domain.deployment.2.2]
      exact ⟨t,v,⟨u,spool,failed,ctx,lock,started,⟨job,issue⟩,ran⟩,.prepared prep
        (gate.preparedFailure (Nat.lt_succ_self _) eligible selected.startup.action selected.startup.sprout issued prepared)⟩
  · obtain ⟨_,v,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
      (c := parentController i path) selected invariant stopped (Nat.lt_succ_self _) issue
    exact ⟨_,v,ran,rows _ v ran,⟨t,v,⟨u,spool,failed,ctx,lock,started,⟨job,issue⟩,ran⟩,.preparation semantic stopped⟩,
      (stops _).1,(stops _).2⟩

/-- No allowed source successor forces a public stop on the independent
domain, without assuming any failed diagnostic or any earlier stage success.
The stop retains the real public error and the actual live state. -/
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
  refine (validate_no_allowed_dispatch_at current received domain parent host finalize no).weaken ?_
  rintro _ _ ⟨j,f,out,live,refused,entry,stop,⟨_,_,_,_,_,_,_,ran⟩,atGate⟩
  exact ⟨j,f,out,live,refused,atGate.readback ran⟩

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

/-- Representation and component support for the pure staged completion
model on the exact woven rows. The model may return either result. No
successful installer, allowed child, selected diagnostic, or host verdict
is assumed. -/
def PreparedCompletionSupply (p : Providers) (scope : MixedBlockValidation.Prepared)
    (diagnostic : RejectReason → Prop) : Prop :=
  ∀ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat), MixedBlockValidation.prepareSprout scope = .ok ready →
    job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound →
    ScriptExecution.checkM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal Concrete.blake) job
      scope.commitments.projection scope.prepared rows.finishedRows = .ok () ∧
    ((∃ bound, boundModel Concrete p.receiptMode job noteJob scope rows.finishedRows (some ready) = .ok bound) ∨
      ∃ reason, boundModel Concrete p.receiptMode job noteJob scope rows.finishedRows (some ready) =
        .error (.completion reason) ∧ diagnostic reason)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem prepared_completion_attempt {sdk p c input scope s job limit diagnostic}
    (selected : LocalSource.StartupSelection sdk p)
    (prep : LocalSource.Preparation c.active.state input scope)
    (era : p.checkEra scope = .ok ())
    {ready : MixedBlockValidation.SproutReady scope} (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    {token : Ironwood.Preauthorized p.checkAction p.actionMode scope}
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (rows : LocalOriginalRows.Realization p scope)
    {keys} (keysAt : p.localSapling = some keys)
    (sapling : ∃ checked, SaplingGroth16.checkLocal keys scope = .ok checked)
    (supply : PreparedCompletionSupply p scope diagnostic)
    (room : c.generation < limit) (host : LocalSource.FinishIssueAt p job s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s
      (fun out _ => (∃ ok, out = .ok ok) ∨ ∃ reason,
        out = .error (.finish (.completion reason)) ∧ diagnostic reason) := by
  obtain ⟨issuedHost⟩ := host
  obtain ⟨b, issued, issuedJob⟩ := backend_issue_at issuedHost.advance issuedHost.auditRef
  let x := LocalSource.candidate input
  let live := configured p false false b
  let physical := issuedHost.capture
  have opened : Returned (backend p) b := ⟨s,issuedHost.issuedWorld,issued⟩
  have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
  have prepared := prepare_at_local (p := Concrete) (b := live) (s := issuedHost.issuedWorld) (c := c) (x := input)
    prep.prepare prep.rawSize digests
  have eligible := selected_era_from_preparation prep.prepare era
  have verdicts : p.state.verdicts = true := by rw [selected.startup.state]; rfl
  have trees : p.state.trees = true := by rw [selected.startup.state]; rfl
  obtain ⟨base, route, authorizedRows, receipts, noteJob⟩ :=
    physical.authorize (rows := rows) (original := x.receipts) (replay := false) issued verdicts selected.challenge era rfl
  let capture := physical.capture rows.signedRows
  let calls := completedCalls p.state (callsFor p base.blake capture physical.rounds physical.identifier rows.signedRows)
    rows.finishedRows
  have receiptEq : calls.receipts = rows.finishedRows := receipts
  have idEq : calls.noteJob = physical.identifier := noteJob
  have gate := (congrArg p.script.check receiptEq).trans rows.scriptCheck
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
  obtain ⟨script,decision⟩ := supply rows ready (job+1) physical.identifier
    sprouted issuedHost.historyABI physical.note.abi
  have scriptOk : ScriptExecution.checkM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal Concrete.blake) (job+1)
      scope.commitments.projection scope.prepared calls.receipts = .ok () := by rwa [receiptEq]
  obtain ⟨finish,finishes,negative,positive⟩ := turns.finishPreauthorizedAligned (token := token)
    selected.startup.action keysAt mode scriptOk noRefusal sapling
  have entry : Indexed physical.cells capture 0 physical.finalWorld := physical.ready
  obtain ⟨w,finished,after⟩ := finishes physical.finalWorld entry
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

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem prepared_sapling_attempt {sdk p c input scope s job limit keys error}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation c.active.state input scope)
    (era : p.checkEra scope = .ok ()) {ready : MixedBlockValidation.SproutReady scope}
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    {token : Ironwood.Preauthorized p.checkAction p.actionMode scope}
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (rows : LocalOriginalRows.Realization p scope) (keysAt : p.localSapling = some keys)
    (failed : SaplingGroth16.checkLocal keys scope = .error error)
    (room : c.generation < limit) (host : LocalSource.FinishIssueAt p job s) :
    ∃ t, attemptWith p limit (configured p false false) c (LocalSource.candidate input) s =
      .ok (.error (localSaplingFailure (.authorization error))) t := by
  obtain ⟨issuedHost⟩ := host
  obtain ⟨b,issued,_⟩ := backend_issue_at issuedHost.advance issuedHost.auditRef
  let x := LocalSource.candidate input
  let live := configured p false false b
  have opened : Returned (backend p) b := ⟨s,issuedHost.issuedWorld,issued⟩
  have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
  have prepared := prepare_at_local (p := Concrete) (b := live) (s := issuedHost.issuedWorld) (c := c) (x := input)
    prep.prepare prep.rawSize digests
  have verdicts : p.state.verdicts = true := by rw [selected.startup.state]; rfl
  obtain ⟨base, route, supplied, receipts, _⟩ := issuedHost.capture.authorize
    (rows := rows) (original := x.receipts) (replay := false) issued verdicts selected.challenge era rfl
  have checked := selected_sapling_error_at (x := x) selected.startup.action selected.startup.sprout keysAt
    prepared sprouted authorized supplied ((congrArg p.script.check receipts).trans rows.scriptCheck) failed
  exact ⟨_,local_refusal_at room (selected_era_from_preparation prep.prepare era) issued (.inr checked)⟩

private theorem ordinary_finalization_attempt {sdk p c input scope phgr groth keys s job limit}
    (selected : LocalSource.StartupSelection sdk p)
    (earlier : LocalSource.LatePrefix sdk p c.active.state input scope phgr groth)
    (keysAt : p.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (supply : OrdinaryFinalizationSupply p scope)
    (room : c.generation < limit) (host : LocalSource.FinishIssueAt p job s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s
      (fun out _ => (∃ ok, out = .ok ok) ∨ ∃ reason,
        out = .error (.finish (.completion reason)) ∧ OrdinaryFinalizationFailure p scope reason) := by
  obtain ⟨ready,sprouted⟩ := earlier.prior.sproutCheck
  obtain ⟨token,authorized⟩ := LocalSource.action_at selected earlier.prior earlier.action
  have formats : ∀ tx ∈ scope.prepared.block.transactions,
      SourceTransactionFormat scope.prepared.era tx ∧ SourceBranchAuthorization scope.prepared.era tx := by
    intro tx ht
    have facts := earlier.prior.preparation.transactions tx (earlier.prior.preparation.original.binding.2.1 ▸ ht)
    exact ⟨facts.2.1,facts.2.2.1⟩
  obtain ⟨rows⟩ := LocalOriginalRows.realize selected.startup selected.script earlier.prior.preparation.original
    earlier.prior.era formats earlier.trees earlier.rows
  have completion : PreparedCompletionSupply p scope (OrdinaryFinalizationFailure p scope) :=
    fun row _ _ _ sprout abi note => supply.decide (rows := row) sprout abi note
  exact prepared_completion_attempt selected earlier.prior.preparation (earlier.prior.eraCheck selected)
    sprouted authorized rows keysAt sapling.complete completion room host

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
successful run. The successful branch also carries the active rank, limits,
counters, and other continuation facts of that same validation. Neither
validity nor any negative case is supplied. -/
theorem validate_decision_partition {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ child r j, out = .ok r ∧ ValidatedAt memory sdk root h i j x path child r t ∧
        BudgetValidatedAt sdk h i j x path child 1 r) ∨
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
        ∃ j f, out = .error (checkError 1 f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
          ReachedDecisionFailure sdk i.provider path.state x.source commitments f) := by
  classical
  by_cases allowed : ∃ child, LocalSource.Allowed sdk path.state x.source child
  · obtain ⟨child,source⟩ := allowed
    refine (validate_positive_budget current received Nat.zero_lt_one source (positive child source) finalize).weaken ?_
    rintro _ _ ⟨r,j,out,live,checked⟩
    obtain ⟨edge,next,kept,spine,before,bytes,after,seen,wire,tips,_⟩ := checked.retained
    exact .inl ⟨child,r,j,out,
      ⟨edge,next,checked.rank,checked.parent,checked.bytes,checked.state,congrArg Path.state checked.active,
        live,kept,spine,before,bytes,after,seen,wire,checked.active,tips,checked.notices,source,
        checked.saved,checked.generation,checked.revision,checked.delivery⟩,
      checked⟩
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
      ∃ j entry stop, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        DecisionAttemptPrefix memory s h i x path entry stop error ∧
        DecisionFailureAt i.provider (parentController i path) x.source commitments entry error := by
  have no := rejected_excludes_allowed current received actual positive finalize
  obtain ⟨_,u,ran,j,f,rfl,live,refusal,entry,stop,execution,reached⟩ :=
    validate_no_allowed_dispatch_at current received domain parent host finalize no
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
  exact ⟨no,mapped,j,entry,stop,live,refusal,execution,reached⟩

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
  obtain ⟨no,_,j,_,_,live,refused,⟨_,_,_,_,_,_,_,ran⟩,atGate⟩ :=
    validate_rejection_dispatch_mapped current received domain parent host positive finalize actual
  exact ⟨no,j,live,refused,atGate.readback ran⟩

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

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
/-- The failed selected verifier equation at its original JoinSplit ordinal.
The observation retains the exact proof interval and the planned public input. -/
def OriginalJoinSplitProof (p : Providers) (scope : MixedBlockValidation.Prepared)
    (raw : ByteArray) (reason : JoinSplitPlan.Error) : Prop :=
  ∃ phgr groth call, p.proofRoute = ⟨.standalone groth,.standalone phgr⟩ ∧
    ReachedProof phgr groth scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) call ∧
    ProofCause call reason ∧ FailsProof phgr groth call ∧
    call.site ∈ SproutSource.fromOriginal scope.commitments.projection ∧
    call.job.txIndex = call.site.txIndex ∧ call.job.joinSplitIndex = call.site.joinSplitIndex ∧
    call.proofSpan = Description.proofSpan call.site.description ∧
    call.input.proof = call.proofSpan.extract raw ∧
    call.input.inputs = logicalInputs call.site.description call.hSig ∧
    call.input.packed = pack call.input.revision call.input.inputs.packingBytes ∧
    ∃ (view : JoinSplitPlan.TransactionView) (auth : Zcash.Transaction.JoinSplitAuthorization.AuthorizationView),
      scope.commitments.projection.view.transactions[call.job.txIndex]? = some view.supported ∧
      view.authorization = some auth ∧
      let offset := call.site.description.span.start
      call.hSig = Blake2b256.hash hSigPersonalization
        (raw.extract (offset + 208) (offset + 240) ++ raw.extract (offset + 48) (offset + 80) ++
          raw.extract (offset + 80) (offset + 112) ++ auth.publicKey.extract raw)

open Zcash.Primitives Zcash.Primitives.Historical JoinSplitPlan LocalOriginalFailuresJoinSplit in
private theorem originalJoinSplitProof_of_error {sdk p parent source scope reason}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent source scope)
    (failed : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) [] =
        .error reason)
    (semantic : LocalSource.joinSplitProofFault reason = true) :
    OriginalJoinSplitProof p scope source.raw reason := by
  obtain ⟨inventory,planned⟩ := plan_completeWith Sha256.hash Blake2b256.hash scope.prepared prep.original.commitments.projection
  have ran := failed
  rw [selected.proofRoute] at ran
  obtain ⟨call,reached,cause⟩ := LocalSource.joinSplitProof_of_normalize planned ran semantic
  have orderedPlan := reached
  obtain ⟨_,made,_,_,before,after,ordered,_,bad⟩ := orderedPlan
  cases Except.ok.inj (made.symm.trans planned)
  have member : call ∈ inventory.selectedProofCalls p.proofRoute := by
    rw [selected.proofRoute, ordered]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨tx,inInventory,filtered⟩ := List.mem_flatMap.mp member
  have inTx := (List.mem_filter.mp filtered).1
  obtain ⟨_,_,_,_,span,proof,_,_,_,_,bytes,packed⟩ :=
    proof_bytes_source prep.original.commitments.projection made inInventory inTx
  obtain ⟨site,statement,_,txIndex,jsIndex,authIndex⟩ := proof_source made inInventory inTx
  obtain ⟨view,atTx,auth,_,_,_⟩ := authorization_source prep.original.commitments.projection made inInventory
  obtain ⟨message,_,digest⟩ := proof_hSig_original prep.original.commitments.projection made inInventory inTx
  exact ⟨_,_,call,selected.proofRoute,reached,cause,bad,site,txIndex,jsIndex,span,proof,statement,
    packed.trans (congrArg (pack call.input.revision) bytes),view,_,authIndex.symm ▸ atTx,auth,
    digest.trans (congrArg (Blake2b256.hash hSigPersonalization) message)⟩

/-- Only the actual authorizer phase determines which original obligation
can be read. In a covered phase the corresponding diagnostic cannot fall
back to a structural case. In particular a residual service is not a
second way to certify an original JoinSplit signature or proof. -/
def OriginalAuthorizerCause (sdk : Deployment) (p : Providers)
    (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : LocalSource.AuthorizerStage → Failure → Prop
  | .state, .prepare .headerCommitment => LocalSource.StateCommitmentFailure ⟨p.state,p.receiptMode,scope⟩
  | .state, .finish (.scriptExecution (.script tx input cause)) =>
      LocalSource.StateScriptFailure ⟨p.state,p.receiptMode,scope⟩ tx input cause
  | .signature, .finish (.joinSplitInputs (.localSignatureInvalid tx label input)) =>
      OriginalJoinSplitSignature sdk scope raw (.localSignatureInvalid tx label input)
  | .proof, .finish (.joinSplitInputs reason) =>
      LocalSource.joinSplitProofFault reason = true → OriginalJoinSplitProof p scope raw reason
  | phase, f => LocalSource.AuthorizerStop p scope [] phase f

/-- The selected Sprout diagnostic identifies the exact original ordinal
and the absent eligible roots. `before` binds the preparation's anchor
table to the original retained parent. -/
structure OriginalSproutAnchor (parent : State) (scope : MixedBlockValidation.Prepared)
    (tx ordinal : Nat) : Prop where
  before : scope.prepared.before = parent
  missing : LocalSource.UnknownSproutAnchor scope tx ordinal

/-- Both root exclusions at the original wire description, on the actual
retained parent and a prefix of locally extended original JoinSplits. -/
theorem OriginalSproutAnchor.atOriginal {parent input scope tx ordinal}
    (source : OriginalSproutAnchor parent scope tx ordinal) (prep : LocalSource.Preparation parent input scope) :
    ∃ (before : List SproutSource.Occurrence) (site : SproutSource.Occurrence)
        (after : List SproutSource.Occurrence) (rows : List SproutConstruction.TraceRow)
        (first last : Zcash.Encoding.Fields.Cursor),
      SproutSource.fromOriginal scope.commitments.projection = before ++ site :: after ∧
      site.txIndex = tx ∧ site.joinSplitIndex = ordinal ∧
      site.description.Wire first last ∧ first.bytes = input.raw ∧
      SproutConstruction.TraceSource parent.sprout none ∅ before rows ∧
      parent.sprout.anchors[site.description.scalars.anchor]? = none ∧
      ∀ row ∈ rows, row.source.txIndex = tx → row.output.state.root ≠ site.description.scalars.anchor := by
  obtain ⟨before,site,after,rows,ordered,txAt,ordinalAt,wireSite,trace,prior,noOutput⟩ := source.missing
  obtain ⟨_,first,last,_,_,_,wire,bytes,_⟩ := wireSite.wire (SproutSource.mixed_wire prep.original.commitments.projection)
  rw [source.before] at trace prior
  exact ⟨before,site,after,rows,first,last,ordered,txAt,ordinalAt,wire,bytes,trace,prior,noOutput⟩

/-- Readback indexed by the exact controller and the actual attempt entry
and stop worlds. The intermediate worlds are linked by the real issue and
preparation; each gate carries only its own source diagnostics. -/
def PreparedRejectionReadbackAt (sdk : Deployment) (p : Providers) (c : Controller)
    (input : Input) (scope : MixedBlockValidation.Prepared) (entry stop : WorkerReplay.World)
    (stage : LocalSource.PreparedStage) (f : Failure) : Prop :=
  attemptWith p (c.generation + 1) (configured p false false) c (LocalSource.candidate input) entry =
    .ok (.error f) stop ∧
  ∃ (t u : WorkerReplay.World) (b : Backend Transport), backend p entry = .ok b t ∧
    (prepareM (configured p false false b) c input).run t = .ok (.ok (.ok scope)) u ∧
    LocalSource.PreparedGate p (configured p false false b) (LocalSource.candidate input) scope u stage f ∧
    match stage with
    | .sprout => ∃ tx ordinal, f = .finish (.sproutConstruction (.unknownAnchor tx ordinal)) ∧
        OriginalSproutAnchor c.active.state scope tx ordinal
    | .action => ∃ error, f = .localAction error ∧ LocalOriginalFailuresAction.Failure scope error ∧
        LocalOriginalFailuresAction.OriginalOccurrence scope input.raw error
    | .authorize => ∃ phase, LocalSource.AuthorizerStop p scope [] phase f ∧
        OriginalAuthorizerCause sdk p scope input.raw phase f
    | .script => False
    | .finish => ∃ calls world result, LocalSource.FinishStop p calls world result f

/-- Original-gate readback with the attempt coordinates abstracted.
Use `validate_rejection_original_source_at` to retain their connection
to the public command. -/
def PreparedRejectionReadback (sdk : Deployment) (p : Providers) (parent : State)
    (input : Input) (scope : MixedBlockValidation.Prepared) (stage : LocalSource.PreparedStage) (f : Failure) : Prop :=
  ∃ (c : Controller) (entry stop : WorkerReplay.World), c.active.state = parent ∧
    PreparedRejectionReadbackAt sdk p c input scope entry stop stage f

theorem PreparedRejectionReadbackAt.readback {sdk p c input scope entry stop stage f}
    (source : PreparedRejectionReadbackAt sdk p c input scope entry stop stage f) :
    PreparedRejectionReadback sdk p c.active.state input scope stage f :=
  ⟨c,entry,stop,rfl,source⟩

theorem PreparedRejectionReadback.sprout {sdk p parent input scope f}
    (source : PreparedRejectionReadback sdk p parent input scope .sprout f) :
    ∃ tx ordinal, f = .finish (.sproutConstruction (.unknownAnchor tx ordinal)) ∧
      OriginalSproutAnchor parent scope tx ordinal := by
  obtain ⟨_,_,_,rfl,_,_,_,_,_,_,_,original⟩ := source
  exact original

theorem PreparedRejectionReadback.action {sdk p parent input scope f}
    (source : PreparedRejectionReadback sdk p parent input scope .action f) :
    ∃ error, f = .localAction error ∧ LocalOriginalFailuresAction.Failure scope error ∧
      LocalOriginalFailuresAction.OriginalOccurrence scope input.raw error := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,original⟩ := source
  exact original

theorem PreparedRejectionReadback.authorizer {sdk p parent input scope f}
    (source : PreparedRejectionReadback sdk p parent input scope .authorize f) :
    ∃ phase, LocalSource.AuthorizerStop p scope [] phase f ∧ OriginalAuthorizerCause sdk p scope input.raw phase f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,original⟩ := source
  exact original

private theorem preparedRejectionAt_of_dispatch {sdk p c input scope entry stop f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation c.active.state input scope)
    (era : sdk.supports scope.prepared.era = true) (fields : LocalOriginalFailuresAction.Domain scope input.raw)
    (mapped : checkError 1 f = .rejected f)
    (ran : attemptWith p (c.generation + 1) (configured p false false) c (LocalSource.candidate input) entry =
      .ok (.error f) stop)
    (dispatch : LocalSource.PreparedDispatchFailure p (configured p false false) c (LocalSource.candidate input)
      scope entry f) :
    ∃ stage, PreparedRejectionReadbackAt sdk p c input scope entry stop stage f := by
  cases dispatch with
  | fault => cases mapped
  | @gate b t u stage _ issued prepared gate =>
    refine ⟨stage,ran,t,u,b,issued,prepared,gate,?_⟩
    cases gate with
    | @sprout e failed =>
      have kind : ∃ reason, e = .sproutConstruction reason := by
        unfold MixedBlockValidation.prepareSprout at failed
        cases computed : ConcreteSprout.prepare scope with
        | error reason => exact ⟨reason,(by simpa [computed,Except.mapError] using failed.symm)⟩
        | ok value => simp [computed,Except.mapError] at failed
      obtain ⟨e,rfl⟩ := kind
      cases e with
      | unknownAnchor => exact ⟨_,_,rfl,prep.original.binding.1,LocalSource.UnknownSproutAnchor.of_prepare failed⟩
      | _ => cases mapped
    | script => cases mapped
    | finish _ _ _ _ _ stopped => exact ⟨_,_,_,stopped⟩
    | action _ failed =>
      have source := originalAction_of_preauthorize selected prep fields failed
      exact ⟨_,rfl,source,source.originalOccurrence prep.original.commitments.projection⟩
    | authorize _ _ failed =>
      have enabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
      have config : p.config.isNone = false := by simp [selected.startup.selected]
      have owner : p.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
      have eligible : p.checkEra scope = .ok () := by
        simp [Providers.checkEra, selected.startup.selected, ExecutionConfig.supportsEra,
          ExecutionConfig.deployment, era, pure, Except.pure]
      obtain ⟨phase,stopped⟩ := LocalSource.authorizerStop_of_return ⟨_,_,issued⟩ enabled config owner eligible
        selected.startup.signatures failed
      refine ⟨phase,stopped,?_⟩
      cases stopped with
      | @state reason state =>
        generalize h : produceFailure reason = f at *
        have atState : LocalSource.AuthorizerStop p scope [] .state f := h ▸ .state state
        cases f with
        | prepare error =>
          cases error with
          | headerCommitment =>
            obtain ⟨_,rfl⟩ := LocalSource.produceFailure_headerCommitment h
            exact LocalSource.StateCommitmentFailure.of_produce state
          | _ => exact atState
        | finish error =>
          cases error with
          | scriptExecution error =>
            cases error with
            | script => exact LocalSource.StateScriptFailure.of_produce prep.original state h
            | _ => exact atState
          | _ => exact atState
        | _ => exact atState
      | @signature mode proved reason produced provedAt chosen signed =>
        cases Option.some.inj (selected.startup.signatures.symm.trans chosen)
        cases reason with
        | localSignatureInvalid => exact originalJoinSplitSignature_of_error prep signed
        | _ => exact .signature produced provedAt chosen signed
      | proof _ proved =>
        intro bad
        exact originalJoinSplitProof_of_error selected prep proved bad
      | residual produced proved chosen signed opened actual =>
        exact .residual produced proved chosen signed opened actual

private theorem preparedRejection_of_dispatch {sdk p parent input scope f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (era : sdk.supports scope.prepared.era = true) (fields : LocalOriginalFailuresAction.Domain scope input.raw)
    (mapped : checkError 1 f = .rejected f) (reached : PreparedDispatchReadback p parent input scope f) :
    ∃ stage, PreparedRejectionReadback sdk p parent input scope stage f := by
  obtain ⟨c,entry,stop,rfl,ran,dispatch⟩ := reached
  obtain ⟨stage,source⟩ := preparedRejectionAt_of_dispatch selected prep era fields mapped ran dispatch
  exact ⟨stage,source.readback⟩

/-- Read an observed public rejection on the actual retained parent
controller. The command prefix and original gate agree on the issued
attempt's entry and stop worlds, without assuming a rejecting diagnostic. -/
theorem validate_rejection_original_source_at {memory sdk root h i s t x path era commitments error}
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
      ∃ j entry stop, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        DecisionAttemptPrefix memory s h i x path entry stop error ∧
        ReachedDecisionFailure sdk i.provider path.state x.source commitments error ∧
        ((∃ reason, error = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadbackAt sdk i.provider (parentController i path) x.source scope entry stop stage error) := by
  obtain ⟨no,mapped,j,entry,stop,live,refusal,execution,reached⟩ :=
    validate_rejection_dispatch_mapped current received domain parent host positive finalize actual
  have ⟨_,_,_,_,_,_,_,ran⟩ := execution
  refine ⟨no,j,entry,stop,live,refusal,execution,reached.readback ran,?_⟩
  cases reached with
  | preparation semantic stopped => exact .inl ⟨_,rfl,semantic,stopped⟩
  | prepared prep dispatch =>
    obtain ⟨selected⟩ := current.selection
    have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
    obtain ⟨stage,original⟩ := preparedRejectionAt_of_dispatch selected prep
      (same.symm ▸ domain.deployment.2.2) (fields _ prep) mapped ran dispatch
    exact .inr ⟨_,stage,prep,original⟩

/-- A reached completion diagnostic on the covered late source domain
identifies the rule on this very prepared scope. The open-host residual
branch remains explicit when no independent finalization witness exists. -/
theorem ReachedDecisionFailure.finalization {sdk p parent input commitments scope reason}
    (reached : ReachedDecisionFailure sdk p parent input commitments (.finish (.completion reason)))
    (prep : LocalSource.Preparation parent input scope) :
    LocalSource.FinalRefusal p scope reason ∨
      ¬ LocalSource.LateInvalid sdk p parent input (.finish (.completion reason)) := by
  generalize eq : Failure.finish (.completion reason) = f at reached
  cases reached with
  | preparation _ _ => cases eq
  | otherPrepared _ no _ => exact .inr (eq.symm ▸ no)
  | late _ late _ =>
    cases late with
    | sapling _ _ _ => cases eq
    | sigops earlier _ _ bad =>
      cases eq
      cases prep.eq earlier.prior.preparation
      exact .inl bad.finalRefusal
    | finalization earlier _ _ bad =>
      cases eq
      cases prep.eq earlier.prior.preparation
      exact .inl bad

/-- Source readback for an observed public rejection, abstracting its
attempt coordinates. Operational errors are not inputs to this theorem. -/
theorem validate_rejection_original_source {memory sdk root h i s t x path era commitments error}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (fields : ActionReadbackDomain path.state x.source)
    (parent : ParentRead path.state x.source) (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected error)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      ∃ j, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        ReachedDecisionFailure sdk i.provider path.state x.source commitments error ∧
        ((∃ reason, error = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadback sdk i.provider path.state x.source scope stage error) := by
  obtain ⟨no,j,_,_,live,refused,_,reached,preparation | ⟨scope,stage,prep,source⟩⟩ :=
    validate_rejection_original_source_at current received domain fields parent host positive finalize actual
  · exact ⟨no,j,live,refused,reached,.inl preparation⟩
  · exact ⟨no,j,live,refused,reached,.inr ⟨scope,stage,prep,source.readback⟩⟩

/-- Pure diagnostics admitted at the prepared semantic seam. No capacity,
transport, association, deployment or provider tag is a source diagnostic.
This vocabulary alone does not claim that a diagnostic was reached. -/
inductive PreparedSourceDiagnostic : Failure → Prop where
  | sproutAnchor {tx js} : PreparedSourceDiagnostic (.finish (.sproutConstruction (.unknownAnchor tx js)))
  | stateCommitment : PreparedSourceDiagnostic (.prepare .headerCommitment)
  | header {r} : PreparedSourceDiagnostic (.localHeader r)
  | script {tx input r} : PreparedSourceDiagnostic (.finish (.scriptExecution (.script tx input r)))
  | recovery {r : RecoveryFailure} : r.contractFailure = false → PreparedSourceDiagnostic (.localRecovery r)
  | actionProof {job} : PreparedSourceDiagnostic (.localAction (.invalid job))
  | actionSignature {job error} : PreparedSourceDiagnostic (.localAction (.invalidSignature job error))
  | actionField {job} {cause : ActionAuthorization.PlanError} : cause.invalidField = true →
      PreparedSourceDiagnostic (.localAction (.plan job cause))
  | joinSplitSignature {tx label input} :
      PreparedSourceDiagnostic (.finish (.joinSplitInputs (.localSignatureInvalid tx label input)))
  | phgr {tx js : Nat} {error : JoinSplitPlan.LocalPhgrError} : error.isInvalidProof = true →
      PreparedSourceDiagnostic (.finish (.joinSplitInputs (.localPhgrInvalid tx js error)))
  | groth16 {tx js : Nat} {error : JoinSplitPlan.LocalGroth16Error} : error.isInvalidProof = true →
      PreparedSourceDiagnostic (.finish (.joinSplitInputs (.localGroth16Invalid tx js error)))
  | saplingSignature {job index} : PreparedSourceDiagnostic (.localSapling job (.signature index))
  | saplingPoint {job role ordinal issue} : PreparedSourceDiagnostic (.localSapling job (.point role ordinal issue))
  | saplingProof {job circuit index error} :
      PreparedSourceDiagnostic (.localSapling job (.proof circuit index (.proof error)))
  | saplingEquation {job circuit index} :
      PreparedSourceDiagnostic (.localSapling job (.proof circuit index .equation))
  | completion {r : RejectReason} : r ≠ .receipt → r ≠ .nativeInvalid → r ≠ .profile → r ≠ .parent →
      PreparedSourceDiagnostic (.finish (.completion r))

theorem PreparedSourceDiagnostic.publicError {f} (source : PreparedSourceDiagnostic f) :
    checkError 1 f = .rejected f := by
  cases source with
  | recovery h => simp [checkError, branchError, Selection.classify, h, show
      (Selection.Status.rejected == Selection.Status.rejected) = true from rfl]
  | phgr h | groth16 h => simp [checkError, branchError, h]
  | actionField h => simp [checkError, branchError, h]
  | @completion r receipt native profile parent =>
    cases r <;> first | rfl | exact (receipt rfl).elim | exact (native rfl).elim |
      exact (profile rfl).elim | exact (parent rfl).elim
  | _ => rfl

private abbrev PreparedStatePlan (p : Providers) (scope : MixedBlockValidation.Prepared) :=
  LocalState.Plan.mk p.state p.receiptMode scope

private abbrev PreparedProofJobs (p : Providers) (scope : MixedBlockValidation.Prepared) :=
  JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))

/-- The original Sprout construction and Action preauthorization permit
entry into the local state and receipt owners. -/
def PreparedAuthorizationPrefix (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  (∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready) ∧
  (∃ token, Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)

/-- The selected state producer also passed, so JoinSplit proof
normalization is reached. -/
def PreparedProofPrefix (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  PreparedAuthorizationPrefix p scope ∧ ∃ packet, (PreparedStatePlan p scope).produce = .ok packet

/-- The gate for the physically allocated finishing capture. Earlier
computations determine whether the gate is entered; no truth value for
any of them is supplied by the host. -/
def PreparedCapturePrefix (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  PreparedProofPrefix p scope ∧
  ∃ proofs mode signed, p.proofRoute.normalize scope (PreparedProofJobs p scope) [] = .ok proofs ∧
    p.joinSplitSignatures = some mode ∧
    MixedBlockValidation.localSignatureReceipts mode scope proofs
      (externalJobs p.state (p.receiptMode.jobs scope)) = .ok signed

/-- Component-domain conditions on the existing *pure* local stages.
They exclude representation/deployment/capacity errors, not negative
proofs, signatures, or completion rule answers. `rows` and `completion`
are demanded only after their earlier computations passed. In contrast
to `ActionReadbackDomain`, these additional conditions are not derived
from wire framing and original preparation alone. -/
structure PreparedSemanticDomain (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop where
  sprout : ∀ e, MixedBlockValidation.prepareSprout scope = .error e → ∃ tx js, e = .sproutConstruction (.unknownAnchor tx js)
  state : PreparedAuthorizationPrefix p scope →
    ∀ e, (PreparedStatePlan p scope).produce = .error e → PreparedSourceDiagnostic (produceFailure e)
  proof : PreparedProofPrefix p scope →
    ∀ e, p.proofRoute.normalize scope (PreparedProofJobs p scope) [] = .error e → LocalSource.joinSplitProofFault e = true
  signature : PreparedProofPrefix p scope → ∀ mode proofs e, p.joinSplitSignatures = some mode →
    p.proofRoute.normalize scope (PreparedProofJobs p scope) [] = .ok proofs →
    MixedBlockValidation.localSignatureReceipts mode scope proofs
      (externalJobs p.state (p.receiptMode.jobs scope)) = .error (.joinSplitInputs e) →
    ∃ tx label input, e = .localSignatureInvalid tx label input
  rows : PreparedCapturePrefix p scope → Nonempty (LocalOriginalRows.Realization p scope)
  sapling : PreparedCapturePrefix p scope →
    ∀ keys e, p.localSapling = some keys → SaplingGroth16.checkLocal keys scope = .error e →
    PreparedSourceDiagnostic (localSaplingFailure (.authorization e))
  completion : PreparedCapturePrefix p scope →
    ∀ keys checked, p.localSapling = some keys → SaplingGroth16.checkLocal keys scope = .ok checked →
    PreparedCompletionSupply p scope (fun r => PreparedSourceDiagnostic (.finish (.completion r)))

/-- Physical host health: issue and store at the reached command worlds,
and supply the tree jobs and capture cells only if the pure original
prefix enters authorizer allocation. No finisher or worker answer is
supplied. -/
structure HealthyPreparedHost (memory : Memory) (entry : WorkerReplay.World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) (scope : MixedBlockValidation.Prepared) : Prop where
  dispatch : DecisionDispatchHost memory entry h i x path
  capture : ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context t →
    PreparedCapturePrefix i.provider scope → ∃ job, LocalSource.FinishIssueAt i.provider job t

private theorem joinSplitProof_diagnostic {reason} (fault : LocalSource.joinSplitProofFault reason = true) :
    PreparedSourceDiagnostic (.finish (.joinSplitInputs reason)) := by
  cases reason
  all_goals first | exact .phgr fault | exact .groth16 fault | cases fault

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem prepared_semantic_attempt {sdk p c input scope s job limit}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation c.active.state input scope)
    (era : sdk.supports scope.prepared.era = true) (fields : LocalOriginalFailuresAction.Domain scope input.raw)
    (rules : PreparedSemanticDomain p scope) (room : c.generation < limit) (issue : LocalSource.IssueAt p job s)
    (capture : PreparedCapturePrefix p scope → ∃ job, LocalSource.FinishIssueAt p job s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s
      (fun out _ => (∃ ok, out = .ok ok) ∨ ∃ f, out = .error f ∧ PreparedSourceDiagnostic f) := by
  obtain ⟨_,u,_,advance,audit⟩ := issue.issue
  obtain ⟨b,issued,_⟩ := backend_issue_at advance audit
  let x := LocalSource.candidate input
  let live := configured p false false b
  have opened : Returned (backend p) b := ⟨s,u,issued⟩
  have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
  have prepared := prepare_at_local (p := Concrete) (b := live) (s := u) (c := c) (x := input)
    prep.prepare prep.rawSize digests
  have eligible : p.checkEra scope = .ok () := by
    simp [Providers.checkEra, selected.startup.selected, ExecutionConfig.supportsEra, ExecutionConfig.deployment,
      era, pure, Except.pure]
  have next := selected_era_from_preparation prep.prepare eligible
  cases sprouted : MixedBlockValidation.prepareSprout scope with
  | error error =>
    have ran := selected_sprout_error_at (x := x) selected.startup.action selected.startup.sprout prepared sprouted
    obtain ⟨tx,js,rfl⟩ := rules.sprout error sprouted
    exact ⟨_,u,local_refusal_at room next issued (.inr ran),.inr ⟨_,rfl,.sproutAnchor⟩⟩
  | ok ready =>
    cases authorized : Ironwood.preauthorize p.checkAction p.actionMode scope with
    | error error =>
      have ran := selected_action_refusal_at (x := x) selected.startup.action selected.startup.sprout
        prepared sprouted authorized
      refine ⟨_,u,local_refusal_at room next issued (.inr ran),.inr ⟨_,rfl,?_⟩⟩
      rcases (originalAction_of_preauthorize selected prep fields authorized).cause with
        ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl,invalid⟩
      · exact .actionProof
      · exact .actionSignature
      · exact .actionField invalid
    | ok token =>
      have entered : PreparedAuthorizationPrefix p scope := ⟨⟨ready,sprouted⟩,⟨token,authorized⟩⟩
      have enabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
      have config : p.config.isNone = false := by simp [selected.startup.selected]
      have owner : p.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
      have refuse {f} (failed : (live.authorize scope x.receipts).run u = .ok (.error f) u)
          (diagnostic : PreparedSourceDiagnostic f) :
          At (attemptWith p limit (configured p false false) c x) s
            (fun out _ => (∃ ok, out = .ok ok) ∨ ∃ f, out = .error f ∧ PreparedSourceDiagnostic f) := by
        have ran := selected_authorizer_refusal_at (p := p) (b := live) (c := c) (x := x)
          selected.startup.action selected.startup.sprout prepared sprouted authorized failed
        exact ⟨_,u,local_refusal_at room next issued (.inl ran),.inr ⟨_,rfl,diagnostic⟩⟩
      cases produced : (PreparedStatePlan p scope).produce with
      | error error =>
        exact refuse (configured_state_error (b := b) (world := u) (receipts := x.receipts) (replay := false)
          enabled eligible config produced) (rules.state entered error produced)
      | ok packet =>
        have proofEntry : PreparedProofPrefix p scope := ⟨entered,packet,produced⟩
        cases proved : p.proofRoute.normalize scope (PreparedProofJobs p scope) [] with
        | error error =>
          exact refuse (configured_proof_error (world := u) (receipts := x.receipts) (replay := false)
            opened enabled eligible config ⟨packet,produced⟩ owner proved)
            (joinSplitProof_diagnostic (rules.proof proofEntry error proved))
        | ok proofs =>
          let mode := JoinSplitPlan.LocalSignatureMode.standalone sdk
          have selectedMode : p.joinSplitSignatures = some mode := selected.startup.signatures
          cases signed : MixedBlockValidation.localSignatureReceipts mode scope proofs
              (externalJobs p.state (p.receiptMode.jobs scope)) with
          | error error =>
            have shape : ∃ reason, error = .joinSplitInputs reason := by
              unfold MixedBlockValidation.localSignatureReceipts at signed
              cases h : JoinSplitPlan.normalizeSignatures JoinSplitPlan.Ed25519Adapter.verify mode
                  scope.prepared scope.commitments.projection proofs (externalJobs p.state (p.receiptMode.jobs scope)) with
              | ok value => simp [h,Except.mapError] at signed
              | error reason => exact ⟨reason,by simpa [h,Except.mapError] using signed.symm⟩
            obtain ⟨reason,rfl⟩ := shape
            have ran := configured_signature_error (world := u) (replay := false) (receipts := x.receipts)
              opened enabled eligible config ⟨packet,produced⟩ owner proved selectedMode signed
            obtain ⟨tx,label,input,rfl⟩ := rules.signature proofEntry mode proofs reason selectedMode proved signed
            exact refuse ran .joinSplitSignature
          | ok signedRows =>
            have reached : PreparedCapturePrefix p scope := ⟨proofEntry,proofs,mode,signedRows,proved,selectedMode,signed⟩
            obtain ⟨rows⟩ := rules.rows reached
            obtain ⟨_,physical⟩ := capture reached
            cases sapling : SaplingGroth16.checkLocal selected.saplingKey scope with
            | error error =>
              obtain ⟨v,ran⟩ := prepared_sapling_attempt selected prep eligible sprouted authorized rows
                selected.sapling sapling room physical
              exact ⟨_,v,ran,.inr ⟨_,rfl,rules.sapling reached _ _ selected.sapling sapling⟩⟩
            | ok checked =>
              have completion := rules.completion reached _ _ selected.sapling sapling
              refine (prepared_completion_attempt selected prep eligible sprouted authorized rows selected.sapling
                ⟨checked,sapling⟩ completion room physical).weaken ?_
              rintro _ _ (accepted | ⟨reason,rfl,diagnostic⟩)
              · exact .inl accepted
              · exact .inr ⟨_,rfl,diagnostic⟩

set_option maxHeartbeats 1800000 in
/-- Healthy capture and storage at the reached invocation, and explicit
pure component-domain conditions, suffice for semantic rejection of a
prepared original with no allowed child. The first refusal is discovered
by the actual gates; in particular no authorization proof verdict or
failure site is supplied. Open-host stops remain a separate result. -/
theorem validate_prepared_no_allowed_semantic {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prep : LocalSource.Preparation path.state x.source scope)
    (fields : ActionReadbackDomain path.state x.source) (parent : ParentRead path.state x.source)
    (rules : PreparedSemanticDomain i.provider scope)
    (host : HealthyPreparedHost memory s h i x path scope)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f stage, out = .error (.rejected f) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧ PreparedSourceDiagnostic f ∧
      PreparedRejectionReadback sdk i.provider path.state x.source scope stage f) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
  have eraAt : sdk.supports scope.prepared.era = true := same.symm ▸ domain.deployment.2.2
  refine (validatedStop (reason := fun f => PreparedSourceDiagnostic f ∧
      ∃ stage, PreparedRejectionReadback sdk i.provider path.state x.source scope stage f)
    current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,cleanup,rows⟩ := host.dispatch u spool failed ctx t lock started
    let c := parentController i path
    obtain ⟨out,v,ran,accepted | ⟨f,rfl,cause⟩⟩ := prepared_semantic_attempt (c := c)
      selected prep eraAt (fields scope prep) rules (Nat.lt_succ_self _) issue
      (host.capture u spool failed ctx t lock started)
    · obtain ⟨checked,rfl⟩ := accepted
      exact (no ⟨(recorded checked).after,LocalSource.allowed_of_checked_authorized selected ⟨t,v,ran⟩
        parent.sprout parent.note parent.history invariant LocalSource.actionReaderSound⟩).elim
    · obtain ⟨out,w,actual,gate⟩ := LocalSource.attempt_returns_reached (limit := i.generation + 1) cleanup
      obtain ⟨outAt,worldAt⟩ := EST.Out.ok.inj (actual.symm.trans ran)
      subst out
      subst w
      obtain ⟨_,entry,_,advance,audit⟩ := issue.issue
      obtain ⟨b,issued,_⟩ := backend_issue_at advance audit
      have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl
        ⟨t,entry,issued⟩).configured i.provider false false
      have prepared := prepare_at_local (p := Concrete) (b := configured i.provider false false b)
        (s := entry) (c := c) (x := x.source) prep.prepare prep.rawSize laws
      have eligible : i.provider.checkEra scope = .ok () := by
        simp [Providers.checkEra, selected.startup.selected, ExecutionConfig.supportsEra,
          ExecutionConfig.deployment, eraAt, pure, Except.pure]
      have reached : PreparedDispatchReadback i.provider path.state x.source scope f := ⟨c,t,v,rfl,ran,
        gate.preparedFailure (Nat.lt_succ_self _) (selected_era_from_preparation prep.prepare eligible)
          selected.startup.action selected.startup.sprout issued prepared⟩
      exact ⟨f,v,ran,rows f v ran,⟨cause,
        preparedRejection_of_dispatch selected prep eraAt (fields scope prep) cause.publicError reached⟩,
        (stops f).1,(stops f).2⟩
  · rintro _ _ ⟨j,f,out,live,refusal,cause,stage,reached⟩
    exact ⟨j,f,stage,out.trans (congrArg Except.error cause.publicError),live,refusal,cause,reached⟩

/-- The prepared semantic converse above, paired with the existing
source-valid completion contract. -/
theorem validate_prepared_rejected_iff_no_allowed {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prep : LocalSource.Preparation path.state x.source scope)
    (fields : ActionReadbackDomain path.state x.source) (parent : ParentRead path.state x.source)
    (rules : PreparedSemanticDomain i.provider scope) (host : HealthyPreparedHost memory s h i x path scope)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) := by
  constructor
  · rintro ⟨f,t,ran⟩
    exact rejected_excludes_allowed current received ran positive finalize
  · intro no
    obtain ⟨_,t,ran,j,f,stage,rfl,_⟩ :=
      validate_prepared_no_allowed_semantic current received domain prep fields parent rules host finalize no
    exact ⟨f,t,ran⟩

open Zcash.Primitives Zcash.Primitives.Historical
open LocalSource (Allowed Preparation StartupSelection)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open SaplingGroth16 (V4ProofEquations V4ProofRefusal V4ProofScope ModernProofEquations OriginalProofRefusal ProofScope)

/-- The supported ordinary prepared source rules other than Sapling
authorization. Preparation fixes the original, deployment and transaction
contexts. Script, recovery, funding, the ordinary sigops bound and the
state interpretations are all independent of Sapling proof validity. -/
structure PreparedSaplingContext (sdk : Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop
    extends LocalSource.TransitionCore sdk parent input scope sprout completion child where
  recovered : WorkerCompletion.LocalSourceRecovery.OriginalOutputs scope
    completion.recovered completion.orchardRecovered completion.ironwoodRecovered
  rows : ∀ (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey),
    LocalOriginalRows.Source sdk phgr groth scope
  action : LocalOriginalGates.ActionSource scope

/-- All original V4/V5/V6 Sapling representations and signature obligations
are supported; the proof equations for both circuits remain open. No
receipt, finisher result or diagnostic exclusion belongs to this domain. -/
structure PreparedSaplingProofDomain (sdk : Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop
    extends PreparedSaplingContext sdk parent input scope sprout completion child where
  saplingProofs : ProofScope scope

/-- V4 specialization, with source-valid modern Sapling authorizations. -/
structure PreparedV4SaplingDomain (sdk : Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop
    extends PreparedSaplingContext sdk parent input scope sprout completion child where
  saplingProofs : ∀ keys : SaplingGroth16.Keys, V4ProofScope keys scope

private theorem saplingKeys_eq (left right : SaplingGroth16.Keys) : left = right := by
  cases left with
  | mk spend output =>
    cases right with
    | mk otherSpend otherOutput =>
      rw [Groth16.selectedKey_unique spend otherSpend,Groth16.selectedKey_unique output otherOutput]

private theorem PreparedSaplingContext.allowed_of_authorization {sdk parent input scope sprout completion child keys}
    (domain : PreparedSaplingContext sdk parent input scope sprout completion child)
    (source : LocalOriginalGates.SaplingSource keys scope) : Allowed sdk parent input child :=
  ⟨scope,sprout,completion,domain.toTransitionCore,domain.recovered,domain.rows,
    fun actual => ⟨saplingKeys_eq keys actual ▸ source,domain.action⟩⟩

/-- Validity for both circuits at each original V4 occurrence completes
the source edge on the same prepared domain used for proof refusal. -/
theorem PreparedV4SaplingDomain.allowed_of_proofs {sdk parent input scope sprout completion child keys}
    (domain : PreparedV4SaplingDomain sdk parent input scope sprout completion child)
    (proofs : ∀ (site : SaplingV4.Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan) :
    Allowed sdk parent input child :=
  domain.toPreparedSaplingContext.allowed_of_authorization ((domain.saplingProofs keys).authorized proofs)

/-- Validity for both circuits at each original V4/V5/V6 occurrence
completes the source edge on the mixed prepared domain. -/
theorem PreparedSaplingProofDomain.allowed_of_proofs {sdk parent input scope sprout completion child keys}
    (domain : PreparedSaplingProofDomain sdk parent input scope sprout completion child)
    (legacy : ∀ (site : SaplingV4.Occurrence) raw,
      site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan → V4ProofEquations keys site plan)
    (modern : ∀ (site : SaplingAuthorization.Occurrence) raw,
      site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan →
        ModernProofEquations keys site plan) :
    Allowed sdk parent input child :=
  domain.toPreparedSaplingContext.allowed_of_authorization (domain.saplingProofs.authorized legacy modern)

/-- A bad equation at any original V4 occurrence excludes every source
successor. This does not claim that this particular proof failed first. -/
theorem v4_bad_proof_excludes_allowed {sdk parent input scope keys plan} {site : SaplingV4.Occurrence}
    (prep : Preparation parent input scope)
    (original : site.Original scope.prepared scope.commitments.projection input.raw)
    (fields : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan)
    (bad : ¬ V4ProofEquations keys site plan) : ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child,other,sprout,completed,edge⟩
  cases prep.eq edge.preparation
  exact bad (SaplingGroth16.v4ProofEquations_of_source (edge.authorization keys).sapling original fields)

/-- A bad equation at any original V5/V6 occurrence excludes every source
successor, even if a different original proof stopped the block first. -/
theorem modern_bad_proof_excludes_allowed {sdk parent input scope keys plan} {site : SaplingAuthorization.Occurrence}
    (prep : Preparation parent input scope)
    (original : site.Original scope.prepared scope.commitments.projection input.raw)
    (fields : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan)
    (bad : ¬ ModernProofEquations keys site plan) : ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child,other,sprout,completed,edge⟩
  cases prep.eq edge.preparation
  exact bad (SaplingGroth16.modernProofEquations_of_source (edge.authorization keys).sapling original fields)

private theorem sapling_reached_proof_excludes_allowed {sdk parent input scope keys job circuit index error}
    (prep : Preparation parent input scope)
    (bad : SaplingGroth16.ReachedRefusal keys scope job (.proof circuit index error)) :
    ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child,other,sprout,completed,edge⟩
  cases prep.eq edge.preparation
  have authorized := (edge.authorization keys).sapling.realize prep.original prep.fold prep.transactions
  obtain ⟨_,passed⟩ := authorized.complete
  cases passed.symm.trans bad.checkLocal

/-- A reached original proof fault excludes every source successor, not just the
one whose other fields are supported by the ordinary prepared domain. -/
theorem v4_proof_refusal_excludes_allowed {sdk parent input scope keys job circuit index error}
    (prep : Preparation parent input scope)
    (bad : V4ProofRefusal keys scope input.raw job circuit index error) :
    ¬ ∃ child, Allowed sdk parent input child :=
  sapling_reached_proof_excludes_allowed prep bad.reached

theorem sapling_proof_refusal_excludes_allowed {sdk parent input scope keys job circuit index error}
    (prep : Preparation parent input scope)
    (bad : OriginalProofRefusal keys scope input.raw job circuit index error) :
    ¬ ∃ child, Allowed sdk parent input child :=
  sapling_reached_proof_excludes_allowed prep bad.reached

/-- Authorize all original bundles or derive the first proof refusal in the
single prepared Sapling job order, across both legacy and modern routes. -/
theorem PreparedSaplingProofDomain.source_cases {sdk parent input scope sprout completion child}
    (domain : PreparedSaplingProofDomain sdk parent input scope sprout completion child) (keys : SaplingGroth16.Keys) :
    Allowed sdk parent input child ∨ ∃ job circuit index error, OriginalProofRefusal keys scope input.raw job circuit index error := by
  rcases domain.saplingProofs.cases_of_preparation domain.preparation.original
    domain.preparation.fold domain.preparation.transactions with good | bad
  · exact .inl (domain.toPreparedSaplingContext.allowed_of_authorization good)
  · exact .inr bad

/-- Decide only the original proof equations, after supporting the
independently specified rest of the block. The rejecting case retains the
first original V4 proof failure in preparation order. -/
theorem PreparedV4SaplingDomain.source_cases {sdk parent input scope sprout completion child}
    (domain : PreparedV4SaplingDomain sdk parent input scope sprout completion child) (keys : SaplingGroth16.Keys) :
    Allowed sdk parent input child ∨ ∃ job circuit index error, V4ProofRefusal keys scope input.raw job circuit index error := by
  rcases (domain.saplingProofs keys).cases_of_preparation domain.preparation.original
    domain.preparation.fold domain.preparation.transactions with good | bad
  · exact .inl (domain.toPreparedSaplingContext.allowed_of_authorization good)
  · exact .inr bad

private theorem PreparedSaplingContext.latePrefix {sdk p parent input scope sprout completion child}
    (domain : PreparedSaplingContext sdk parent input scope sprout completion child)
    (selected : StartupSelection sdk p) : LocalSource.LatePrefix sdk p parent input scope selected.phgr selected.groth16 :=
  ⟨⟨domain.preparation,domain.era,⟨sprout,domain.sproutFrontiers⟩⟩,domain.action,
    domain.toTransitionCore.trees.1,domain.rows selected.phgr selected.groth16,selected.proofRoute⟩

/-- Physical support for the two possible outcomes on this source domain:
capacity and storage for a valid candidate, or actual issuance, capture
and mandatory storage for the reached refusal. No returned error or success
is provided by the host. -/
structure PreparedSaplingProofHost (memory : Memory) (entry : WorkerReplay.World) (sdk : Deployment)
    (h : Handle) (i : Index) (x : Submission) (path : Path) : Prop where
  positive : ∀ child (source : Allowed sdk path.state x.source child),
    CheckHost memory entry sdk h i x path child source
  issue : ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context t →
    ∃ job, LocalSource.FinishIssueAt i.provider job t
  refusalRows : ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed context t →
    ∀ f u, attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (LocalSource.candidate x.source) t = .ok (.error f) u →
      RefusalRows i x path f context spool failed u

private theorem validate_prepared_proof_cases {memory sdk root h i s x path scope sprout completion child}
    {fault : SaplingGroth16.Keys → Job → SaplingCircuitKind → Nat → Groth16.CheckError → Prop}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedSaplingContext sdk path.state x.source scope sprout completion child)
    (sourceCases : ∀ keys, Allowed sdk path.state x.source child ∨ ∃ job circuit index error, fault keys job circuit index error)
    (reached : ∀ {keys job circuit index error}, fault keys job circuit index error →
      SaplingGroth16.ReachedRefusal keys scope job (.proof circuit index error))
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ retained j, out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) ∨
      ∃ keys job circuit index error j, i.provider.localSapling = some keys ∧
        fault keys job circuit index error ∧
        (¬ ∃ successor, Allowed sdk path.state x.source successor) ∧
        out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.localSapling job (.proof circuit index error))) := by
  obtain ⟨selected⟩ := current.selection
  rcases sourceCases selected.saplingKey with good | ⟨job,circuit,index,error,bad⟩
  · exact (validate_complete_coordinates current received good (host.positive child good) finalize).weaken
      (fun _ _ ok => .inl ok)
  · have invalid : LocalSource.LateInvalid sdk i.provider path.state x.source
        (.localSapling job (.proof circuit index error)) :=
      .sapling (domain.latePrefix selected) selected.sapling (reached bad)
    have service : LateRefusalHost memory s h i x path (.localSapling job (.proof circuit index error)) := by
      intro u spool failed context t lock started
      exact ⟨host.issue u spool failed context t lock started,
        host.refusalRows u spool failed context t lock started _⟩
    refine (validate_late_invalid current received invalid service finalize).weaken ?_
    rintro _ _ ⟨j,out,live,refused⟩
    exact .inr ⟨_,job,circuit,index,error,j,selected.sapling,bad,
      sapling_reached_proof_excludes_allowed domain.preparation (reached bad),out,live,refused⟩

/-- On the independent mixed proof domain, `validate` retains the source
successor or reports the first original Sapling proof refusal. Both formats
use the same host contract and the same prepared job order. -/
theorem validate_prepared_sapling_proofs {memory sdk root h i s x path scope sprout completion child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedSaplingProofDomain sdk path.state x.source scope sprout completion child)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ retained j, out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) ∨
      ∃ keys job circuit index error j, i.provider.localSapling = some keys ∧
        OriginalProofRefusal keys scope x.source.raw job circuit index error ∧
        (¬ ∃ successor, Allowed sdk path.state x.source successor) ∧
        out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.localSapling job (.proof circuit index error))) :=
  validate_prepared_proof_cases current received domain.toPreparedSaplingContext domain.source_cases
    OriginalProofRefusal.reached host finalize

/-- The same decision on the V4 specialization retains the legacy-only
refusal certificate. -/
theorem validate_prepared_v4_sapling {memory sdk root h i s x path scope sprout completion child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedV4SaplingDomain sdk path.state x.source scope sprout completion child)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ retained j, out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) ∨
      ∃ keys job circuit index error j, i.provider.localSapling = some keys ∧
        V4ProofRefusal keys scope x.source.raw job circuit index error ∧
        (¬ ∃ successor, Allowed sdk path.state x.source successor) ∧
        out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.localSapling job (.proof circuit index error))) :=
  validate_prepared_proof_cases current received domain.toPreparedSaplingContext domain.source_cases
    V4ProofRefusal.reached host finalize

private theorem prepared_proofs_rejected_iff_no_allowed {memory sdk root h i s x path child}
    {fault : SaplingGroth16.Keys → Job → SaplingCircuitKind → Nat → Groth16.CheckError → Prop}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (decided : At (validate h x) s (fun out t =>
      (∃ retained j, out = .ok retained ∧ ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) ∨
      ∃ keys job circuit index error j, i.provider.localSapling = some keys ∧
        fault keys job circuit index error ∧
        (¬ ∃ successor, Allowed sdk path.state x.source successor) ∧
        out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.localSapling job (.proof circuit index error)))) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ successor, Allowed sdk path.state x.source successor) := by
  constructor
  · rintro ⟨f,t,ran⟩
    exact rejected_excludes_allowed current received ran host.positive finalize
  · intro no
    obtain ⟨_,t,ran,accepted | ⟨_,_,_,_,_,_,_,_,_,rfl,_,_⟩⟩ := decided
    · obtain ⟨r,j,_,valid,_⟩ := accepted
      obtain ⟨edge,nextPath,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,good,_⟩ := valid
      exact (no ⟨child,good⟩).elim
    · exact ⟨_,t,ran⟩

/-- On the same independently supported mixed domain, a public rejection
occurs if and only if there is no allowed original successor. -/
theorem validate_prepared_sapling_proofs_rejected_iff_no_allowed
    {memory sdk root h i s x path scope sprout completion child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedSaplingProofDomain sdk path.state x.source scope sprout completion child)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ successor, Allowed sdk path.state x.source successor) :=
  prepared_proofs_rejected_iff_no_allowed current received host finalize
    (validate_prepared_sapling_proofs current received domain host finalize)

/-- The same two-sided decision on the V4 specialization. -/
theorem validate_prepared_v4_sapling_rejected_iff_no_allowed
    {memory sdk root h i s x path scope sprout completion child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedV4SaplingDomain sdk path.state x.source scope sprout completion child)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ successor, Allowed sdk path.state x.source successor) :=
  prepared_proofs_rejected_iff_no_allowed current received host finalize
    (validate_prepared_v4_sapling current received domain host finalize)

end Zcash.Validator.Historical.Proofs
