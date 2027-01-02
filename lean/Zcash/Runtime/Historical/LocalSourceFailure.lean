import Zcash.Runtime.Historical.LocalSource
import Zcash.Runtime.Historical.LocalRefusalDispatch
import Zcash.Runtime.Historical.LocalOriginalFailuresAction
import Zcash.Runtime.Historical.LocalOriginalFailuresJoinSplit
import Zcash.Validation.Historical.LocalOriginalFailuresState

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open Zcash.Validation.Historical Zcash.Primitives
open Zcash.Primitives.Historical (Block)
open JoinSplitPlan (Ed25519Deployment)
open Zcash.Upgrades.Historical (Era sourceEraAt)

/-- Exact envelope framing is independent of the selected parent and clock. -/
def Represented (input : Input) : Prop :=
  ∃ view, Zcash.Block.Supported.ViewWireSpec (cursor input) view ⟨input.raw, input.raw.size, input.raw.size⟩

/-- Availability of a deployment concerns the checked parent's next era,
regardless of the received candidate's proof results. -/
def SupportedDeployment (sdk : Ed25519Deployment) (parent : State) (era : Era) : Prop :=
  sourceEraAt parent.profile.consensus (parent.height + 1) = some era ∧
    SourceSupportedNext parent.profile.consensus parent.height era ∧ sdk.supports era = true

/-- Receipt-time eligibility is distinct from the original header's consensus
timestamp checks. -/
def TimeEligible (parent : State) (input : Input) (block : Block) : Prop :=
  SourceLocalFuture block.time input.receivedAt parent.profile.consensus.exceptions.localFutureSeconds

/-- A reached receipt-clock stop does not assert anything about the later
difficulty, transactions, authorization or state installation. -/
def DeferredClock (parent : State) (input : Input) (block : Block) : Prop :=
  block.parentHash = parent.tip ∧ 4 ≤ block.version ∧
  ∃ median, Zcash.Header.Historical.SourceMedianTime parent.headers.toList median ∧
    (block.time < 2 ^ 32 ∧ median < block.time) ∧
    (match parent.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => True
    | some first => parent.height + 1 < first ∨
      block.time ≤ median + parent.profile.consensus.exceptions.mtpFutureSeconds) ∧
    ¬ TimeEligible parent input block

open Zcash.Header.Historical in
theorem DeferredClock.header {parent input block} (source : DeferredClock parent input block) :
    headerChecks parent block input.receivedAt = .error .localFuture := by
  obtain ⟨parentHash, version, median, originalMedian, window, mtp, deferred⟩ := source
  have medianEq : median = medianTimePast parent.headers :=
    sourceMedian_unique originalMedian (medianTimePast_source parent.headers)
  subst median
  cases first : parent.profile.consensus.exceptions.mtpFutureFirstHeight <;>
    simp_all [headerChecks, require, bind, Except.bind, TimeEligible, SourceLocalFuture]
  all_goals rw [ite_eq_right (Nat.not_le_of_lt deferred)]

/-- The common semantic prefix reached before local authorization. Plan
construction and actual preparation are consequences, not premises. -/
structure AuthorizationPrefix (sdk : Ed25519Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) : Prop where
  preparation : Preparation parent input scope
  era : sdk.supports scope.prepared.era = true
  sprout : ∃ result, SproutConstruction.FrontierSource scope.prepared.before.sprout
    (SproutSource.fromOriginal scope.commitments.projection) result

theorem AuthorizationPrefix.domain {sdk parent input scope} (source : AuthorizationPrefix sdk parent input scope) :
    Represented input ∧ SupportedDeployment sdk parent scope.prepared.era ∧
      TimeEligible parent input scope.commitments.projection.block := by
  let original := source.preparation.original
  obtain ⟨_, _, _, _, _, _, eligible, _, _⟩ := original.admission.header
  exact ⟨⟨_, LocalOriginalGates.originalFrame original.commitments.projection⟩,
    ⟨original.admission.eraSelected, original.admission.supportedNext, source.era⟩, eligible⟩

/-- Reached rejection for the selected deterministic local route. Passing
proofs for a later phase are not required when an earlier phase fails. -/
inductive Invalid (sdk : Ed25519Deployment) (providers : Providers) (parent : State) (input : Input) :
    Zcash.Chain.Historical.Branch.Failure → Prop where
  | action {scope error} : AuthorizationPrefix sdk parent input scope →
      LocalOriginalFailuresAction.Failure scope error → Invalid sdk providers parent input (.localAction error)
  | state {scope error} : AuthorizationPrefix sdk parent input scope → LocalOriginalGates.ActionSource scope →
      LocalOriginalFailuresState.Failure (LocalOriginalRows.selectedPlan providers scope) error →
      Invalid sdk providers parent input error

theorem Invalid.consensus {sdk providers parent input f} (source : Invalid sdk providers parent input f) :
    classify f = .rejected := by
  cases source with
  | action _ bad =>
    rcases bad.cause with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, invalid⟩
    · rfl
    · rfl
    · simp [classify, invalid]
  | state _ _ bad => exact bad.classify

/-- The physical issuance effects required before either reached rejection.
Neither the authorizer's result nor the absence of other defects is assumed. -/
structure IssueAt (providers : Providers) (job : Nat) (s : World) : Prop where
  issue : ∃ u v audit, advanceSequence providers s = .ok (job + 1) u ∧
    IO.mkRef ([] : List Lean.Json) u = .mk audit v

theorem AuthorizationPrefix.eraCheck {sdk providers parent input scope}
    (source : AuthorizationPrefix sdk parent input scope) (selected : StartupSelection sdk providers) :
    providers.checkEra scope = .ok () := by
  simp [Providers.checkEra, selected.startup.selected, ExecutionConfig.supportsEra,
    ExecutionConfig.deployment, source.era, pure, Except.pure]

theorem AuthorizationPrefix.sproutCheck {sdk parent input scope}
    (source : AuthorizationPrefix sdk parent input scope) :
    ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready := by
  obtain ⟨result, frontier⟩ := source.sprout
  have prep := source.preparation
  have fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared :=
    prep.original.binding.1.symm ▸ prep.original.binding.2.1.symm ▸ prep.fold
  obtain ⟨ready, _, _, _, prepared, _⟩ := sproutReady_of_source prep.original
    (frontier.planSource prep.original fold) (sproutWriterParent_of_frontiers frontier)
  exact ⟨ready, prepared⟩

theorem action_at {sdk providers parent input scope}
    (selected : StartupSelection sdk providers) (source : AuthorizationPrefix sdk parent input scope)
    (action : LocalOriginalGates.ActionSource scope) :
    ∃ token, Ironwood.preauthorize providers.checkAction providers.actionMode scope = .ok token := by
  obtain ⟨inventory, passed⟩ :=
    (action.realize source.preparation.original source.preparation.fold source.preparation.transactions).complete
  rw [selected.startup.checkAction, selected.startup.action]
  exact selected_action_ready passed

private theorem state_at {sdk providers b scope receipts error reason world replay}
    (selected : StartupSelection sdk providers) (era : providers.checkEra scope = .ok ())
    (failed : (LocalOriginalRows.selectedPlan providers scope).produce = .error reason)
    (typed : produceFailure reason = error) :
    ((configured providers false replay b).authorize scope receipts).run world = .ok (.error error) world := by
  have enabled : providers.state.enabled = true := by rw [selected.startup.state]; rfl
  have configuredAt : providers.config.isNone = false := by simp [selected.startup.selected]
  exact typed ▸ configured_state_error enabled era configuredAt failed

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Only the original checks that precede tree job allocation. In
particular, no capture, inspection, materialization, final Sapling check,
or allowed successor is required. -/
structure TreeJobPrefix (sdk : Ed25519Deployment) (p : Providers)
    (parent : State) (input : Input) (scope : MixedBlockValidation.Prepared) : Prop where
  reached : AuthorizationPrefix sdk parent input scope
  action : LocalOriginalGates.ActionSource scope
  state : (LocalOriginalRows.selectedPlan p scope).InputSource
  schedule : Nonempty (LocalOriginalRows.Schedules p scope)

/-- The issuance and actual tree-reference operations reached by the original check. -/
structure TreeJobIssueAt (p : Providers) (s : World) (f : Failure) : Prop where
  issue : ∃ job u v audit, advanceSequence p s = .ok (job + 1) u ∧
    IO.mkRef ([] : List Lean.Json) u = .mk audit v ∧ TreeJobStop p v f

theorem TreeJobIssueAt.classifies {p s f} (atJob : TreeJobIssueAt p s f) :
    f = .resource ∨ f = .provider := by
  obtain ⟨_,_,_,_,_,_,stop⟩ := atJob.issue
  cases stop
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

set_option maxHeartbeats 600000 in
theorem tree_job_stop_at {sdk p c input scope s f limit}
    (selected : StartupSelection sdk p) (prior : TreeJobPrefix sdk p c.active.state input scope)
    (room : c.generation < limit) (host : TreeJobIssueAt p s f) :
    ∃ t, attemptWith p limit (configured p false false) c (candidate input) s = .ok (.error f) t := by
  obtain ⟨_,_,u,_,advance,audit,stop⟩ := host.issue
  obtain ⟨b,issued,_⟩ := backend_issue_at advance audit
  have opened : Returned (backend p) b := ⟨s,u,issued⟩
  have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
  let x := candidate input
  have prepared := prepare_at_local (p := Concrete) (b := configured p false false b) (s := u)
    (c := c) (x := x.source) prior.reached.preparation.prepare prior.reached.preparation.rawSize laws
  have era := prior.reached.eraCheck selected
  obtain ⟨_,sprouted⟩ := prior.reached.sproutCheck
  obtain ⟨_,authorized⟩ := action_at selected prior.reached prior.action
  obtain ⟨schedule⟩ := prior.schedule
  have stateEnabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
  have configuredAt : p.config.isNone = false := by simp [selected.startup.selected]
  obtain ⟨t,refused⟩ := configured_tree_stop opened configuredAt stateEnabled era
    (LocalState.Plan.produce_complete prior.state) (proofRows_from_source schedule.proofSchedule)
    schedule.signatureSchedule.complete stop
  have checked := selected_authorizer_refusal_at (x := x) selected.startup.action selected.startup.sprout
    prepared sprouted authorized refused
  exact ⟨t,local_refusal_at room (selected_era_from_preparation prior.reached.preparation.prepare era) issued (.inl checked)⟩

set_option maxHeartbeats 1000000 in
/-- Before the residual authorizer is invoked, replayed rows are irrelevant.
The same source rejection reaches the actual retained-replay wrapper. -/
theorem invalid_attempt_for {sdk providers} {c : Controller} {x : Candidate} {f : Failure}
    {s : World} {job limit : Nat} {replay : Bool}
    (selected : StartupSelection sdk providers) (source : Invalid sdk providers c.active.state x.source f)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c x) s
      (fun out _ => out = .error f ∧ classify f = .rejected) := by
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  let live := configured providers false replay b
  have opened : Returned (backend providers) b := ⟨s,t,issued⟩
  have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured providers false replay
  have prepared {scope} (reached : AuthorizationPrefix sdk c.active.state x.source scope) :
      (prepareM live c x.source).run t = .ok (.ok (.ok scope)) t :=
    prepare_at_local (p := Concrete) (b := live) (s := t) (c := c) (x := x.source)
      reached.preparation.prepare reached.preparation.rawSize laws
  have era {scope} (reached : AuthorizationPrefix sdk c.active.state x.source scope) :
      providers.rejectsNextEra c.active.state = false :=
    selected_era_from_preparation reached.preparation.prepare (reached.eraCheck selected)
  have consensus := source.consensus
  cases source with
  | @action scope error reached bad =>
    obtain ⟨ready, sprouted⟩ := reached.sproutCheck
    have refusal : Ironwood.preauthorize providers.checkAction providers.actionMode scope = .error error := by
      rw [selected.startup.action, selected.startup.checkAction]
      exact selected_action_error bad.runFor
    have checked := selected_action_refusal_at (x := x) selected.startup.action
      selected.startup.sprout (prepared reached) sprouted refusal
    exact ⟨_,t,local_refusal_at (realize := configured providers false replay) (c := c) (x := x)
      room (era reached) issued (.inr checked),rfl,consensus⟩
  | state reached action bad =>
    obtain ⟨ready, sprouted⟩ := reached.sproutCheck
    obtain ⟨token, authorized⟩ := action_at selected reached action
    obtain ⟨reason, failed, mapped⟩ := bad.produce
    have checked := selected_authorizer_refusal_at (x := x) selected.startup.action
      selected.startup.sprout (prepared reached) sprouted authorized
      (state_at (b := b) (world := t) (receipts := x.receipts) (replay := replay)
        selected (reached.eraCheck selected) failed mapped)
    exact ⟨_,t,local_refusal_at (realize := configured providers false replay) (c := c) (x := x)
      room (era reached) issued (.inl checked),rfl,consensus⟩

theorem invalid_attempt_at {sdk providers c input f s job limit}
    (selected : StartupSelection sdk providers) (source : Invalid sdk providers c.active.state input f)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false false) c (candidate input)) s
      (fun out _ => out = .error f ∧ classify f = .rejected) :=
  invalid_attempt_for selected source room host

/-- A returned checked candidate cannot satisfy a reached original refusal.
This uses determinism of the same selected worker at the same physical
world, not an assumption that all positive source obligations hold. -/
theorem checked_excludes_invalid {sdk providers c x f s t job limit replay} {ok : Checked c x}
    (selected : StartupSelection sdk providers)
    (room : c.generation < limit) (host : IssueAt providers job s)
    (actual : attemptWith providers limit (configured providers false replay) c x s = .ok (.ok ok) t) :
    ¬ Invalid sdk providers c.active.state x.source f := by
  intro invalid
  obtain ⟨_, _, ran, rfl, _⟩ := invalid_attempt_for selected invalid room host
  rw [actual] at ran
  cases ran

open LocalOriginalFailuresJoinSplit in
/-- A reached PHGR or Groth16 JoinSplit proof refusal stops the selected
standalone worker before any residual authorization. The witness chooses
the concrete primitive diagnostic, but the original failed proof and its
ordinal are independently fixed. -/
theorem invalid_joinSplit_attempt_at {sdk providers} {c : Controller} {x : Candidate} {s : World}
    {job limit : Nat} {replay : Bool} {scope : MixedBlockValidation.Prepared}
    (selected : StartupSelection sdk providers)
    (reached : AuthorizationPrefix sdk c.active.state x.source scope)
    (action : LocalOriginalGates.ActionSource scope)
    (state : (LocalOriginalRows.selectedPlan providers scope).InputSource)
    (source : ProofFailure selected.phgr selected.groth16 scope
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures (externalJobs providers.state (providers.receiptMode.jobs scope))))
    (noExternal : suppliedRows providers replay x.receipts = [])
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c x) s (fun out _ =>
      ∃ call reason, ReachedProof selected.phgr selected.groth16 scope
        (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
          (externalJobs providers.state (providers.receiptMode.jobs scope))) call ∧
        ProofCause call reason ∧ out = .error (.finish (.joinSplitInputs reason)) ∧
        classify (.finish (.joinSplitInputs reason)) = .rejected) := by
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  have opened : Returned (backend providers) b := ⟨s,t,issued⟩
  have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured providers false replay
  have prepared := prepare_at_local (p := Concrete) (b := configured providers false replay b)
    (s := t) (c := c) (x := x.source)
    reached.preparation.prepare reached.preparation.rawSize laws
  have era := selected_era_from_preparation reached.preparation.prepare (reached.eraCheck selected)
  obtain ⟨ready, sprouted⟩ := reached.sproutCheck
  obtain ⟨token, authorized⟩ := action_at selected reached action
  have enabled : providers.state.enabled = true := by rw [selected.startup.state]; rfl
  have configuredAt : providers.config.isNone = false := by simp [selected.startup.selected]
  have proofOwner : providers.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
  obtain ⟨call, reason, original, cause, failed⟩ := source.normalize
  have stopped := configured_proof_error (world := t) (receipts := x.receipts) (replay := replay)
    opened enabled (reached.eraCheck selected)
    configuredAt (LocalState.Plan.produce_complete state) proofOwner (by rwa [noExternal, selected.proofRoute])
  have checked := selected_authorizer_refusal_at (x := x) selected.startup.action selected.startup.sprout
    prepared sprouted authorized stopped
  refine ⟨_, t, local_refusal_at (realize := configured providers false replay) (c := c) (x := x)
    room era issued (.inl checked), call, reason, original, cause, rfl, ?_⟩
  cases reason <;> simp_all [ProofCause, classify]

open LocalOriginalFailuresJoinSplit in
/-- Reach the first invalid JoinSplit signature after all reached proof slots
have been normalized in source order. The worker does not allocate native
tree identifiers before this stop. -/
theorem invalid_joinSplit_signature_at {sdk providers} {c : Controller} {x : Candidate} {s : World}
    {job limit : Nat} {replay : Bool} {scope : MixedBlockValidation.Prepared} {proof call}
    (selected : StartupSelection sdk providers)
    (reached : AuthorizationPrefix sdk c.active.state x.source scope)
    (action : LocalOriginalGates.ActionSource scope)
    (state : (LocalOriginalRows.selectedPlan providers scope).InputSource)
    (proofs : JoinSplitPlan.ProofRoute.Source scope
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures (externalJobs providers.state (providers.receiptMode.jobs scope)))
      providers.proofRoute (suppliedRows providers replay x.receipts) proof)
    (source : SignatureFailure sdk scope (externalJobs providers.state (providers.receiptMode.jobs scope)) proof call)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c x) s (fun out _ =>
      out = .error (.finish (.joinSplitInputs (.localSignatureInvalid call.job.txIndex
        (sdk.adapter scope.prepared.era).label call.input)))) := by
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  have opened : Returned (backend providers) b := ⟨s,t,issued⟩
  have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured providers false replay
  have prepared := prepare_at_local (p := Concrete) (b := configured providers false replay b)
    (s := t) (c := c) (x := x.source)
    reached.preparation.prepare reached.preparation.rawSize laws
  have era := selected_era_from_preparation reached.preparation.prepare (reached.eraCheck selected)
  obtain ⟨ready, sprouted⟩ := reached.sproutCheck
  obtain ⟨token, authorized⟩ := action_at selected reached action
  have enabled : providers.state.enabled = true := by rw [selected.startup.state]; rfl
  have configuredAt : providers.config.isNone = false := by simp [selected.startup.selected]
  have proofOwner : providers.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
  have checked := selected_authorizer_refusal_at (x := x) selected.startup.action selected.startup.sprout
    prepared sprouted authorized
    (configured_signature_error (replay := replay) opened enabled (reached.eraCheck selected) configuredAt
      (LocalState.Plan.produce_complete state) proofOwner proofs.complete selected.startup.signatures source.normalize)
  exact ⟨_, t, local_refusal_at (realize := configured providers false replay) (c := c) (x := x)
    room era issued (.inl checked), rfl⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
