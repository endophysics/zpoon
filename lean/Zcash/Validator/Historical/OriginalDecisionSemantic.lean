import Zcash.Validator.Historical.OriginalDecisionValidate
import Zcash.Runtime.Historical.LocalOriginalDecisionSprout

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay WorkerPreparation WorkerAttempt WorkerAuthorization

private abbrev Concrete := WorkerLocalExecution.interpretations

local macro "readback%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.DecisionDomainReadback 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)

/-- Independent representation and capacity for the first two prepared
components. Existing anchors must have room; missing anchors and all
Action proof and signature equations are left undecided. -/
structure OriginalHeadDomain (parent : State) (input : Input) : Prop where
  sproutRoom : ∀ scope, LocalSource.Preparation parent input scope →
    SproutConstruction.OriginalWorkRoom parent.sprout (SproutSource.fromOriginal scope.commitments.projection)
  action : ActionReadbackDomain parent input

/-- On the independent Sprout room/readback domain every actual Sprout
refusal is an original anchor failure. -/
theorem original_sprout_refusal {parent input scope error}
    (prep : LocalSource.Preparation parent input scope) (frontiers : SproutConstruction.ParentFrontiers parent.sprout)
    (room : SproutConstruction.OriginalWorkRoom parent.sprout (SproutSource.fromOriginal scope.commitments.projection))
    (actual : MixedBlockValidation.prepareSprout scope = .error error) :
    ∃ tx ordinal, error = .sproutConstruction (.unknownAnchor tx ordinal) := by
  rcases SproutConstruction.originalSproutCases prep.original (prep.original.binding.2.1.symm ▸ prep.fold)
    frontiers.current frontiers.anchor room with
    ⟨_,passed⟩ | ⟨tx,ordinal,refused⟩
  · rw [actual] at passed
    cases passed
  · exact ⟨tx,ordinal,Except.error.inj (actual.symm.trans refused)⟩

/-- Primitive Action encodings and the shielded digest input do not decide
point admissibility, either signature role, or the aggregate proof. The
signature vector length is recovered from the original wire. -/
structure OriginalActionFields (parent : State) (input : Input) : Prop where
  encoding : ∀ (scope : MixedBlockValidation.Prepared), LocalSource.Preparation parent input scope →
    ∀ site : ActionAuthorization.Occurrence, site.Original scope.prepared scope.commitments.projection input.raw →
      site.tail.anchor.value < Zcash.Pools.Orchard.Statement.pallasQ ∧
      (∀ action ∈ site.component.actions, LocalOriginalFailuresAction.ActionEncoding action) ∧
      site.transaction.DigestDomain site.job.previousOutputs

theorem OriginalActionFields.ofPlans {parent input}
    (plans : ∀ (scope : MixedBlockValidation.Prepared), LocalSource.Preparation parent input scope →
      ∀ site : ActionAuthorization.Occurrence, site.Original scope.prepared scope.commitments.projection input.raw →
        ActionAuthorization.PlanDomain site) : OriginalActionFields parent input := by
  refine ⟨fun scope prep site original => ?_⟩
  have plan := plans scope prep site original
  exact ⟨plan.anchor, fun row mem => .ofDomain (plan.actions row mem), plan.digest⟩

theorem OriginalActionFields.readback {parent input} (fields : OriginalActionFields parent input) :
    ActionReadbackDomain parent input := by
  intro scope prep site original
  obtain ⟨anchor,actions,digest⟩ := fields.encoding scope prep site original
  exact ⟨anchor,original.signed_and_signatures.2.symm,actions,digest⟩

/-- Selection and independent Action field representations suffice to
interpret any reached negative preauthorization, without a supplied
proof or signature verdict. -/
theorem original_action_refusal {sdk p parent input scope error}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (fields : LocalOriginalFailuresAction.Domain scope input.raw)
    (actual : Ironwood.preauthorize p.checkAction p.actionMode scope = .error error) :
    LocalOriginalFailuresAction.Failure scope error :=
  (readback% originalAction_of_preauthorize) selected prep fields actual

/-- Exact source faults before local state or receipt production. The
preparation, anchor or Action certificate is independent of the worker. -/
inductive OriginalHeadFailure (p : Providers) (parent : State) (input : Input)
    (commitments : MixedBlockCommitments.Result) : Failure → Prop where
  | preparation {error} : LocalSource.PreparationConsensus error →
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error error →
      OriginalHeadFailure p parent input commitments (.prepare error)
  | sprout {scope tx ordinal} : LocalSource.Preparation parent input scope →
      MixedBlockValidation.prepareSprout scope = .error (.sproutConstruction (.unknownAnchor tx ordinal)) →
      OriginalSproutAnchor parent scope tx ordinal →
      OriginalHeadFailure p parent input commitments (.finish (.sproutConstruction (.unknownAnchor tx ordinal)))
  | action {scope ready error} : LocalSource.Preparation parent input scope →
      MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .error error →
      LocalOriginalFailuresAction.Failure scope error →
      LocalOriginalFailuresAction.OriginalOccurrence scope input.raw error →
      OriginalHeadFailure p parent input commitments (.localAction error)

def OriginalHeadPassed (p : Providers) (parent : State) (input : Input) : Prop :=
  ∃ (scope : MixedBlockValidation.Prepared) (ready : MixedBlockValidation.SproutReady scope)
      (token : Ironwood.Preauthorized p.checkAction p.actionMode scope),
    LocalSource.Preparation parent input scope ∧ MixedBlockValidation.prepareSprout scope = .ok ready ∧
      Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token

/-- Decide from source inputs whether preparation or one of the first two
prepared gates refuses. No later gate, still less a successful Script,
is part of this source classification. -/
theorem original_head_cases {sdk p parent input era commitments}
    (selected : LocalSource.StartupSelection sdk p) (prior : StateInvariant parent)
    (domain : LocalSource.LocalDecisionDomain sdk parent input era commitments)
    (sprout : SproutConstruction.ParentFrontiers parent.sprout) (data : OriginalHeadDomain parent input) :
    OriginalHeadPassed p parent input ∨ ∃ f, OriginalHeadFailure p parent input commitments f := by
  rcases domain.prepare_cases prior with ⟨scope,prep⟩ | ⟨error,semantic,failed⟩
  · rcases SproutConstruction.originalSproutCases prep.original (prep.original.binding.2.1.symm ▸ prep.fold)
      sprout.current sprout.anchor
      (data.sproutRoom scope prep) with ⟨ready,sprouted⟩ | ⟨tx,ordinal,failed⟩
    · cases action : Ironwood.preauthorize p.checkAction p.actionMode scope with
      | ok token => exact .inl ⟨scope,ready,token,prep,sprouted,action⟩
      | error error =>
        have original := original_action_refusal selected prep (data.action scope prep) action
        exact .inr ⟨_,.action prep sprouted action original (original.originalOccurrence prep.original.commitments.projection)⟩
    · exact .inr ⟨_,.sprout prep failed ⟨prep.original.binding.1,LocalSource.UnknownSproutAnchor.of_prepare failed⟩⟩
  · exact .inr ⟨_,.preparation semantic failed⟩

private theorem OriginalHeadFailure.mapped {p parent input commitments f}
    (source : OriginalHeadFailure p parent input commitments f) : checkError 1 f = .rejected f := by
  cases source with
  | @preparation error semantic _ =>
    cases error with
    | transactionRoot => rfl
    | prepare reason =>
      cases reason with
      | rejected phase reason =>
        cases phase with
        | prepare =>
          obtain ⟨parent,profile,receipt⟩ := semantic
          cases reason <;> first | rfl | exact (parent rfl).elim | exact (profile rfl).elim | exact (receipt rfl).elim
        | _ => exact semantic.elim
      | _ => exact semantic.elim
    | _ => exact semantic.elim
  | sprout => rfl
  | action _ _ _ original _ =>
    rcases original.cause with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl,invalid⟩
    · rfl
    · rfl
    · exact (PreparedSourceDiagnostic.actionField invalid).publicError

/-- An original prefix fault excludes every source successor, not just a
child proposed by a particular checker. Later defects are unrestricted. -/
theorem OriginalHeadFailure.noAllowed {sdk p parent input era commitments f}
    (selected : LocalSource.StartupSelection sdk p) (prior : StateInvariant parent)
    (domain : LocalSource.LocalDecisionDomain sdk parent input era commitments)
    (source : OriginalHeadFailure p parent input commitments f) :
    ¬ ∃ child, LocalSource.Allowed sdk parent input child := by
  cases source with
  | preparation _ failed => exact domain.toDecisionFrame.noAllowed prior failed
  | sprout prep failed _ =>
    rintro ⟨child,scope,sprout,completed,allowed⟩
    cases prep.eq allowed.preparation
    obtain ⟨_,passed⟩ := LocalSource.AuthorizationPrefix.sproutCheck
      (sdk := sdk) ⟨prep,allowed.era,sprout,allowed.sproutFrontiers⟩
    rw [failed] at passed
    cases passed
  | action prep _ failed _ _ =>
    rintro ⟨child,scope,sprout,completed,allowed⟩
    cases prep.eq allowed.preparation
    obtain ⟨_,passed⟩ := LocalSource.action_at selected ⟨prep,allowed.era,sprout,allowed.sproutFrontiers⟩
      (allowed.authorization selected.saplingKey).action
    rw [failed] at passed
    cases passed

set_option maxHeartbeats 1300000 in
private theorem OriginalHeadFailure.attempt {sdk p c input era commitments s limit job f}
    (selected : LocalSource.StartupSelection sdk p) (prior : StateInvariant c.active.state)
    (domain : LocalSource.LocalDecisionDomain sdk c.active.state input era commitments)
    (source : OriginalHeadFailure p c.active.state input commitments f) (room : c.generation < limit)
    (host : LocalSource.IssueAt p job s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s (fun out _ => out = .error f) := by
  cases source with
  | preparation _ stopped => exact domain.toDecisionFrame.stoppedAttempt selected prior stopped room host
  | sprout prep stopped _ | action prep sprouted stopped _ _ =>
    obtain ⟨_,t,_,advance,audit⟩ := host.issue
    obtain ⟨b,issued,_⟩ := backend_issue_at advance audit
    let live := configured p false false b
    let raw := LocalSource.candidate input
    have opened : Returned (backend p) b := ⟨s,t,issued⟩
    have laws := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
    have prepared := prepare_at_local (p := Concrete) (b := live) (s := t) (c := c) (x := input)
      prep.prepare prep.rawSize laws
    have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
    have era := selected_era_from_preparation prep.prepare
      (LocalOriginalRows.checkEra selected.startup (same.symm ▸ domain.deployment.2.2))
    refine ⟨.error _,t,local_refusal_at room era issued (.inr ?_),rfl⟩
    first
    | exact selected_sprout_error_at (x := raw) selected.startup.action selected.startup.sprout prepared stopped
    | exact selected_action_refusal_at (x := raw) selected.startup.action selected.startup.sprout prepared sprouted stopped

/-- Healthy issuance and mandatory storage of the two reached append
operations. The private verdict is not a host premise. Later services
still have the explicit open-dispatch partition. -/
structure OriginalHeadHost (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) : Prop where
  openDispatch : OriginalDecisionHost memory s h i x path
  sealedRefusal : JoinSplitRejectionHost memory s h i x path

/-- Before state production, an admitted original either reaches the later
partition or actually returns its semantic preparation/anchor/Action
rejection. The first fault can coexist with arbitrary later faults. -/
theorem validate_original_head_decision {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source) (data : OriginalHeadDomain path.state x.source)
    (host : OriginalHeadHost memory s h i x path) (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (OriginalHeadPassed i.provider path.state x.source ∧ ∃ j, LiveAt memory sdk root h j t ∧
        OriginalValidationAt memory sdk s h i j x path commitments out) ∨
      ∃ j f, out = .error (.rejected f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
        OriginalHeadFailure i.provider path.state x.source commitments f ∧
        ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) := by
  obtain ⟨selected⟩ := current.selection
  have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  rcases original_head_cases selected prior domain parent.sprout data with passed | ⟨f,fault⟩
  · exact (validate_original_decision current received domain parent host.openDispatch finalize).weaken
      (by intro _ _ reached; exact .inl ⟨passed,reached⟩)
  · refine (validatedStop (reason := (· = f)) current received ?_ finalize).weaken ?_
    · intro start spool failed ctx entry locked started
      obtain ⟨⟨job,issued⟩,rows⟩ := host.sealedRefusal start spool failed ctx entry locked started
      obtain ⟨_,stop,ran,answerEq⟩ := fault.attempt (c := parentController i path)
        selected prior domain (Nat.lt_succ_self i.generation) issued
      rw [answerEq] at ran
      have kind := (show Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked from by
        unfold Selection.classify
        split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide))
      exact ⟨f,stop,ran,rows f stop ran,rfl,kind.1,kind.2⟩
    · rintro _ _ ⟨j,observed,ret,live,refused,same⟩
      subst observed
      exact .inr ⟨j,f,ret.trans (congrArg Except.error fault.mapped),live,refused,fault,fault.noAllowed selected prior domain⟩

private theorem checkError_rejects_same {actual cause} (mapped : checkError 1 actual = .rejected cause) :
    actual = cause := by
  cases actual <;> simp only [checkError, refusal_cause] at mapped
  all_goals first | (solve | cases mapped) | exact (rejected_site mapped).1.symm

/-- Narrow a sealed observed rejection from the exhaustive public
partition to the indexed original gate. No source-positive host theorem,
no assumption of absence of an allowed successor, and no new check are
used to read the selected attempt's entry and stop worlds. -/
theorem OriginalValidationAt.rejectionReadback
    {memory sdk h i j s x path era commitments cause out}
    (selection : LocalSource.StartupSelection sdk i.provider)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (fields : ActionReadbackDomain path.state x.source)
    (observed : OriginalValidationAt memory sdk s h i j x path commitments out)
    (rejected : out = .error (.rejected cause)) :
    ∃ entry stop, OriginalValidateAttempt memory s h i x path entry stop (.error cause) ∧
      RefusedAt i j x 1 cause ∧ checkError 1 cause = .rejected cause ∧
      ((∃ reason, cause = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadbackAt sdk i.provider (parentController i path) x.source scope entry stop stage cause) := by
  obtain ⟨entry,stop,answer,attempt,meaning,effect⟩ := observed
  cases effect with
  | checked => cases rejected
  | withheld => cases rejected
  | @refused f refusal =>
    have mapped := Except.error.inj rejected
    have same := checkError_rejects_same mapped
    subst f
    change OriginalDecisionFailureAt sdk i.provider (parentController i path) x.source commitments entry cause at meaning
    refine ⟨entry,stop,attempt,refusal,mapped,?_⟩
    cases meaning with
    | issue => cases mapped
    | preparation semantic failed => exact .inl ⟨_,rfl,semantic,failed⟩
    | prepared prep dispatch _ =>
      have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
      obtain ⟨_,_,_,_,_,_,actual⟩ := attempt
      obtain ⟨stage,source⟩ := (readback% preparedRejectionAt_of_dispatch) selection prep
        (same.symm ▸ domain.deployment.2.2) (fields _ prep) mapped actual dispatch
      exact .inr ⟨_,stage,prep,source⟩

end Zcash.Validator.Historical.Proofs
