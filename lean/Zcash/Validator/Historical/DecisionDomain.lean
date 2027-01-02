import Zcash.Validator.Historical.Outcomes
import Zcash.Runtime.Historical.LocalDecisionDomain
import Zcash.Runtime.Historical.LocalDecisionDomainSigops

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay

private theorem preparePublicError {reason : MixedBlockValidation.Error}
    (semantic : LocalSource.PreparationConsensus reason) :
    checkError 1 (.prepare reason) = .rejected (.prepare reason) ∧
      Selection.classify (.prepare reason) = .rejected := by
  cases reason with
  | transactionRoot => exact ⟨rfl,rfl⟩
  | prepare rule =>
    cases rule with
    | rejected stage r =>
      cases stage with
      | prepare =>
        obtain ⟨parent,profile,receipt⟩ := semantic
        cases r <;> first | exact ⟨rfl,rfl⟩ | exact (parent rfl).elim |
          exact (profile rfl).elim | exact (receipt rfl).elim
      | _ => exact False.elim semantic
    | _ => exact False.elim semantic
  | _ => exact False.elim semantic

/-- Issuance and mandatory append/sealing for the actual reached check. The
worker's answer is not supplied by this host contract. -/
abbrev PreparationRefusalHost := JoinSplitRejectionHost

/-- Failure to admit *any independently prepared source scope* on the
selected local decision domain yields a concrete public semantic rejection.
The returned cause is the reached preparation obligation; both active and
side paths are retained. Nothing is assumed about either validator answer. -/
theorem validate_unprepared {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (unprepared : ¬ ∃ scope, LocalSource.Preparation path.state x.source scope)
    (host : PreparationRefusalHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j reason,
      out = .error (.rejected (.prepare reason)) ∧ LocalSource.PreparationConsensus reason ∧
      MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason ∧
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.prepare reason)) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  rcases domain.prepare_cases invariant with prepared | ⟨reason,semantic,stopped⟩
  · exact (unprepared prepared).elim
  have diagnostic := preparePublicError semantic
  refine (validatedStop (reason := (· = .prepare reason)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨_,v,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
      (c := parentController i path) selected invariant stopped (Nat.lt_succ_self _) issue
    refine ⟨_,v,ran,rows _ v ran,rfl,?_,?_⟩ <;> rw [diagnostic.2] <;> decide
  · rintro _ _ ⟨j,_,ret,live,refused,rfl⟩
    exact ⟨j,reason,ret.trans (congrArg Except.error diagnostic.1),semantic,stopped,
      domain.toDecisionFrame.noAllowed invariant stopped,live,refused⟩

/-- An actual semantic refusal of a fresh local submission precludes every
source successor, whenever the positive path has independent adequate
resources and reached-host support. It is not necessary to posit a case
classification or know which proof or preparation rule failed. -/
theorem rejected_excludes_allowed {memory sdk root h i s t x path f}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (actual : validate h x 1 s = .ok (.error (.rejected f)) t)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child := by
  rintro ⟨child,allowed⟩
  obtain ⟨_,_,accepted,_,_,rfl,_⟩ := validate_complete current received allowed (positive child allowed) finalize
  cases (EST.Out.ok.inj (actual.symm.trans accepted)).1

/-- The modeled causes on the preparation/sigops decision domain. Each is
bound to the actual original scope, not a purported checker result or a
different branch. A deferred receipt clock or operational failure cannot
inhabit this relation. -/
inductive DecisionRejection (parent : State) (input : Input)
    (commitments : MixedBlockCommitments.Result) : Failure → Prop where
  | preparation {reason} : LocalSource.PreparationConsensus reason →
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason →
      (¬ ∃ scope, LocalSource.Preparation parent input scope) →
      DecisionRejection parent input commitments (.prepare reason)
  | sigops {scope} : LocalSource.Preparation parent input scope →
      Zcash.Types.maxBlockSigops < (LocalSource.sigopsPlan scope).total →
      DecisionRejection parent input commitments (.finish (.completion .sigops))

/-- A reached source cause is sufficient independently of any host model. -/
theorem DecisionRejection.noAllowed {sdk parent input commitments f}
    (cause : DecisionRejection parent input commitments f) :
    ¬ ∃ child, LocalSource.Allowed sdk parent input child := by
  cases cause with
  | preparation _ _ no =>
    rintro ⟨child,allowed⟩
    obtain ⟨scope,reached,_⟩ := allowed.preparation
    exact no ⟨scope,reached⟩
  | sigops prep excess => exact prep.noAllowed_of_excess_sigops excess

/-- The two relevant physically healthy branches of the preparation/sigops
domain. Only reached services are used; neither field is a validator answer. -/
structure DecisionRefusalHost (memory : Memory) (entry : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) : Prop where
  preparation : PreparationRefusalHost memory entry h i x path
  sigops : LateRefusalHost memory entry h i x path (.finish (.completion .sigops))

/-- If preparation is reached, the negative theorem identifies the precise
late sigops cause, without an unprepared or arbitrary-failure alternative. -/
theorem validate_prepared_no_allowed {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prep : LocalSource.Preparation path.state x.source scope)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : LateRefusalHost memory s h i x path (.finish (.completion .sigops)))
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.finish (.completion .sigops))) ∧
      Zcash.Types.maxBlockSigops < (LocalSource.sigopsPlan scope).total ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.finish (.completion .sigops))) := by
  rcases (domain.noAllowed_iff tail).mp no with unprepared | ⟨other,reached,excess⟩
  · exact (unprepared ⟨scope,prep⟩).elim
  · cases prep.eq reached
    obtain ⟨selected⟩ := current.selection
    obtain ⟨schedule,sprout,completed,child,parts⟩ := tail scope prep
    refine (validate_late_invalid current received
      (parts.reachedExcess prep domain.toDecisionFrame selected schedule excess) host finalize).weaken ?_
    rintro _ _ ⟨j,ret,live,refused⟩
    exact ⟨j,ret,excess,live,refused⟩

/-- Absence of an allowed successor actually causes semantic rejection on
the independently supported preparation/sigops domain. The absence entails a
preparation obligation failed, or the already prepared input exceeded the real
original sigops limit. The interpretation does not extend to an arbitrary
failed proof, failed authorizer, or operationally interrupted session. -/
theorem validate_no_allowed {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : DecisionRefusalHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f,
      out = .error (.rejected f) ∧ DecisionRejection path.state x.source commitments f ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f) := by
  rcases (domain.noAllowed_iff tail).mp no with unprepared | ⟨scope,prep,excess⟩
  · exact (validate_unprepared current received domain unprepared host.preparation finalize).weaken
      (by rintro _ _ ⟨j,reason,ret,semantic,atRule,_,live,refused⟩
          exact ⟨j,_,ret,.preparation semantic atRule unprepared,live,refused⟩)
  · exact (validate_prepared_no_allowed current received domain prep tail host.sigops finalize no).weaken
      (by rintro _ _ ⟨j,ret,count,live,refused⟩; exact ⟨j,_,ret,.sigops prep count,live,refused⟩)

/-- The actual public observation of semantic rejection is equivalent to
absence of an allowed source successor on this decision domain. The reverse
direction also works for any actual semantic cause, even before its reached
rule has been inspected. In either direction no source-case judgment is
assumed. -/
theorem validate_rejected_iff_no_allowed {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : DecisionRefusalHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) := by
  constructor
  · rintro ⟨f,t,ran⟩
    exact rejected_excludes_allowed current received ran positive finalize
  · intro no
    obtain ⟨_,t,ran,j,f,rfl,_,_,_⟩ := validate_no_allowed current received domain tail host finalize no
    exact ⟨f,t,ran⟩

/-- On the scoped decision domain an actual public rejection moreover has
the same independently derived source cause, regardless of optional report
delivery. -/
theorem validate_rejected_source {memory sdk root h i s t x path era commitments f}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : DecisionRefusalHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected f)) t) :
    ∃ j, DecisionRejection path.state x.source commitments f ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f := by
  have no := rejected_excludes_allowed current received actual positive finalize
  obtain ⟨out,u,ran,j,cause,rfl,source,live,refused⟩ :=
    validate_no_allowed current received domain tail host finalize no
  have same := EST.Out.ok.inj (actual.symm.trans ran)
  have fEq := Error.rejected.inj (Except.error.inj same.1)
  cases same.2
  cases fEq
  exact ⟨j,source,live,refused⟩

/-- A defined source-late failure is not reclassified as a provider or
capacity diagnostic by the public check adapter. -/
theorem late_decision_public_error {sdk providers parent input f}
    (cause : LocalSource.LateInvalid sdk providers parent input f) :
    checkError 1 f = .rejected f := by
  cases cause with
  | sigops => rfl
  | finalization _ _ _ bad =>
    rcases bad.rule with rfl | rfl | rfl | rfl <;> rfl
  | @sapling scope keys phgr groth job error _ _ reached =>
    have consensus := reached.consensus
    cases error with
    | signature failure =>
      cases failure with
      | fields _ issue => cases issue <;> first | rfl | cases consensus
      | _ => first | rfl | cases consensus
    | shape => cases consensus
    | proof _ _ failure => cases failure <;> first | rfl | cases consensus

/-- The selected old history commitment is rejected in the actual worker,
before any history-append or final installation check. The original source
excludes every successor, independently of resourcing and the worker's
answer. A normal sigops count poses no restriction on this failure. -/
theorem validate_retained_commitment_mismatch {memory sdk root h i s x path scope phgr groth keys expected}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (earlier : LocalSource.LatePrefix sdk i.provider path.state x.source scope phgr groth)
    (selected : i.provider.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (schedule : LocalSource.BeforeCommitmentSchedule i.provider scope)
    (target : LocalSource.RetainedCommitmentTarget scope.prepared expected)
    (wrong : scope.prepared.block.commitment ≠ expected)
    (host : LateRefusalHost memory s h i x path (.finish (.completion .commitment)))
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.finish (.completion .commitment))) ∧
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.finish (.completion .commitment))) := by
  rcases schedule.retainedCases earlier selected sapling target with passed | ⟨bad,noSuccessor⟩
  · have conflict := passed Zcash.Types.Hash32.zero none
    rw [target.check] at conflict
    exact (wrong (of_decide_eq_true conflict)).elim
  · exact (validate_late_invalid current received bad host finalize).weaken
      (by rintro _ _ ⟨j,out,live,refusal⟩; exact ⟨j,out,noSuccessor,live,refusal⟩)

open Zcash.Chain.Historical in
/-- A sealed refusal preserves each previously retained parent token, not
just the incumbent. Its immutable source and notice are unchanged. -/
theorem RefusedAt.parent_retained {h i j x budget f value path}
    (refused : RefusedAt i j x budget f) (parent : RetainedAt h i value path) :
    RetainedAt h j value path := by
  constructor
  · exact parent.key
  · simpa only [Selection.findTip, refused.retained.tips] using parent.hit
  · exact parent.child
  · exact parent.source
  · simpa only [refused.retained.notices] using parent.parent

end Zcash.Validator.Historical.Proofs
