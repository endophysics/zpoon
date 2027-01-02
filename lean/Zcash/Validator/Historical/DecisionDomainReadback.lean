import Zcash.Validator.Historical.DecisionDomain
import Zcash.Validator.Historical.Correspondence
import Zcash.Runtime.Historical.LocalLateDispatch

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerAuthorization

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

/-- The modeled negative partition. A late certificate includes the exact
original scope and strictly earlier successful components. The final
constructor deliberately does not equate lack of a late certificate to an
operational failure: it includes other consensus gates as well as typed
operational and deployment failures. -/
inductive ReachedDecisionFailure (sdk : Deployment) (providers : Providers) (parent : State)
    (input : Input) (commitments : MixedBlockCommitments.Result) : Failure → Prop where
  | preparation {reason} : LocalSource.PreparationConsensus reason →
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason →
      ReachedDecisionFailure sdk providers parent input commitments (.prepare reason)
  | late {scope f} : LocalSource.Preparation parent input scope →
      LocalSource.LateInvalid sdk providers parent input f →
      ReachedDecisionFailure sdk providers parent input commitments f
  | otherPrepared {scope f} : LocalSource.Preparation parent input scope →
      ¬ LocalSource.LateInvalid sdk providers parent input f →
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
  · obtain ⟨result,v,ran⟩ := LocalSource.attempt_returns (limit := i.generation + 1) cleanup
    cases result with
    | ok checked =>
      exact (no ⟨(recorded checked).after,LocalSource.allowed_of_checked_authorized selected ⟨t,v,ran⟩
        parent.sprout parent.note parent.history invariant LocalSource.actionReaderSound⟩).elim
    | error f =>
      refine ⟨f,v,ran,rows f v ran,?_,(stops f).1,(stops f).2⟩
      by_cases source : LocalSource.LateInvalid sdk i.provider path.state x.source f
      · exact .late prep source
      · exact .otherPrepared prep source
  · obtain ⟨_,v,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
      (c := parentController i path) selected invariant stopped (Nat.lt_succ_self _) issue
    exact ⟨_,v,ran,rows _ v ran,.preparation semantic stopped,(stops _).1,(stops _).2⟩

/-- Once an independently prepared scope is known, the public negative
partition has no preparation branch. In particular it applies unchanged
when the scope's exact count is at or below the sigops limit. The bounded
case does not require the other authorization or completion rules to pass. -/
theorem validate_prepared_no_allowed_dispatch {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prepared : LocalSource.Preparation path.state x.source scope)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f,
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f ∧
      ((out = .error (.rejected f) ∧ LocalSource.LateInvalid sdk i.provider path.state x.source f) ∨
        (out = .error (checkError 1 f) ∧ ¬ LocalSource.LateInvalid sdk i.provider path.state x.source f))) := by
  refine (validate_no_allowed_dispatch current received domain parent host finalize no).weaken ?_
  rintro _ _ ⟨j,f,out,live,refusal,reached⟩
  cases reached with
  | preparation _ failed =>
    have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    have ran := (domain.toDecisionFrame.preparation_iff invariant).mp prepared
    rw [failed] at ran
    cases ran
  | late _ cause =>
    exact ⟨j,f,live,refusal,.inl ⟨out.trans (congrArg Except.error (late_decision_public_error cause)),cause⟩⟩
  | otherPrepared _ residual => exact ⟨j,f,live,refusal,.inr ⟨out,residual⟩⟩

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

/-- An actual public semantic rejection in the larger domain excludes
every source successor and identifies the reached dispatch partition.
The conclusion keeps the distinction between an independently covered
late cause and a remaining prepared diagnostic. -/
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
  exact ⟨no,j,live,refusal,reached⟩

end Zcash.Validator.Historical.Proofs
