import Zcash.Validator.Historical.ReachableDecision
import Zcash.Validator.Historical.OriginalDecisionSemantic
import Zcash.Validator.Historical.SaplingDecisionDomain
import Zcash.Validator.Historical.StateDecisionDomain
import Zcash.Validator.Historical.CompletionDecisionDomain
import Zcash.Validator.Historical.OriginalRejection

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay

/-- The extra domain of the semantic converse. All prepared fields refer to
an independently prepared original. No receipt vector, checker answer,
classification of component errors, or validity of a signature is a field.
For old headers requiring a predecessor commitment the profile must select
an actual history window at the parent, including at a new epoch boundary. -/
structure OriginalSupport (parent : State) (input : Input) : Prop where
  action : OriginalActionFields parent input
  sprout : ∀ scope, LocalSource.Preparation parent input scope →
    SproutConstruction.OriginalWorkRoom parent.sprout (SproutSource.fromOriginal scope.commitments.projection)
  sapling : ∀ scope, LocalSource.Preparation parent input scope → SaplingDecisionDomain scope
  state : ∀ scope, LocalSource.Preparation parent input scope → StateDecisionDomain scope
  window : ∀ scope, LocalSource.Preparation parent input scope → scope.prepared.effective.headerRoot = .parentHistory →
    ∃ w, CheckedHistory.sourceWindowAt parent.profile.consensus parent.height = some w

/-- Sufficient primitive services for a rejection, conditional on reaching
the capture. No checked result, failure location, or admissible successor
is supplied. Positive validation uses its own measured resource contract. -/
structure OriginalServices (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) : Prop where
  dispatch : DecisionDispatchHost memory s h i x path
  capture : ∀ scope, LocalSource.Preparation path.state x.source scope →
    ∀ start spool failed ctx entry, CommandLock memory h s start →
      Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx entry →
      PreparedCapturePrefix i.provider scope → ∃ job, LocalSource.FinishIssueAt i.provider job entry

/-- A nonempty chronology at the selected parent gives a real cache, not
just an agreement implication conditional on the cache being present. -/
private theorem parentHistory {parent input scope} (prep : LocalSource.Preparation parent input scope)
    (read : ParentRead parent input) (support : OriginalSupport parent input)
    (requiresParent : scope.prepared.effective.headerRoot = .parentHistory) :
    scope.prepared.before.history.isSome = true := by
  obtain ⟨_,prior,_⟩ := read.history
  obtain ⟨w,window⟩ := support.window scope prep requiresParent
  have cache := prior.2.2
  rw [window] at cache
  obtain ⟨stored,_,present,_⟩ := cache
  rw [prep.original.binding.1,present]
  rfl

/-- Derive the component classifier used by the prepared attempt theorem.
In particular the successful normalization prefix determines the actual
JoinSplit schedule; a successful producer then determines the woven rows. -/
theorem OriginalSupport.components {sdk p parent input era commitments scope}
    (support : OriginalSupport parent input) (selected : LocalSource.StartupSelection sdk p)
    (domain : LocalSource.LocalDecisionDomain sdk parent input era commitments)
    (read : ParentRead parent input) (prep : LocalSource.Preparation parent input scope) :
    PreparedSemanticDomain p scope := by
  have eraAt := original_supported domain prep
  exact {
    sprout := fun _ => original_sprout_refusal prep read.sprout (support.sprout scope prep)
    state := fun entered _ failed =>
      StateDecisionDomain.state selected.startup prep read (support.state scope prep) entered failed
    proof := fun _ => joinSplitProofDomain selected.startup prep
    signature := fun _ => joinSplitSignatureDomain selected.startup prep eraAt
    rows := fun entered => preparedRows_of_capture selected.startup prep selected.script entered
      (joinSplitSchedules selected.startup prep eraAt entered.2)
    sapling := (support.sapling scope prep).classify prep
    completion := fun _ _ _ _ _ => preparedCompletionSupply_of_original selected prep read
      (parentHistory prep read support) }

/-- Under adequate services, an empty successor set gives a semantic stop,
not just an arbitrary error. The input need not have prepared successfully.
Both branches leave a live interpreted registry at the actual return world. -/
theorem validate_original_no_allowed {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (support : OriginalSupport path.state x.source) (host : OriginalServices memory s h i x path)
    (finish : Finalize memory s h i (checkCommand x))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f, out = .error (.rejected f) ∧
      LiveAt memory sdk root h j t ∧ RegistryRead j ∧ RefusedAt i j x 1 f ∧
      ((∃ reason, f = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          LocalSource.PreparationFault path.state x.source commitments reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧ PreparedSourceDiagnostic f ∧
          PreparedRejectionReadback sdk i.provider path.state x.source scope stage f ∧
          PreparedIndexedFailure sdk i.provider path.state x.source scope stage f)) := by
  have domain := original.domain origin current received
  by_cases prepared : ∃ scope, LocalSource.Preparation path.state x.source scope
  · obtain ⟨scope,prep⟩ := prepared
    obtain ⟨selected⟩ := current.selection
    have read := current.parentRead origin received
    have rules := support.components selected domain read prep
    refine (validate_prepared_no_allowed_semantic current received domain prep support.action.readback read
      rules ⟨host.dispatch,host.capture scope prep⟩ finish no).weaken ?_
    rintro _ _ ⟨j,f,stage,rejected,live,refusal,cause,reached⟩
    refine ⟨j,f,rejected,live,live.registryRead origin,refusal,.inr ⟨scope,stage,prep,cause,reached,?_⟩⟩
    obtain ⟨c,entry,stop,parent,atStage⟩ := reached
    have atParent : LocalSource.Preparation c.active.state x.source scope := parent.symm ▸ prep
    rw [← parent]
    exact atStage.indexed selected atParent (original_supported domain prep) cause.publicError
  · have refusalHost : PreparationRefusalHost memory s h i x path := by
      intro u spool failed context t lock started
      obtain ⟨issue,_,rows⟩ := host.dispatch u spool failed context t lock started
      exact ⟨issue,rows⟩
    refine (validate_unprepared current received domain prepared refusalHost finish).weaken ?_
    rintro _ _ ⟨j,reason,rejected,semantic,failed,_,live,refusal⟩
    have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    exact ⟨j,_,rejected,live,live.registryRead origin,refusal,
      .inl ⟨reason,rfl,semantic,domain.preparationFault prior failed,failed⟩⟩

/-- No hypothesis selects a proof, signature, Script, or completion outcome.
The resource direction for an allowed child is quantified over source
witnesses; it is not a request for a successful worker observation. -/
theorem validate_original_rejected_iff_no_allowed {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (support : OriginalSupport path.state x.source) (host : OriginalServices memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finish : Finalize memory s h i (checkCommand x)) :
    (∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ↔
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) := by
  constructor
  · rintro ⟨_,_,ran⟩
    exact (validate_error_iff_no_allowed_dispatch current received (original.domain origin current received)
      (current.parentRead origin received) host.dispatch positive finish).mp ⟨_,_,ran⟩
  · intro no
    obtain ⟨_,t,ran,_,f,rfl,_⟩ := validate_original_no_allowed current received origin original support host finish no
    exact ⟨f,t,ran⟩

end Zcash.Validator.Historical.Proofs
