import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalOriginalDecision

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay WorkerPreparation WorkerAttempt WorkerAuthorization

private abbrev Concrete := WorkerLocalExecution.interpretations

local macro "sourceRead%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Runtime.Historical.LocalSourceRead 0) ++
    `Zcash.Runtime.Historical.BranchProbe.LocalSource ++ n.getId)

private theorem checkedPreparation {sdk p c input limit} {ok : Checked c (LocalSource.candidate input)}
    (selected : LocalSource.StartupSelection sdk p) (prior : StateInvariant c.active.state)
    (ran : Returned (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) (.ok ok)) :
    LocalSource.Preparation c.active.state input ok.result.checked.scope := by
  obtain ⟨scope,_,source,prepared,done,_,_⟩ := (LocalSource.checked_original selected ran).state
  have owned : p.state.trees = true := by rw [selected.startup.state]; rfl
  obtain ⟨_,_,seen,_,_⟩ := done.localTrees source owned
  have exactScope := done.scope_eq
  change ok.result.checked.scope = scope at exactScope
  rw [exactScope]
  exact (sourceRead% preparationReadback) source prepared seen prior

/-- The selected failure at the issued attempt coordinate. An interruption
before the backend opens is not an observed preparation or source fault. -/
inductive OriginalDecisionFailureAt (sdk : Deployment) (p : Providers) (c : Controller)
    (input : Input) (commitments : MixedBlockCommitments.Result) (entry : World) : Failure → Prop where
  | issue {error stop} : backend p entry = .error error stop →
      OriginalDecisionFailureAt sdk p c input commitments entry .provider
  | preparation {reason} : LocalSource.PreparationConsensus reason →
      MixedBlockValidation.prepareFromResult c.active.state commitments input.receivedAt = .error reason →
      OriginalDecisionFailureAt sdk p c input commitments entry (.prepare reason)
  | prepared {scope f} : LocalSource.Preparation c.active.state input scope →
      LocalSource.PreparedDispatchFailure p (configured p false false) c (LocalSource.candidate input) scope entry f →
      LocalSource.OriginalPreparedStop p scope f →
      OriginalDecisionFailureAt sdk p c input commitments entry f

/-- An attempt's actual answer, together with the original selected stage.
The checked alternative retains the exact prepared original, reconstructed
row vector, finisher answer and successful postflight. -/
def OriginalDecisionAnswer (sdk : Deployment) (p : Providers) (c : Controller) (input : Input)
    (commitments : MixedBlockCommitments.Result) (entry : World) :
    Except Failure (Checked c (LocalSource.candidate input)) → Prop
  | .ok ok => LocalSource.Preparation c.active.state input ok.result.checked.scope ∧
      LocalSource.OriginalDecisionCompleted p ok.result
  | .error f => OriginalDecisionFailureAt sdk p c input commitments entry f

set_option maxHeartbeats 1300000 in
/-- Exhaustive decision of the actual local attempt on the independent
original-input domain. The only host condition is cleanup of reached IO
exceptions; neither issue nor any later authorizer or checker is assumed
to succeed. -/
theorem originalDecisionAttempt {sdk p c input era commitments s limit}
    (selected : LocalSource.StartupSelection sdk p) (invariant : StateInvariant c.active.state)
    (domain : LocalSource.LocalDecisionDomain sdk c.active.state input era commitments)
    (room : c.generation < limit)
    (cleanup : LocalSource.DispatchCleanup p (configured p false false) c (LocalSource.candidate input) s) :
    At (attemptWith p limit (configured p false false) c (LocalSource.candidate input)) s
      (fun answer _ => OriginalDecisionAnswer sdk p c input commitments s answer) := by
  let raw := LocalSource.candidate input
  let realize := configured p false false
  obtain ⟨_,next,_⟩ := LocalSource.header_policy_of_source invariant.profile domain.deployment.1 domain.deployment.2.1.1
  have eligible : p.rejectsNextEra c.active.state = false := by
    simp [Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
      ExecutionConfig.deployment, domain.deployment.2.2]
  obtain ⟨out,stop,ran,gate⟩ := LocalSource.attempt_returns_reached (limit := limit) cleanup
  refine ⟨out,stop,ran,?_⟩
  cases out with
  | ok checked =>
    have reached : Returned (attemptWith p limit realize c raw) (.ok checked) := ⟨s,stop,ran⟩
    exact ⟨checkedPreparation selected invariant reached,
      LocalSource.originalDecisionCompleted_of_attempt selected.startup rfl reached⟩
  | error f =>
    change OriginalDecisionFailureAt sdk p c input commitments s f
    cases issued : backend p s with
    | error e t =>
      cases gate with
      | budget bound => exact (Nat.not_lt_of_ge bound room).elim
      | era denied => rw [eligible] at denied; cases denied
      | refused opened _ => rw [issued] at opened; cases opened
      | fault stopped =>
        cases stopped with
        | issue => exact .issue issued
        | check opened _ | report opened _ _ => rw [issued] at opened; cases opened
    | ok b t =>
      let live := configured p false false b
      have opened : Returned (backend p) b := ⟨s,t,issued⟩
      have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash rfl rfl opened).configured p false false
      have prepareAt := domain.toDecisionFrame.prepareAt (c := c) (x := input) invariant digests rfl rfl t
      rcases domain.prepare_cases invariant with ⟨scope,prep⟩ | ⟨reason,semantic,failed⟩
      · rw [(domain.toDecisionFrame.preparation_iff invariant).mp prep] at prepareAt
        have prepared := gate.preparedFailure room eligible selected.startup.action selected.startup.sprout
          issued prepareAt
        have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
        exact .prepared prep prepared (prepared.originalStop selected.startup (same.symm ▸ domain.deployment.2.2) rfl)
      · rw [failed] at prepareAt
        have stopped := LocalSource.selected_header_refusal_at (x := raw) selected.startup.action prepareAt
        have actual := local_refusal_at (realize := realize) room eligible issued (.inr stopped)
        have same := Except.error.inj (EST.Out.ok.inj (ran.symm.trans actual)).1
        cases same
        exact .preparation semantic failed

end Zcash.Validator.Historical.Proofs
