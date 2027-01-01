import Zcash.Runtime.Historical.LocalDecisionDomainPreparation
import Zcash.Runtime.Historical.LocalSourceFailure

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open WorkerReplay WorkerPreparation WorkerAttempt WorkerAuthorization

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- The decision frame is stronger than wire reception, but does not require
header, transaction, authorization or completion validity. -/
theorem DecisionFrame.represented {sdk parent input era commitments}
    (domain : DecisionFrame sdk parent input era commitments) : Represented input :=
  ⟨_, LocalOriginalGates.originalFrame domain.original.projection⟩

/-- A pure preparation refusal excludes *every* original source successor.
The original projection cannot be changed to get a different answer. -/
theorem DecisionFrame.noAllowed {sdk parent input era commitments reason}
    (domain : DecisionFrame sdk parent input era commitments) (valid : StateInvariant parent)
    (stop : MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason) :
    ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child, allowed⟩
  obtain ⟨_,_,passed⟩ := allowed.preparation
  rw [domain.prepare valid, stop] at passed
  cases passed

/-- A reached refusal of the preparation phase returns before authorizer
allocation, completion and success diagnostics. The physical premise supplies
issuance only. -/
theorem DecisionFrame.stoppedAttempt {sdk providers c input era commitments reason s job limit}
    (selected : StartupSelection sdk providers) (valid : StateInvariant c.active.state)
    (domain : DecisionFrame sdk c.active.state input era commitments)
    (stop : MixedBlockValidation.prepareFromResult c.active.state commitments input.receivedAt = .error reason)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false false) c (candidate input)) s
      (fun out _ => out = .error (.prepare reason)) := by
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  let live := configured providers false false b
  have opened : Returned (backend providers) b := ⟨s,t,issued⟩
  have digests := (issuedLocalDigests (p := Concrete) selected.startup.localHash
    rfl rfl opened).configured providers false false
  obtain ⟨_,next,_⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  have eligible : providers.rejectsNextEra c.active.state = false := by
    simp [Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
      ExecutionConfig.deployment, domain.deployment.2.2]
  have arrived := domain.prepareAt valid digests rfl rfl t
  rw [stop] at arrived
  have stopped := selected_header_refusal_at (x := candidate input) selected.startup.action arrived
  exact ⟨_, t, local_refusal_at room eligible issued (.inr stopped), rfl⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
