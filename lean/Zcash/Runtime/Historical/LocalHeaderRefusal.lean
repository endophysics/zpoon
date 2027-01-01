import Zcash.Runtime.Historical.LocalHeaderPreparation
import Zcash.Runtime.Historical.LocalSourceFailure

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical (Block)

abbrev headerVersionCause : Failure := .prepare (.prepare (.rejected .prepare .headerVersion))
abbrev headerClockCause : Failure := .prepare (.prepare .localFuture)
abbrev headerParentCause : Failure := .prepare (.prepare (.rejected .prepare .parent))

/-- Identify the first reached header refusal on the original projection. A
clock stop or a mismatch with the selected parent is not consensus rejection. -/
inductive HeaderStop (parent : State) (input : Input) (block : Block) : Failure → Prop where
  | version3 : block.parentHash = parent.tip → block.version = 3 →
      HeaderStop parent input block headerVersionCause
  | deferred : DeferredClock parent input block → HeaderStop parent input block headerClockCause
  | wrongParent : block.parentHash ≠ parent.tip → HeaderStop parent input block headerParentCause

private theorem HeaderStop.header {parent input block f} (source : HeaderStop parent input block f) :
    ∃ reason, f = .prepare (.prepare reason) ∧ headerChecks parent block input.receivedAt = .error reason := by
  cases source with
  | version3 same version =>
    exact ⟨_, rfl, by simp [headerChecks, require, bind, Except.bind, same, version]⟩
  | deferred clock => exact ⟨_, rfl, clock.header⟩
  | wrongParent mismatch =>
    exact ⟨_, rfl, by simp [headerChecks, require, bind, Except.bind, mismatch]⟩

theorem HeaderStop.notStale {parent input block f} (source : HeaderStop parent input block f) :
    classify f ≠ .stale := by cases source <;> decide

theorem HeaderStop.notChecked {parent input block f} (source : HeaderStop parent input block f) :
    classify f ≠ .checked := by cases source <;> decide

/-- The selected local attempt returns the original reached header cause in
the issuance world. No authorizer, completion or success diagnostic runs. -/
theorem header_attempt_at {sdk providers c x era commitments f s job limit replay}
    (selected : StartupSelection sdk providers) (valid : StateInvariant c.active.state)
    (deployment : SupportedDeployment sdk c.active.state era)
    (reached : HeaderPrefix c.active.state x.source era commitments)
    (source : HeaderStop c.active.state x.source commitments.projection.block f)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c x) s (fun out _ => out = .error f) := by
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  let live := configured providers false replay b
  have opened : Returned (backend providers) b := ⟨s,t,issued⟩
  have digests := (issuedLocalDigests (p := WorkerLocalExecution.interpretations) selected.startup.localHash
    rfl rfl opened).configured providers false replay
  obtain ⟨atHeight,next,early⟩ := header_policy_of_source valid.profile deployment.1 deployment.2.1.1
  have eligible : providers.rejectsNextEra c.active.state = false := by
    simp [Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
      ExecutionConfig.deployment, deployment.2.2]
  obtain ⟨reason,cause,failed⟩ := source.header
  have prepared : (prepareM live c x.source).run t = .ok (.ok (.error (.prepare reason))) t :=
    reached.prepareAt (p := WorkerLocalExecution.interpretations) (b := live) (c := c) (x := x.source) (s := t)
      atHeight next early failed rfl rfl digests
  have checked : (selectedChecker providers live c x).run t =
      .ok (.ok (.error (.prepare (.prepare reason)))) t :=
    selected_header_refusal_at selected.startup.action prepared
  refine ⟨.error (.prepare (.prepare reason)),t,?_,congrArg Except.error cause.symm⟩
  exact local_refusal_at (realize := configured providers false replay) (c := c) (x := x)
    room eligible issued (.inr checked)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
