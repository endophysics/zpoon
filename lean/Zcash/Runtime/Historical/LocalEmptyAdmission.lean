import Zcash.Runtime.Historical.LocalHeaderPreparation
import Zcash.Runtime.Historical.LocalSourceFailure
import Zcash.Validation.Historical.MixedBlockProjectionProofs
import Zcash.Runtime.Historical.BranchRuntime
import Zcash.Chain.Historical.BranchExec
import Init.System.ST

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Upgrades.Historical
open JoinSplitPlan (Ed25519Deployment)
open WorkerReplay WorkerAttempt WorkerAuthorization

/-- The entire original wire frame contains zero transaction occurrences.
This is not a malformed frame, and it does not supply a commitment result
(which requires a nonempty transaction list). -/
def EmptyFrame (input : Input) : Prop :=
  ∃ view, Zcash.Block.Supported.ViewWireSpec (cursor input) view
    { cursor input with position := input.raw.size } ∧ view.transactions = []

theorem EmptyFrame.represented {input} (frame : EmptyFrame input) : Represented input := by
  obtain ⟨view, wire, _⟩ := frame
  exact ⟨view, wire⟩

/-- Exact decoding succeeds, so an empty original cannot be confused with
any supported-wire decoding error. -/
theorem EmptyFrame.decoded {input} (frame : EmptyFrame input) :
    ∃ view, Zcash.Block.Supported.decodeExact (cursor input) = .ok view ∧ view.transactions = [] := by
  obtain ⟨view, wire, empty⟩ := frame
  exact ⟨view, (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr wire, empty⟩

/-- Every independently admitted successor must project the very same wire
occurrences and have a nonempty transaction list. -/
theorem EmptyFrame.noAllowed {sdk parent input} (frame : EmptyFrame input) :
    ¬ ∃ child, Allowed sdk parent input child := by
  obtain ⟨view, wire, empty⟩ := frame
  rintro ⟨child, _, _, _, edge⟩
  let original := edge.preparation.original
  have projected := original.commitments.projection
  have same := (Zcash.Block.Supported.viewWireSpec_unique
    (LocalOriginalGates.originalFrame projected) wire).1
  have lengths := projected.occurrence_lengths
  rw [same, empty, List.length_nil] at lengths
  exact original.admission.shape.2.1 (List.length_eq_zero_iff.mp lengths.symm)

/-- The next retained deployment permits entering the selected local checker;
no contextual header check or later authorizer is reached for this frame. -/
structure EmptyAdmission (sdk : Ed25519Deployment) (parent : State) (input : Input) : Prop where
  frame : EmptyFrame input
  deployment : ∃ era, SupportedDeployment sdk parent era

abbrev emptyAdmissionCause : Failure := .prepare (.staged (.commitment .empty))

private theorem EmptyFrame.preflight {input} (frame : EmptyFrame input) :
    MixedBlockCommitments.Staged.preflight (cursor input) = .error (.commitment .empty) := by
  obtain ⟨view, decoded, empty⟩ := frame.decoded
  simp [MixedBlockCommitments.Staged.preflight, MixedBlockProjection.planExact, decoded,
    MixedBlockProjection.planFromView, empty, MixedBlockProjection.planTransactions,
    MixedBlockCommitments.checkCount, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- The actual issued local checker stops at the original zero count before
any digest exchange. The only physical checker premise is issuance. -/
theorem EmptyAdmission.attemptAt {sdk providers c input s job limit replay}
    (source : EmptyAdmission sdk c.active.state input)
    (selected : StartupSelection sdk providers) (valid : StateInvariant c.active.state)
    (room : c.generation < limit) (host : IssueAt providers job s) :
    At (attemptWith providers limit (configured providers false replay) c (candidate input)) s
      (fun out _ => out = .error emptyAdmissionCause) := by
  obtain ⟨era, deployment⟩ := source.deployment
  obtain ⟨_, next, early⟩ := header_policy_of_source valid.profile deployment.1 deployment.2.1.1
  have eligible : providers.rejectsNextEra c.active.state = false := by
    simp [Providers.rejectsNextEra, selected.startup.selected, next, ExecutionConfig.supportsEra,
      ExecutionConfig.deployment, deployment.2.2]
  obtain ⟨_, t, _, advance, audit⟩ := host.issue
  obtain ⟨b, issued, _⟩ := backend_issue_at advance audit
  let live := configured providers false replay b
  have preflight := source.frame.preflight
  unfold cursor at preflight
  have prepared : (prepareM live c input).run t = .ok (.ok (.error (.staged (.commitment .empty)))) t := by
    simp only [prepareM, MixedBlockValidation.prepareExactM, early, Bool.false_eq_true, ↓reduceIte,
      MixedBlockCommitments.Staged.decodeExactM, preflight]
    rfl
  have checked := selected_header_refusal_at (x := candidate input) selected.startup.action prepared
  exact ⟨_, t, local_refusal_at room eligible issued (.inr checked), rfl⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
