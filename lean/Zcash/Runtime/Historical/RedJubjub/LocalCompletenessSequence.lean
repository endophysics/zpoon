import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessEffects
import Zcash.Runtime.Historical.LocalSource

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch
open BranchProbe
open BranchProbe.WorkerReplay (World)
open LocalCompleteness (Host coveredFrame)
open JoinSplitPlan (Ed25519Deployment)

abbrev SequentialResult (keys : SaplingGroth16.Keys) := HistoricalResult LocalDecision.check .fullLocal (some keys)

/-- The selected historical proof owners, with no external PHGR route. -/
def configuredSequentialKeys {deployment providers} (selected : LocalSource.StartupSelection deployment providers) :
    JoinSplitProofs.CoveredKeys (.local deployment) :=
  LocalCompleteness.coveredProofKeys deployment selected.groth16 selected.phgr

/-- A supplied checked cut uses the same original-source relation as the
retained route. All normalization and checked intermediate rows are derived.
The host carries only actual reference and clock availability. -/
theorem historicalCoveredLocal_complete {deployment before input child job started s providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : LocalSource.Allowed deployment before input child)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ (step : SequentialResult selected.saplingKey) (out : Finished LocalDecision.check) (u : World),
      historicalCoveredLocalStep LocalDecision.check selected.saplingKey (.local deployment)
        (configuredSequentialKeys selected) before (coveredFrame input job started) s = .ok step u ∧
      step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live u := by
  obtain ⟨plan⟩ := source.localPlan selected false false
  have owners := LocalCompleteness.coveredProofRoute deployment selected.groth16 selected.phgr
  exact LocalCompleteness.fromPlan selected.startup selected.sapling
    (selected.proofRoute.trans owners.symm) plan rfl rfl rfl rfl selected.script room host live

/-- The complementary returned guarantee attaches original-byte
preparation and local PHGR verification to that same installed result. -/
theorem historicalCoveredLocal_complete_published {deployment before input child job started s providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : LocalSource.Allowed deployment before input child)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ (step : SequentialResult selected.saplingKey) (out : Finished LocalDecision.check) (u : World),
      historicalCoveredLocalStep LocalDecision.check selected.saplingKey (.local deployment)
        (configuredSequentialKeys selected) before (coveredFrame input job started) s = .ok step u ∧
      step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live u ∧
      MixedBlockValidation.PreparedSource Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
        before ⟨input.raw,0,input.raw.size⟩ input.receivedAt out.result.checked.scope ∧
      JoinSplitPlan.PhgrVerified out.result.checked.scope := by
  obtain ⟨step, out, u, ran, accepted, installed, after, live⟩ :=
    historicalCoveredLocal_complete selected source room host live
  have original : (coveredFrame input job started).original input.raw := rfl
  obtain ⟨_, original, phgr⟩ := historicalCoveredLocal_phgr ⟨s,u,ran⟩ accepted original
  exact ⟨step, out, u, ran, accepted, installed, after, live, original, phgr⟩

/-- An accepted prefix remembers each original input and indexes its suffix
by the exact source-selected child, not by a later observed success. -/
inductive SequentialSource (deployment : Ed25519Deployment) : State → List Input → State → Prop where
  | here : SequentialSource deployment parent [] parent
  | next {parent child final : State} {input : Input} {inputs : List Input} :
      LocalSource.Allowed deployment parent input child →
      SequentialSource deployment child inputs final →
      SequentialSource deployment parent (input :: inputs) final

/-- The state invariant propagates from a checked cut independently of
whether that cut was itself derived by running raw genesis. -/
theorem SequentialSource.invariant {deployment parent inputs child}
    (source : SequentialSource deployment parent inputs child) (checked : StateInvariant parent) :
    StateInvariant child := by
  induction source with
  | here => exact checked
  | @next parent middle final input inputs original suffix ih =>
    obtain ⟨scope, sprout, completion, original⟩ := original
    exact ih (acceptPrepared_preserves_stateInvariant parent scope.commitments.projection.block
      input.receivedAt scope.prepared completion middle checked original.preparation.ordinary
      (original.installed.checked original.history.stored))

/-- The exact returned steps and each source-indexed installed parent.
A later accepted result is tied to the state installed by its predecessor. -/
inductive SequentialInstalled (deployment : Ed25519Deployment) (keys : SaplingGroth16.Keys) :
    State → List Input → State → List (SequentialResult keys) → Prop where
  | here : SequentialInstalled deployment keys parent [] parent []
  | next {parent child final : State} {input : Input} {inputs : List Input} {steps : List (SequentialResult keys)}
      {step : SequentialResult keys} {out : Finished LocalDecision.check} :
      LocalSource.Allowed deployment parent input child →
      step.finished = some out → step.installed = child → out.result.after = child →
      SequentialInstalled deployment keys child inputs final steps →
      SequentialInstalled deployment keys parent (input :: inputs) final (step :: steps)

/-- Finite invocations of the production stage. The next invocation receives
only the preceding invocation's installed state. The stream envelope and
report sink do not participate in this state transition. -/
noncomputable def historicalCoveredLocalPrefix (deployment : Ed25519Deployment) (keys : SaplingGroth16.Keys)
    (proofKeys : JoinSplitProofs.CoveredKeys (.local deployment)) (started : Nat → Nat) (job : Nat)
    (before : State) (inputs : List Input) : IO (State × List (SequentialResult keys)) :=
  match inputs with
  | [] => pure (before, [])
  | input :: rest => do
    let step ← historicalCoveredLocalStep LocalDecision.check keys (.local deployment)
      proofKeys before (coveredFrame input job (started job))
    let (final, steps) ← historicalCoveredLocalPrefix deployment keys proofKeys started (job + 1) step.installed rest
    return (final, step :: steps)

/-- Every input in the accepted prefix is paid for by a fresh in-range job.
The empty prefix consumes none, including at the exhausted boundary. -/
theorem historicalCoveredLocalPrefix_complete {deployment parent inputs child providers s job}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : SequentialSource deployment parent inputs child)
    (room : job + inputs.length ≤ HistoryStaged.jobBound)
    (started : Nat → Nat) (host : Host) (live : host.live s) :
    ∃ steps u, historicalCoveredLocalPrefix deployment selected.saplingKey (configuredSequentialKeys selected)
      started job parent inputs s = .ok (child, steps) u ∧
      host.live u ∧ SequentialInstalled deployment selected.saplingKey parent inputs child steps ∧
      steps.length = inputs.length ∧ ∀ step ∈ steps, step.finished.isSome = true := by
  induction source generalizing job s with
  | here => exact ⟨[], s, LocalCompleteness.pureAt _ _, live, .here, rfl, by simp⟩
  | @next parent middle final input inputs original suffix ih =>
    have jobABI : job < HistoryStaged.jobBound := by simp at room; omega
    obtain ⟨step, out, w, ran, accepted, installed, after, reached⟩ :=
      historicalCoveredLocal_complete (started := started job) selected original jobABI host live
    obtain ⟨steps, u, next, ready, linked, length, all⟩ := ih (job := job + 1) (s := w)
      (by simp at room; omega) reached
    refine ⟨step :: steps, u, ?_, ready, .next original accepted installed after linked, by simp [length], ?_⟩
    · unfold historicalCoveredLocalPrefix
      apply LocalCompleteness.bindAt ran
      apply LocalCompleteness.bindAt (installed.symm ▸ next)
      exact LocalCompleteness.pureAt _ _
    · intro result member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [accepted]
      · exact all _ rest

end Zcash.Runtime.Historical.RedJubjub
