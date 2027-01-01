import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessEffects
import Zcash.Runtime.Historical.LocalSource
import Zcash.Runtime.Historical.LocalHistoryQuote
import Zcash.Runtime.Historical.WorkerLocalExecution

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch
open BranchProbe
open BranchProbe.WorkerReplay (World)
open BranchProbe.WorkerAttempt (LocalPlan)
open BranchProbe.WorkerAttempt.LocalDelivery (Capacity occurrenceCapacity backing)
open BranchProbe.LocalHistory (Debit)
open LocalCompleteness (Host coveredFrame)
open JoinSplitPlan (Ed25519Deployment)

abbrev SequentialResult (keys : SaplingGroth16.Keys) := HistoricalResult LocalDecision.check .fullLocal (some keys)

/-- The selected historical proof owners, with no external PHGR route. -/
def configuredSequentialKeys {deployment providers} (selected : LocalSource.StartupSelection deployment providers) :
    JoinSplitProofs.CoveredKeys (.local deployment) :=
  LocalCompleteness.coveredProofKeys deployment selected.groth16 selected.phgr

private abbrev Concrete := WorkerLocalExecution.interpretations

private abbrev SequentialPlan (providers : Providers) (before : State) (input : Input) (child : State) :=
  LocalPlan Concrete providers false false before (LocalSource.candidate input) child

noncomputable def sequentialPlan {deployment before input child providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : LocalSource.Allowed deployment before input child) : SequentialPlan providers before input child :=
  Classical.choice (source.localPlan selected false false)

/-- Unlike a branch check, the sequential stage retains both staged and
direct replay results. Reserve a second pass of the occurrence budget
while the first result is still live. The comparison itself uses those
results; it does not create another success or another original buffer. -/
def sequentialOccurrenceNeed {providers before input child} (plan : SequentialPlan providers before input child) : Capacity :=
  let first := occurrenceCapacity plan
  { first.serial first with scratch := first.scratch + first.retained }

private theorem completePlan {deployment before input child job started s providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (plan : SequentialPlan providers before input child)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ (step : SequentialResult selected.saplingKey) (out : Finished LocalDecision.check) (u : World),
      historicalCoveredLocalStep LocalDecision.check selected.saplingKey (.local deployment)
        (configuredSequentialKeys selected) before (coveredFrame input job started) s = .ok step u ∧
      step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live u := by
  have owners := LocalCompleteness.coveredProofRoute deployment selected.groth16 selected.phgr
  exact LocalCompleteness.fromPlan selected.startup selected.sapling
    (selected.proofRoute.trans owners.symm) plan rfl rfl rfl rfl selected.script room host live

/-- A supplied checked cut uses the same original-source relation as the
retained route. The expenditure is for the plan on this invocation. -/
theorem historicalCoveredLocal_complete {deployment before input child job started s providers capacity}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : LocalSource.Allowed deployment before input child)
    (funded : (sequentialOccurrenceNeed (sequentialPlan selected source)).Covers capacity)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ (step : SequentialResult selected.saplingKey) (out : Finished LocalDecision.check) (u : World),
      historicalCoveredLocalStep LocalDecision.check selected.saplingKey (.local deployment)
        (configuredSequentialKeys selected) before (coveredFrame input job started) s = .ok step u ∧
      step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live u ∧
      ∃ remaining, Debit [sequentialOccurrenceNeed (sequentialPlan selected source)] capacity 1 [] remaining := by
  obtain ⟨step,out,u,ran,finished,installed,child,ready⟩ :=
    completePlan selected (sequentialPlan selected source) room host live
  exact ⟨step,out,u,ran,finished,installed,child,ready,_,Debit.next .start funded⟩

/-- The complementary returned guarantee attaches original-byte
preparation and local PHGR verification to that same installed result. -/
theorem historicalCoveredLocal_complete_published {deployment before input child job started s providers capacity}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : LocalSource.Allowed deployment before input child)
    (funded : (sequentialOccurrenceNeed (sequentialPlan selected source)).Covers capacity)
    (room : job < HistoryStaged.jobBound)
    (host : Host) (live : host.live s) :
    ∃ (step : SequentialResult selected.saplingKey) (out : Finished LocalDecision.check) (u : World),
      historicalCoveredLocalStep LocalDecision.check selected.saplingKey (.local deployment)
        (configuredSequentialKeys selected) before (coveredFrame input job started) s = .ok step u ∧
      step.finished = some out ∧ step.installed = child ∧ out.result.after = child ∧ host.live u ∧
      MixedBlockValidation.PreparedSource Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash
        before ⟨input.raw,0,input.raw.size⟩ input.receivedAt out.result.checked.scope ∧
      JoinSplitPlan.PhgrVerified out.result.checked.scope := by
  obtain ⟨step, out, u, ran, accepted, installed, after, live,_⟩ :=
    historicalCoveredLocal_complete selected source funded room host live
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

/-- The plans used for the sequential worker, and the same logical
charges in chronological order. A proof-indexed list avoids requiring
any next state to be discovered by a successful IO call. -/
inductive SequentialQuote (deployment : Ed25519Deployment) (providers : Providers) :
    State → List Input → State → List Capacity → Prop where
  | here : SequentialQuote deployment providers parent [] parent []
  | next {parent middle final input inputs costs} :
      LocalSource.Allowed deployment parent input middle →
      (plan : SequentialPlan providers parent input middle) →
      SequentialQuote deployment providers middle inputs final costs →
      SequentialQuote deployment providers parent (input :: inputs) final (sequentialOccurrenceNeed plan :: costs)

private theorem sequentialQuote {deployment parent inputs child providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : SequentialSource deployment parent inputs child) :
    ∃ costs, SequentialQuote deployment providers parent inputs child costs := by
  induction source with
  | here => exact ⟨[],.here⟩
  | next head _ ih =>
    obtain ⟨costs,tail⟩ := ih
    exact ⟨_, .next head (sequentialPlan selected head) tail⟩

noncomputable def sequentialCosts {deployment parent inputs child providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : SequentialSource deployment parent inputs child) : List Capacity :=
  Classical.choose (sequentialQuote selected source)

/-- The sequential stage retains its installed state and typed results,
not a mandatory command spool. Framed report delivery is a separate effect. -/
def sequentialBacking (parent : State) : Capacity := { retained := backing parent }

noncomputable def sequentialNeed {deployment parent inputs child providers}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : SequentialSource deployment parent inputs child) : Capacity :=
  (sequentialBacking parent).serial (Capacity.total (sequentialCosts selected source))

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

private theorem sequentialFunded {deployment parent inputs child providers s job available costs reserved offset remaining}
    (selected : LocalSource.StartupSelection deployment providers)
    (quote : SequentialQuote deployment providers parent inputs child costs)
    (funded : (Capacity.total costs).Covers remaining)
    (debit : Debit reserved available offset costs remaining)
    (room : job + inputs.length ≤ HistoryStaged.jobBound)
    (started : Nat → Nat) (host : Host) (live : host.live s) :
    ∃ steps u, historicalCoveredLocalPrefix deployment selected.saplingKey (configuredSequentialKeys selected)
      started job parent inputs s = .ok (child, steps) u ∧
      host.live u ∧ SequentialInstalled deployment selected.saplingKey parent inputs child steps ∧
      steps.length = inputs.length ∧ (∀ step ∈ steps, step.finished.isSome = true) ∧
      ∃ balance, Debit reserved available (offset + inputs.length) [] balance := by
  induction quote generalizing job s offset remaining with
  | here => exact ⟨[], s, LocalCompleteness.pureAt _ _, live, .here, rfl, by simp, _, by simpa using debit⟩
  | @next parent middle final input inputs costs original plan suffix ih =>
    have jobABI : job < HistoryStaged.jobBound := by simp at room; omega
    have split := (show ((sequentialOccurrenceNeed plan).serial (Capacity.total costs)).Covers remaining from funded).split
    obtain ⟨step, out, w, ran, accepted, installed, after, reached⟩ :=
      completePlan (started := started job) selected plan jobABI host live
    obtain ⟨steps, u, next, ready, linked, length, all, balance, spent⟩ := ih (job := job + 1) (s := w)
      split.2 (Debit.next debit split.1) (by simp at room; omega) reached
    have count : offset + (input :: inputs).length = offset + 1 + inputs.length := by simp; omega
    refine ⟨step :: steps, u, ?_, ready, .next original accepted installed after linked, by simp [length], ?_,
      balance,count ▸ spent⟩
    · unfold historicalCoveredLocalPrefix
      apply LocalCompleteness.bindAt ran
      apply LocalCompleteness.bindAt (installed.symm ▸ next)
      exact LocalCompleteness.pureAt _ _
    · intro result member
      rcases List.mem_cons.mp member with rfl | rest
      · simp [accepted]
      · exact all _ rest

/-- The in-process sequential stage consumes a finite reservation from the
original checked cut, with a separate in-range job for every invocation. -/
theorem historicalCoveredLocalPrefix_complete {deployment parent inputs child providers s job capacity}
    (selected : LocalSource.StartupSelection deployment providers)
    (source : SequentialSource deployment parent inputs child)
    (funded : (sequentialNeed selected source).Covers capacity)
    (room : job + inputs.length ≤ HistoryStaged.jobBound)
    (started : Nat → Nat) (host : Host) (live : host.live s) :
    ∃ steps u, historicalCoveredLocalPrefix deployment selected.saplingKey (configuredSequentialKeys selected)
      started job parent inputs s = .ok (child, steps) u ∧
      host.live u ∧ SequentialInstalled deployment selected.saplingKey parent inputs child steps ∧
      steps.length = inputs.length ∧ (∀ step ∈ steps, step.finished.isSome = true) ∧
      ∃ balance, Debit (sequentialCosts selected source) (capacity.spend (sequentialBacking parent)) inputs.length [] balance := by
  simpa only [Nat.zero_add,sequentialCosts] using sequentialFunded selected (Classical.choose_spec (sequentialQuote selected source))
    funded.split.2 Debit.start room started host live

end Zcash.Runtime.Historical.RedJubjub
