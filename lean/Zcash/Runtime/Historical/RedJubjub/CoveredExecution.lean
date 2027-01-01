module

public import Zcash.Runtime.Historical.RedJubjub.CoveredPublication
public import Zcash.Runtime.Historical.MixedBlockProbe
public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Runtime.Historical.WorkerPreparationResources
public import Zcash.Runtime.Historical.BranchStateIO
public import Zcash.Primitives.Sha256.Batch.Local
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.CoveredPublication
import all Zcash.Runtime.Historical.RedJubjub.StagedPublication
import all Init.System.ST

public section

namespace Zcash.Runtime.Historical.MixedBlockProbe

open Zcash.Validation.Historical Zcash.Primitives
open BranchProbe (Returned preparation_resources)

private theorem prepareLocal_run {job state cursor receivedAt scope}
    (ran : Returned (prepareLocal job state cursor receivedAt) (.ok scope)) :
    MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange
      job state cursor receivedAt = .ok scope := by
  obtain ⟨s, t, ran⟩ := ran
  let prepared := MixedBlockValidation.prepareExactM (m := Id) Sha256.Batch.localExchange ConcreteBlake.exchange
    job state cursor receivedAt
  have reduced : prepareLocal job state cursor receivedAt s = .ok prepared s := rfl
  rw [reduced] at ran
  exact (EST.Out.ok.inj ran).1

/-- Read the original block and checked resource domain from the concrete
sequential preparation return. No foreign reply, observer law or preparation
certificate is supplied by the caller. -/
theorem prepareLocal_returned {job state cursor receivedAt scope}
    (ran : Returned (prepareLocal job state cursor receivedAt) (.ok scope)) :
    MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash state cursor receivedAt scope ∧
      prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  have ready := prepareLocal_run (job := job) (state := state) (cursor := cursor)
    (receivedAt := receivedAt) (scope := scope) ran
  obtain ⟨plan, planned, count, bound⟩ := preparation_resources
    (sha := Sha256.Batch.localExchange) (blake := ConcreteBlake.exchange) (j := job)
    (before := state) (cursor := cursor) (time := receivedAt) (scope := scope)
    (fun _ checked => MixedBlockCommitments.Staged.preflight_resources checked) ready
  exact ⟨MixedBlockValidation.prepareExactM_success_source Sha256.hash Blake2b256.hash
    Sha256.Batch.localExchange ConcreteBlake.exchange (Sha256.Batch.ideal_truthful Sha256.hash)
    (Blake2b256.Batch.ideal_truthful Blake2b256.hash) job state (plan := plan) planned count bound receivedAt scope ready,
    MixedBlockValidation.prepareExactM_success_preparation
      (shaExchange := Sha256.Batch.localExchange) (blakeExchange := ConcreteBlake.exchange)
      (job := job) (state := state) (cursor := cursor) (receivedAt := receivedAt) (scope := scope) ready⟩

end Zcash.Runtime.Historical.MixedBlockProbe

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood Zcash.Primitives
open Zcash.Primitives.Pedersen.Protocol (tree)
open BranchProbe (Returned returned_bind)
open MixedBlockProbe

private noncomputable def localFrame (frame : HistoricalFrame) (config : ExecutionConfig)
    (prepared : Except MixedBlockValidation.Error MixedBlockValidation.Prepared) : HistoricalFrame :=
  let input : LiveFrame := frame
  { input with preparation := guardPreparation (some config) (prepared.mapError validationFailure) }

/-- The selected sequential stage ignores any prior frame preparation and
uses the actual covered producer on the frame's original cursor and time.
Admission, refusal and publication remain with the existing worker. -/
noncomputable def historicalCoveredLocalStep
    (check : Zcash.Primitives.Ironwood.Input → LocalAuthorization.Verdict) (keys : SaplingGroth16.Keys)
    (config : ExecutionConfig) (before : State) (frame : HistoricalFrame) :
    IO (HistoricalResult check .fullLocal (some keys)) := do
  let input : LiveFrame := frame
  let prepared ← prepareLocal input.job before input.cursor input.receivedAt
  historicalCoveredStep check keys before (localFrame frame config prepared)

private theorem localFrame_prepared {frame : HistoricalFrame} {config before prepared}
    (computed : Returned (prepareLocal (show LiveFrame from frame).job before (show LiveFrame from frame).cursor
      (show LiveFrame from frame).receivedAt) prepared)
    {scope} (admitted : (localFrame frame config prepared).admits scope) :
    (localFrame frame config prepared).prepared Sha256.hash Blake2b256.hash before scope := by
  change guardPreparation (some config) (prepared.mapError validationFailure) = .ok scope at admitted
  cases prepared with
  | error err => simp [guardPreparation, Except.mapError, bind, Except.bind] at admitted
  | ok prepared =>
    simp only [guardPreparation, Except.mapError, bind, Except.bind] at admitted
    split at admitted
    · contradiction
    · cases (Except.ok.inj admitted)
      exact prepareLocal_returned computed

/-- Same publication, including its interpreted preparation and same-edge
local inventories, on the sequential route that computes both digests. -/
theorem historicalCoveredLocal_published {check keys config before frame step out raw}
    (ran : Returned (historicalCoveredLocalStep check keys config before frame) step)
    (success : step.finished = some out) (original : frame.original raw) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      out.Completed .fullLocal (some keys) Sha256.hash Blake2b256.hash Sinsemilla.tree tree
        before ⟨raw, 0, raw.size⟩ frame.time := by
  obtain ⟨s, t, ran⟩ := ran
  unfold historicalCoveredLocalStep at ran
  obtain ⟨prepared, u, computed, finished⟩ := returned_bind ran
  obtain ⟨installed, replay, done, _⟩ := historicalCovered_published
    ⟨u, t, finished⟩ success original (fun _ => localFrame_prepared ⟨s, u, computed⟩)
  exact ⟨installed, replay, done⟩

/-- The selected PHGR equation in the sequential worker concerns the same
source-bound scope that was prepared with local hashes and then published. -/
theorem historicalCoveredLocal_phgr {check keys config before frame step out raw}
    (ran : Returned (historicalCoveredLocalStep check keys config before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (selected : frame.phgrMode ≠ .native) :
    step.installed = out.result.after ∧
      MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash before ⟨raw, 0, raw.size⟩ frame.time
        out.result.checked.scope ∧ JoinSplitPlan.PhgrVerified out.result.checked.scope := by
  obtain ⟨s, t, ran⟩ := ran
  unfold historicalCoveredLocalStep at ran
  obtain ⟨prepared, u, computed, finished⟩ := returned_bind ran
  exact historicalCovered_phgr (frame := localFrame frame config prepared) ⟨u, t, finished⟩ success original
    (fun _ => localFrame_prepared ⟨s, u, computed⟩)
    (by simpa only [HistoricalFrame.phgrMode, localFrame] using selected)

/-- A failed local computation cannot publish the frame's previous
preparation or change the incumbent. -/
theorem historicalCoveredLocal_refused {check keys config before frame step}
    (ran : Returned (historicalCoveredLocalStep check keys config before frame) step)
    (refused : step.finished = none) : step.installed = before := by
  obtain ⟨_, t, ran⟩ := ran
  unfold historicalCoveredLocalStep at ran
  obtain ⟨_, u, _, finished⟩ := returned_bind ran
  exact historicalCovered_refused ⟨u, t, finished⟩ refused

end Zcash.Runtime.Historical.RedJubjub
