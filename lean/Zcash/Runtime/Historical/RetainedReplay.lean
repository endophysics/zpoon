module

public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.Historical.BranchSelectionIO
import all Zcash.Runtime.Historical.JoinSplitSignatures
import all Zcash.Runtime.Historical.BranchRuntime

public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical

/-- The runtime publication callback is the very same effectful selector,
run with the replay-only realization of the authorizer. -/
theorem publishRetained_returned {p limit realize localSprout actions book owner result} :
    Returned (publishRetained p limit realize localSprout actions book owner) result ↔
    Returned (publishM (attemptWith p limit (replayBackend p realize) localSprout actions) book owner) result :=
  Iff.rfl

theorem replayBackend_standalone {p realize backend deployment}
    (native : p.state.enabled = false) (proofs : p.proofs.filtersWire = false)
    (mode : p.joinSplitSignatures = some (.standalone deployment)) :
    (replayBackend p realize backend).authorize = fun scope receipts =>
      (realize backend).authorize scope (receipts.filter (fun r => r.job.kind != .joinSplitSignature)) := by
  simp [replayBackend, replayReceipts, native, mode, proofs, JoinSplitSignatures.replayReceipts,
    JoinSplitPlan.ProofRoute.wireReceipts]

theorem replayBackend_native {p realize backend} (native : p.state.enabled = false)
    (proofs : p.proofs.filtersWire = false) (mode : p.joinSplitSignatures = none) :
    replayBackend p realize backend = realize backend := by
  cases h : realize backend
  simp [replayBackend, replayReceipts, native, mode, proofs, JoinSplitPlan.ProofRoute.wireReceipts, h]

theorem replayBackend_compare {p realize backend deployment}
    (native : p.state.enabled = false) (proofs : p.proofs.filtersWire = false)
    (mode : p.joinSplitSignatures = some (.compare deployment)) :
    replayBackend p realize backend = realize backend := by
  cases h : realize backend
  simp [replayBackend, replayReceipts, native, mode, proofs, JoinSplitSignatures.replayReceipts,
    JoinSplitPlan.ProofRoute.wireReceipts, h]

theorem replayBackend_localState {p realize backend} (active : p.state.enabled = true)
    (proofs : p.proofs.filtersWire = false) (mode : p.joinSplitSignatures = none) :
    (replayBackend p realize backend).authorize = fun scope receipts =>
      (realize backend).authorize scope (receipts.filter fun row => p.state.external row.job.kind) := by
  simp [replayBackend, replayReceipts, active, mode, proofs, JoinSplitPlan.ProofRoute.wireReceipts]

/-- Replay requests exactly the same residual slots as pending/live
completion, with original order and multiplicity. -/
theorem replayReceipts_jobs (p : Providers) (rows : List Zcash.Primitives.Historical.Receipt) :
    (replayReceipts p rows).map (·.job) = p.wireJobs (rows.map (·.job)) := by
  cases state : p.state.enabled <;> cases proofs : p.proofs.filtersWire <;>
    cases signatures : p.joinSplitSignatures with
    | none =>
      simp [replayReceipts, Providers.wireJobs, state, proofs, signatures, externalJobs,
        JoinSplitSignatures.wireJobs, JoinSplitPlan.ProofRoute.wireReceipts, JoinSplitPlan.ProofRoute.wireJobs,
        List.filter_map, List.filter_filter, Function.comp_def, Bool.and_comm]
    | some mode =>
      cases mode <;>
        simp [replayReceipts, Providers.wireJobs, state, proofs, signatures, externalJobs,
          JoinSplitSignatures.wireJobs, JoinSplitSignatures.replayReceipts,
          JoinSplitPlan.ProofRoute.wireReceipts, JoinSplitPlan.ProofRoute.wireJobs,
          List.filter_map, List.filter_filter, Function.comp_def, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-- A stopped replay leaves both the incumbent and comparison set intact. -/
theorem publishRetained_refused {p limit realize localSprout actions book owner result}
    (ran : Returned (publishRetained p limit realize localSprout actions book owner) result)
    (refused : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips :=
  publishM_refused (publishRetained_returned.mp ran) refused

end Zcash.Runtime.Historical.BranchProbe
