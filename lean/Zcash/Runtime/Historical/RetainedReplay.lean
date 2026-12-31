module

public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.Historical.BranchSelectionIO
import all Zcash.Runtime.Historical.JoinSplitSignatures

public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection

/-- The runtime publication callback is the very same effectful selector,
run with the replay-only realization of the authorizer. -/
theorem publishRetained_returned {p limit realize localSprout actions book owner result} :
    Returned (publishRetained p limit realize localSprout actions book owner) result ↔
    Returned (publishM (attemptWith p limit (replayBackend p realize) localSprout actions) book owner) result :=
  Iff.rfl

theorem replayBackend_standalone {p realize backend deployment}
    (native : p.state.enabled = false)
    (mode : p.joinSplitSignatures = some (.standalone deployment)) :
    (replayBackend p realize backend).authorize = fun scope receipts =>
      (realize backend).authorize scope (receipts.filter (fun r => r.job.kind != .joinSplitSignature)) := by
  simp [replayBackend, native, mode, JoinSplitSignatures.replayReceipts]

theorem replayBackend_native {p realize backend} (native : p.state.enabled = false)
    (mode : p.joinSplitSignatures = none) :
    replayBackend p realize backend = realize backend := by
  simp [replayBackend, native, mode]

theorem replayBackend_compare {p realize backend deployment}
    (native : p.state.enabled = false) (mode : p.joinSplitSignatures = some (.compare deployment)) :
    replayBackend p realize backend = realize backend := by
  simp [replayBackend, native, mode]

theorem replayBackend_localState {p realize backend} (active : p.state.enabled = true)
    (mode : p.joinSplitSignatures = none) :
    (replayBackend p realize backend).authorize = fun scope receipts =>
      (realize backend).authorize scope (receipts.filter fun row => p.state.external row.job.kind) := by
  simp [replayBackend, active, mode]

/-- A stopped replay leaves both the incumbent and comparison set intact. -/
theorem publishRetained_refused {p limit realize localSprout actions book owner result}
    (ran : Returned (publishRetained p limit realize localSprout actions book owner) result)
    (refused : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips :=
  publishM_refused (publishRetained_returned.mp ran) refused

end Zcash.Runtime.Historical.BranchProbe
