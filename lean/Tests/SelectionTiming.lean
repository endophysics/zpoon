module

import Zcash.Chain.Historical.SelectionProofs

namespace Tests.SelectionTiming

open Zcash.Chain.Historical.Selection Zcash.Validation.Historical
open Zcash.Header.Historical (medianTimePast)
open Zcash.Primitives.Historical (Block)

-- Fixed configured H478 observations. The actor gate exercises the original
-- buffers, complete prefix and native receipts, not just these inequalities.
example : ¬ SourceLocalFuture 1795780402 1795773201 7200 := by unfold SourceLocalFuture; decide
example : SourceLocalFuture 1795780402 1795773202 7200 := by unfold SourceLocalFuture; decide
example : classify (.prepare (.prepare .localFuture)) = .timeDeferred := rfl
example : classify (.prepare (.prepare (.rejected .prepare .headerTime))) = .rejected := rfl

-- Absence from the eligible anchor set rejects the submitted JoinSplit;
-- unreadable local evidence about a present anchor does not.
example : classify (.finish (.sproutConstruction (.unknownAnchor 1 0))) = .rejected := rfl
example : classify (.finish (.sproutConstruction (.anchorCache 1 0))) = .blocked := rfl

example (n : Notice) (later : Nat) (after : n.source.receivedAt ≤ later) (fits : later < 2^64) :
    AttemptFor n ⟨n.source.raw, later⟩ := ⟨rfl, after, fits⟩
example (n : Notice) : ¬ AttemptFor n ⟨n.source.raw, 2^64⟩ := by simp [AttemptFor]
example (n : Notice) (now : Nat) (early : now < n.source.receivedAt) :
    ¬ AttemptFor n ⟨n.source.raw, now⟩ := fun v => Nat.not_le_of_lt early v.2.1

-- Neither malformed/range failures nor median-relative failures are clock
-- waits, even if the local limit would have been violated as well.
example (s : State) (b : Block) (now : Nat) (parent : b.parentHash = s.tip) (version : b.version ≥ 4)
    (bad : 2^32 ≤ b.time ∨ b.time ≤ medianTimePast s.headers) :
    headerChecks s b now = .error (.rejected .prepare .headerTime) := by
  rcases bad with bad | bad <;>
    simp [headerChecks, require, parent, version, Nat.not_lt_of_ge bad, bind, Except.bind, -Nat.reducePow]

example (s : State) (b : Block) (now first : Nat) (parent : b.parentHash = s.tip) (version : b.version ≥ 4)
    (range : b.time < 2^32) (lower : medianTimePast s.headers < b.time)
    (active : s.profile.consensus.exceptions.mtpFutureFirstHeight = some first) (applies : first ≤ s.height + 1)
    (high : medianTimePast s.headers + s.profile.consensus.exceptions.mtpFutureSeconds < b.time) :
    headerChecks s b now = .error (.rejected .prepare .headerTime) := by
  simp [headerChecks, require, parent, version, range, lower, active, Nat.not_lt_of_ge applies,
    Nat.not_le_of_lt high, bind, Except.bind, -Nat.reducePow]

end Tests.SelectionTiming
