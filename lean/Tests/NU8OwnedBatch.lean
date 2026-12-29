module

import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedAction
meta import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedTests

-- A zero-cap owner and deterministic uncharged rejection at the last slot.
#guard (Owner.start Nat 1 0 |>.reserve (some 6)).isNone
#guard (do
  let owner := Owner.start Nat 1 1
  if (owner.reserve none).isSome then none else
  let (first, owner) ← owner.reserve (some 6)
  if (owner.reserve (some 8)).isSome then none else
  some (first.sequence, owner.issued.toList)) == some (0, [6])

-- Out-of-order completion keeps the reservation order; the callback cannot
-- substitute a supposedly matching stale request after the first retire.
#guard (do
  let (first, owner) ← (Owner.start Nat 1 2).reserve (some 33)
  let (second, owner) ← owner.reserve (some 44)
  let (secondRequest, owner) ← owner.retire second
  if (owner.retire second).isSome then none else
  let (firstRequest, owner) ← owner.retire first
  if (owner.reserve (some 55)).isSome then none else
  some (secondRequest, firstRequest, owner.issued.toList)) == some (44, 33, [33, 44])

-- Abandonment on owner loss; a new name cannot spend the older ticket even
-- when it has a new valid reservation at exactly the same sequence.
#guard (do
  let (old, owner) ← (Owner.start Nat 7 1).reserve (some 3)
  if (owner.close.retire old).isSome then none else
  let (fresh, restart) ← (Owner.start Nat 8 1).reserve (some 5)
  if (restart.retire old).isSome then none else
  let (r, _) ← restart.retire fresh
  some r) == some 5

-- A timeout is a transport exit, not an available draw or negative
-- signature result. The subsequent original attempt still needs a slot.
example (s : Opportunity) (latent : s.Raw) :
    (LocalInput.timeout : LocalInput s).execute latent = ⟨.error .transport, none⟩ ∧
    (LocalTrial.mk (.timeout : LocalInput s) latent .local).sample.Matches := by
  exact ⟨by simp [LocalInput.execute, LocalInput.operations, Opportunity.evaluateLocal_eq_evaluate,
    Opportunity.evaluate], LocalTrial.local_exact .timeout latent⟩

example (s : Opportunity) (latent : s.Raw) (reads : s.drawCount ≠ 0) :
    (LocalInput.fillFailure reads).execute latent = ⟨.error .fillFailure, some 0⟩ := by
  simp [LocalInput.execute, LocalInput.operations, Opportunity.evaluateLocal_eq_evaluate, Opportunity.evaluate, reads]

-- An identical canonical plan/range from an old epoch still cannot enter.
example (owner : BatchOwner session cap) (r : ReservedChunk) :
    owner.reserveEntered (some ⟨session, r.invocation + 1, r.requestBytes, r.lane, r.range⟩) (some r) =
      none := by
  apply Owner.wrong_context
  simp [EntryGate.Allows]

end Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedTests
