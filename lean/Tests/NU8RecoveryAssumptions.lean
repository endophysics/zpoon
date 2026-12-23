module

public import Tests.ConcreteRecoveryAssumptions
public import Zcash.Experimental.NU8.Economics.Recovery

@[expose] public section

namespace Tests.NU8RecoveryAssumptions
open Zcash.Pools.Orchard.Recovery
open Zcash.Experimental.NU8.Economics
open Tests.ConcreteRecoveryAssumptions

/-- Even in the actual economic receipt predicate, non-hash truth can hold
while the old all-operation assumption fails. The local replay rejects this
poisoned call; this theorem separates the assumptions rather than acceptance. -/
theorem residual_not_blanket (p : Primitives) (r : Replies)
    (all : ∀ t ∈ r.ironwoodRecovery, t.calls = [bad])
    (someTrace : r.ironwoodRecovery ≠ []) :
    truthful p r ∧ ¬ (∀ t ∈ r.ironwoodRecovery, Truthful (localPrimitives p) t.calls) := by
  constructor
  · intro t member
    have h := residual_allows_wrong_hash p
    rw [← all t member] at h
    exact h
  · intro old
    cases traces : r.ironwoodRecovery with
    | nil => exact someTrace traces
    | cons t ts =>
      have member : t ∈ r.ironwoodRecovery := by rw [traces]; simp
      have h := old t member
      rw [all t member] at h
      exact old_truth_rejects_wrong_hash p h

end Tests.NU8RecoveryAssumptions
