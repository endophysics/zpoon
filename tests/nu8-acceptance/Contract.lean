module

import Zcash.Experimental.NU8.Acceptance.Contract

namespace Tests.NU8Acceptance
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

example (q : Scope) (f : Fees.Scope) :
    (q.request f).parent.entries = q.before.entries ∧
    (q.request f).parent.economics.balances.fdldf = q.before.fdldf ∧
    (q.request f).parent.economics.reserve = q.before.asState.logicalNsmValueBalance ∧
    (q.request f).deployment.retained = Policy.Retained.ofState q.before.asState :=
  ⟨rfl, rfl, q.before.reserve_eq, rfl⟩

example {q : Scope} {f p} (binding : Bound q f p) (copied : Coins.Parent)
    (foreign : copied.economics.balances.fdldf ≠ q.before.fdldf) : p.request.parent ≠ copied := by
  rw [binding.parent]
  exact fun h => foreign (congrArg (fun c : Coins.Parent => c.economics.balances.fdldf) h.symm)

example {q : Scope} {f p} (binding : Bound q f p) {other : Scope}
    (stale : q.input.job ≠ other.input.job) : ¬Bound other f p :=
  fun h => stale (binding.job.symm.trans h.job)

example {s : State} {b r} (h : Installed s b r) (again : Int) (nonzero : again ≠ 0) :
    ¬Installed s b (r + again) := by
  intro duplicate
  have := h.2.symm.trans duplicate.2
  omega

#print axioms State.agreement
#print axioms Scope.request_eq
end Tests.NU8Acceptance
