module

public import Zcash.Experimental.NU8

public section

open Zcash.Experimental.NU8.Fees Zcash.Experimental.NU8.Zip219
open Zcash.Upgrades.Historical

namespace Example.FeesNsm

/-- Consume one original batch, its actual source obligations and the separately
certified transfer mechanism. A monetary result still cannot select NU8. -/
theorem consume {p base scope xs q resolved funding others out reserveOut}
    (accepted : (submit p base scope xs).2 = .ok q)
    (same : SourceEffects p base xs q resolved funding others out reserveOut)
    (transfer : (others base xs).net = 0) :
    q.trace.rows.map Zcash.Experimental.NU8.Fees.Row.input = xs ∧
    out.issued + reserveOut - (base.balances.issued + base.reserve) = q.change.scheduled ∧
    selectAt p.consensus base.cut.candidate = .unsupportedNu8 := by
  exact ⟨(public_accounting accepted).1, transfer_conservation accepted same transfer,
    ((submit_iff ..).mp accepted).1.unsupported⟩

theorem directions {p base scope xs q} {j : Nat} {x r v projection econ}
    (accepted : (submit p base scope xs).2 = .ok q) (input : xs[j]? = some x)
    (row : q.trace.rows[j]? = some r) (modern : r.detail = .modern v projection econ) :
    BundleDirection7 projection.orchard ∧ BundleDirection7 projection.ironwood :=
  submit_directions accepted input row modern

end Example.FeesNsm
