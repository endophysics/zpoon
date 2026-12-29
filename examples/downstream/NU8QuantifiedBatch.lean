module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified

public section

namespace Downstream.NU8QuantifiedBatch

open Zcash.Experimental.NU8.Parallel
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Group
open Zcash.Experimental.NU8.Authorization.Shielded (Action)
open Zcash.Primitives

/-- The probability and deterministic conclusions apply to the same original
    Action selected by its index, not to an independently supplied message. -/
theorem selectedAction {p sha q} {g : SpendBatch.Group p} {width : Width} {quota : Quota}
    {a : Action} {i B : Nat} {δ μ : ℚ} (session : Session B) (source : p.Coverage sha q)
    (selected : g.bundle.actions[i]? = some a) (δnonneg : 0 ≤ δ) (μnonneg : 0 ≤ μ)
    (realizes : session.Realizes δ μ) :
    session.probability (ActionError g width quota a) ≤
        (B : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ) ∧
      ∀ (r : Execution g width .conditional quota) observations,
        r.Observed observations → ¬ TranscriptBad observations → r.verdict = .ok none →
        r.IndividualsMatch Member.individual →
        ∃ tx, p.owner.candidate.prepared.block.view.transactions[g.occurrence]? = some (.v7 tx) ∧
          RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  refine ⟨session.original_action_error_le source selected δnonneg μnonneg realizes, ?_⟩
  intro run obs seen outside accepted individuals
  exact run.accepted_original_action source seen outside accepted individuals selected

end Downstream.NU8QuantifiedBatch
