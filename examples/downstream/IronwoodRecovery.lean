module

public import Zcash.Chain.Historical.IronwoodRecoveryProofs

public section

namespace IronwoodRecoveryExample

open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.IronwoodRecovery Zcash.Pools.Orchard

/-- Read both original Actions on an installed step. Different receipts need
not mean different values in general. Here the two observed values distinguish
the outputs, so the two recovered notes must differ as well. -/
theorem distinguish {sha hash blocks before raw receivedAt result p} {v : Zcash.Transaction.V6.View}
    {a b : WireV5.Action.View} {o₀ o₁ : RecoveredOutput}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (truth : Truthful p result.receipts)
    (first : result.commitments.projection.view.transactions.head? = some (.v6 v))
    (actions : v.ironwood.actions = [a, b]) (outputs : result.completion.ironwoodRecovered = [o₀, o₁])
    (different : o₀.value ≠ o₁.value) :
    ∃ n₀ n₁ : Recovery.Note, Recovery.Related p (a.materialize raw) n₀ ∧
      Recovery.Related p (b.materialize raw) n₁ ∧ o₀ = n₀.project 0 ∧ o₁ = n₁.project 1 ∧ n₀ ≠ n₁ := by
  have covered := (accepted history observed truth).2.2
  rw [selected_some.mpr ⟨first, by simp [actions]⟩] at covered
  obtain ⟨_, bundle⟩ := covered
  obtain ⟨_, _, _, n₀, _, _, atZero, zero, _⟩ := bundle.actionAt (i := 0) (a := a) (by simp [actions])
  obtain ⟨_, _, _, n₁, _, _, atOne, one, _⟩ := bundle.actionAt (i := 1) (a := b) (by simp [actions])
  simp [outputs] at atZero atOne
  subst_vars
  exact ⟨n₀, n₁, zero.recovered, one.recovered, zero.projected, one.projected, by
    intro same
    apply different
    rw [zero.projected, one.projected, same]
    rfl⟩

end IronwoodRecoveryExample
