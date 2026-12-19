module

public import Zcash.Chain.Historical.SaplingRecoveryProofs

public section

namespace SaplingRecoveryExample

open Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Validation.Historical.SaplingRecovery Zcash.Pools.Sapling

/-- Read the first V6 output in the actual funding fold. If it is surplus,
the fold leaves the original obligations intact. No chosen note or native
recovery callback is an input. -/
theorem firstPayment {sha hash blocks before raw receivedAt result p} {v : Zcash.Transaction.V6.View}
    {output : WireV5.Output.View} (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (truth : SaplingRecovery.Truthful p result.receipts)
    (head : result.commitments.projection.view.transactions.head? = some (.v6 v))
    (first : v.sapling.outputs[0]? = some output) :
    ∃ n : Recovery.Note, Recovery.Related p (output.materialize raw) n ∧
      result.completion.recovered[0]? = some ⟨0, n.diversifier ++ n.pkd, Int.ofNat n.value, 2⟩ ∧
      ∃ remaining, SourceConsumeCoinbaseOutput
        (SourceShieldedCoinbaseOutputMatch ⟨0, n.diversifier ++ n.pkd, Int.ofNat n.value, 2⟩)
        (sourceActiveCoinbaseOutputObligations result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy) remaining := by
  have nonempty : v.sapling.outputs ≠ [] := by intro h; simp [h] at first
  obtain ⟨_, bundle⟩ := (accepted history observed truth).bundle (v := .v6 v) head nonempty
  obtain ⟨n, _, prior, next, _, related, atZero, _, start, step, _⟩ := bundle.fundingAt (i := 0) first
  have projected : n.project 0 = ⟨0, n.diversifier ++ n.pkd, Int.ofNat n.value, 2⟩ := by
    have version : n.version = 2 := Recovery.related_project_version related 0
    simp only [Recovery.Note.project, version]
  rw [projected] at atZero step
  simp only [List.take_zero, SourceConsumeCoinbaseOutputs] at start
  exact ⟨n, related, atZero, next, start ▸ step⟩

end SaplingRecoveryExample
