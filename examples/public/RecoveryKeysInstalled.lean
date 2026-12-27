module

public import Zcash.Chain.Historical.RecoveryKeys
meta import Zcash.Accounting.Historical.Exec
meta import Zcash.Pools.Sapling.Recovery.Spec

open Zcash.Validation.Historical Zcash.Primitives.Historical
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)

namespace RecoveryKeysInstalled

open Zcash.Pools.Sapling in
/-- Use the actual installed Sapling projection as one turn of funding
    consumption. No SDK oracle, private opening or callback for keys is needed. -/
public theorem fundingOccurrence {sha hash before blocks raw receivedAt result v r i a}
    {p : Recovery.Primitives} (prior : MixedExecutionHistory sha hash blocks before)
    (step : MixedStepObservation sha hash before raw receivedAt result)
    (gate : RecoveryKeys.check result.checked.scope result.receipts = .ok ())
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (response : SaplingRecovery.responses result.receipts = [r])
    (present : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.KeyResidual p.aead t.calls)
    (found : (SaplingAuthorization.componentOf v).outputs[i]? = some a) :
    ∃ n tx priorObligations next remaining,
      Recovery.Related (Recovery.keyPrimitives p) (a.materialize raw) n ∧
      result.completion.recovered[i]? = some (n.project i) ∧
      result.prepared.block.transactions.head? = some tx ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.take i)
        (sourceActiveCoinbaseOutputObligations result.prepared.before.profile.consensus
          (result.prepared.before.height + 1) result.prepared.totalSubsidy) priorObligations ∧
      SourceConsumeCoinbaseOutput (SourceShieldedCoinbaseOutputMatch (n.project i)) priorObligations next ∧
      SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch (result.completion.recovered.drop (i+1)) next remaining ∧
      SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch tx.outputs remaining [] :=
  (RecoveryKeys.saplingInstalled prior step gate selected present response residual).1.fundingAt found

open Zcash.Pools.Orchard in
/-- The selected Ironwood output has the exact full note and Action ordinal,
    without granting the result any Sapling/transparent funding role. -/
public theorem ironwoodOccurrence {sha hash before blocks raw receivedAt result v r i a}
    {p : Recovery.Primitives} (prior : MixedExecutionHistory sha hash blocks before)
    (step : MixedStepObservation sha hash before raw receivedAt result)
    (gate : RecoveryKeys.check result.checked.scope result.receipts = .ok ())
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (residual : ∀ t ∈ r.ironwoodRecovery, Recovery.KeyResidual p t.calls)
    (found : v.ironwood.actions[i]? = some a) :
    ∃ t o n, r.ironwoodRecovery[i]? = some t ∧ result.completion.ironwoodRecovered[i]? = some o ∧
      IronwoodRecovery.Entry (Recovery.keyPrimitives p) raw result.prepared.block.rawSha256 v.branchId.toNat i a t o n := by
  obtain ⟨_, t, o, n, trace, _, installed, entry, _⟩ :=
    (RecoveryKeys.ironwoodInstalled prior step gate selected response residual).1.actionAt found
  exact ⟨t, o, n, trace, installed, entry⟩

end RecoveryKeysInstalled

/-- Bounded component of the real occurrence-consuming funding rule. The
    fixture is not itself a recovered note, a block or an installed transition. -/
public def main : IO Unit := do
  let recipient := Zcash.Pools.Sapling.Recovery.le 43 17
  let first : CoinbaseOutputObligation := .funding ⟨1, ⟨.sapling, "", recipient⟩, 8⟩
  let second : CoinbaseOutputObligation := .funding ⟨2, ⟨.sapling, "", recipient⟩, 8⟩
  let consume := fun index => consumeCoinbaseOutputMatch (shieldedCoinbaseOutputMatch ⟨index, recipient, 8, 2⟩)
  let remaining := consume 0 [first, second]
  unless remaining == [second] && (consume 1 remaining).isEmpty do
    throw (IO.userError "duplicate funding obligations lost occurrence identity")
  IO.println "ok: equal recipient and amount consume distinct obligations in order"
