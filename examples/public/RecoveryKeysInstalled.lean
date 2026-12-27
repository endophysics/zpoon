module

public import Zcash.Chain.Historical.RecoveryKeyBranch
meta import Zcash.Accounting.Historical.Exec
meta import Zcash.Pools.Sapling.Recovery.Spec

open Zcash.Validation.Historical Zcash.Primitives.Historical
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open Zcash.Chain.Historical.Branch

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

open Zcash.Pools.Sapling in
/-- The selected published occurrence supplies the checked bundle (and thus
    `fundingAt`) without a separate gate premise for that edge. -/
public theorem publishedSapling {interp c keys blocks} {edge : Edge} {v r} {p : Recovery.Primitives}
    (prior : RecoveryKeyCertified interp c.active)
    (success : (switchM (validateRecoveryKeys interp) c keys blocks).failure = none)
    (member : edge ∈ (switchM (validateRecoveryKeys interp) c keys blocks).published.active.records)
    (selected : SaplingRecovery.selected edge.result.commitments.projection = some v)
    (present : (SaplingAuthorization.componentOf v).outputs ≠ [])
    (response : SaplingRecovery.responses edge.result.receipts = [r])
    (residual : ∀ t ∈ r.saplingRecovery, Recovery.KeyResidual p.aead t.calls) :
    SaplingRecovery.AcceptedBundle (Recovery.keyPrimitives p) edge.source.raw edge.result v r := by
  have installed := ((validateRecoveryKeys_refines interp).switch_success prior success).1
  exact installed.history.saplingRecoveryKeys member (installed.checked member) selected present response residual

open Zcash.Pools.Orchard in
/-- A staged replacement provides the same guarantee for the selected Action.
    Transport refinement is still required; key decisions are not assumed. -/
public theorem publishedIronwood {interp c keys blocks} {backend : Backend Id} {edge : Edge} {v r}
    {p : Recovery.Primitives} (sound : Refines interp (validateM backend))
    (prior : RecoveryKeyCertified interp c.active)
    (success : (switchM (validateRecoveryKeysM backend) c keys blocks).failure = none)
    (member : edge ∈ (switchM (validateRecoveryKeysM backend) c keys blocks).published.active.records)
    (selected : IronwoodRecovery.selected edge.result.commitments.projection = some v)
    (response : IronwoodRecovery.responses edge.result.receipts = [r])
    (residual : ∀ t ∈ r.ironwoodRecovery, Recovery.KeyResidual p t.calls) :
    IronwoodRecovery.AcceptedBundle (Recovery.keyPrimitives p) edge.source.raw edge.result v r := by
  have installed := ((validateRecoveryKeysM_refines sound).switch_success prior success).1
  exact installed.history.ironwoodRecoveryKeys member (installed.checked member) selected response residual

/-- A selected local contradiction after at least one private installation
    reports progress without publishing it. A healthy retry installs exactly
    its ordinary checked result on the retained path in the fresh generation. -/
public theorem lateVetoRetry {backend : Backend Id} {c : Controller} {keys blocks base scope x y prepared reason}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (validateRecoveryKeysM backend) ⟨base, c.generation⟩ blocks scope x)
    (progressed : c.generation < scope.generation)
    (ready : prepareM backend scope x.source = .ok prepared)
    (veto : RecoveryKeys.check prepared (backend.authorize prepared x.receipts : Exchanges Id).receipts = .error reason)
    {retry : Checked ⟨c.active, scope.generation + 1⟩ y}
    (candidate : validateM backend ⟨c.active, scope.generation + 1⟩ y = .ok retry)
    (healthy : RecoveryKeys.check retry.result.checked.scope retry.result.receipts = .ok ()) :
    let failed := switchM (validateRecoveryKeysM backend) c keys blocks
    failed.failure = some (.finish reason) ∧ 0 < failed.progress ∧ failed.published.active = c.active ∧
      c.generation < failed.published.generation ∧ scope.generation < failed.published.generation ∧
      switchM (validateRecoveryKeysM backend) failed.published [] [y] = ⟨install retry, none, 1⟩ := by
  have stopped := switch_validateRecoveryKeysM_veto cut issued ready veto
  obtain ⟨parent, fresh, privateFresh, retried⟩ := retry_after_validateRecoveryKeysM_veto cut issued ready veto candidate
  exact ⟨by rw [stopped], by simpa only [stopped] using Nat.sub_pos_of_lt progressed,
    parent, fresh, privateFresh, by simpa only [healthy] using retried⟩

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
