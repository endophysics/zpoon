module

public import Zcash.Primitives.Pallas.GroupHash.Bases
public import Zcash.Validation.Historical.RedPallas
public import Zcash.Validation.Historical.Pallas

public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Accounting.PoolEffects Zcash.Upgrades.Historical
open Zcash.Primitives.Blake2b256 renaming hash → h256
open Zcash.Validation.Historical.ActionAuthorization Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Primitives.Pallas (toSW)
open Zcash.Primitives.Pallas.GroupHash (specialize)
open MixedBlockValidation (Accepted)

namespace RedPallas

variable {before : State} {raw : ByteArray} {receivedAt : Nat} {reports : Attachments} {result : Accepted}

/-- The locally checked signatures and signed binding-key equation on the
    exact installed occurrence. `other` supplies unrelated operations only. -/
theorem Installed.protocolSignatures (ok : Installed before raw receivedAt reports result)
    (parent : AcceptedHistory before) (other : Primitives) {ordinal : Nat} {tx : Transaction} {pool : Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : Occurrence) (plan : Plan), source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ Authorized reports result raw source plan ∧
      source.transaction.CommonMessage h256 source.job.previousOutputs plan.message ∧
      (∀ (i : Nat) (action : ActionView), source.component.actions[i]? = some action →
        ∃ (span : Zcash.Encoding.Fields.Span) (key : Point), source.tail.actionSigs[i]? = some span ∧
          Point.Decodes action.rk key ∧ key ≠ .identity ∧ SignatureSpan raw source.tail.span span ∧
          Zcash.Primitives.RedPallas.ProtocolValid (specialize other) .spendAuth
            action.rk.toWireBytes plan.message.val (span.extract raw)) ∧
      toSW plan.bindingKey = (plan.commitments.map toSW).sum -
        source.tail.balance • toSW ((specialize other).groupHash "z.cash:Orchard-cv" "v") ∧
      SignatureSpan raw source.tail.span source.tail.bindingSig ∧
      Zcash.Primitives.RedPallas.ProtocolValid (specialize other) .binding
        plan.bindingKey.representation.toWireBytes plan.message.val (source.tail.bindingSig.extract raw) := by
  obtain ⟨source, plan, same, index, balance, _, authorized⟩ := ok.localAuthorization parent atTx present
  obtain ⟨message, spends, key, span, binding⟩ := authorized.signatures
  have transfer := fun role => Zcash.Primitives.Pallas.GroupHash.roleBaseAgreement other role
  refine ⟨source, plan, same, index, balance, authorized, message, ?_, ?_, span,
    (Zcash.Primitives.RedPallas.valid_iff_protocolValid _ _ _ _ _ (transfer .binding)).mp binding⟩
  · intro i action atAction
    obtain ⟨sig, vk, atSig, decodes, ne, within, valid⟩ := spends i action atAction
    exact ⟨sig, vk, atSig, decodes, ne, within,
      (Zcash.Primitives.RedPallas.valid_iff_protocolValid _ _ _ _ _ (transfer .spendAuth)).mp valid⟩
  · rw [key]
    exact Zcash.Primitives.Pallas.GroupHash.bindingKey_spec other _ _

/-- Aggregate-proof meaning, extraction and non-equivocation remain explicit.
    Only the three fixed-base equations are now discharged. -/
theorem Installed.actionInstalledDeltasGroupHash {Transcript : Type} (other : Primitives) {proof : Aggregate}
    (ok : Installed before raw receivedAt reports result) (parent : AcceptedHistory before)
    (aggregate : AggregateMeaning proof reports result)
    (security : ∀ source plan,
      AcceptedUse Zcash.Primitives.Pallas.group Pallas.decoder h256 (algorithms proof) source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (Pallas.ExtractionPremises Zcash.Primitives.Pallas.group (specialize other)
        (algorithms proof) source plan transcript)) :
    SourceMixedPoolComposition Zcash.Primitives.Sha256.hash h256 before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group (specialize other) .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group (specialize other) .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum :=
  ok.actionInstalledDeltas parent aggregate
    (Zcash.Primitives.Pallas.GroupHash.fixedBaseAgreement other) security

end RedPallas

namespace Pallas

/-- The existing provider route with the identical concrete base derivation. -/
theorem actionInstalledDeltasGroupHash {Transcript : Type} {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives} (other : Primitives) {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (coverage : ConcreteReceiptCoverage hash reports result.prepared result.commitments.projection raw result.receipts)
    (security : ∀ source plan,
      AcceptedUse Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder hash algorithms.spec source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (ExtractionPremises Zcash.Primitives.Pallas.group (specialize other) algorithms.spec source plan transcript)) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group (specialize other) .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group (specialize other) .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum :=
  actionInstalledDeltas observed parent provider calls coverage
    (Zcash.Primitives.Pallas.GroupHash.fixedBaseAgreement other) security

end Pallas

end Zcash.Validation.Historical
