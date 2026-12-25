module

public import Zcash.Validation.Historical.Pallas

public section

namespace Downstream.PallasComposition

open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical.Pallas
  (EncodedAlgorithms Reports ConcreteExecutedAt ConcreteReceiptCoverage ExtractionPremises)
open Zcash.Primitives.Pallas (FixedBaseAgreement)

/-- A receipt supplies an accepted plan for its exact original occurrence only
when both the native call meaning and the concrete readback are available. -/
theorem originalReceipt {hash : Interpretation} {algorithms : EncodedAlgorithms}
    {native : HistoricalPrimitives} {before : State} {raw : ByteArray} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {receipts : List Receipt} {source : Occurrence}
    {receipt : Receipt} {reports : Reports}
    (original : source.Original prepared projection raw)
    (paired : (source.job, receipt) ∈ prepared.jobs.zip receipts)
    (shape : SourceReceiptShape prepared source.job receipt)
    (meaning : SourceNativeJob native (nextNativeContext raw before projection.block prepared.era) source.job receipt)
    (calls : Pallas.NativeCallMeaning algorithms native before raw prepared projection reports)
    (executed : ConcreteExecutedAt hash reports source receipt) :
    ∃ plan, AcceptedUse Zcash.Primitives.Pallas.group Pallas.decoder hash algorithms.spec
      source prepared projection raw receipts plan :=
  Pallas.acceptedUse original paired shape meaning calls executed

/-- The two installed balances read back their own ordered pool nets. There
is no assumption of a correct arbitrary decoder or a verified group hash. -/
theorem installedBalances {Transcript : Type} {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Interpretation} {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives}
    {primitives : Primitives} {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : Pallas.NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (coverage : ConcreteReceiptCoverage hash reports result.prepared result.commitments.projection raw result.receipts)
    (bases : FixedBaseAgreement primitives)
    (security : ∀ source plan,
      AcceptedUse Zcash.Primitives.Pallas.group Pallas.decoder hash algorithms.spec source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (ExtractionPremises Zcash.Primitives.Pallas.group
        primitives algorithms.spec source plan transcript)) :
    ∃ orchard ironwood,
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .orchard)
        result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .ironwood)
        result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum :=
  (Pallas.actionInstalledDeltas observed parent provider calls coverage bases security).2.2

end Downstream.PallasComposition
