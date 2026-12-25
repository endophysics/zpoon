module

public import Zcash.Validation.Historical.Pallas.Realization
public import Zcash.Validation.Historical.Pallas.Proofs
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.Pallas

open Zcash.Primitives.Pallas
open Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger

/-- Read the concrete SDK inputs from an original block and its actual resolved
verification job. The admitted era is supplied by the owning deployment. -/
def preflight (raw : ByteArray) (era : Era) (job : Job) (expectedSpan : Option Span := none) :
    Except Error (BundleReadback realization Zcash.Primitives.Blake2b256.hash raw era job) :=
  preflightBundle realization Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash raw era job expectedSpan

/-- Canonical binding-key bytes from the same original-bundle preflight. -/
def bundleBindingKeyBytes (raw : ByteArray) (era : Era) (job : Job) (expectedSpan : Option Span := none) :
    Except Error ByteArray := do
  let result ← preflight raw era job expectedSpan
  pure result.plan.checked.val.bindingKey.representation.toWireBytes

/-- The selected occurrence owns every original commitment and the concrete
signed fold, even when other occurrences have identical bytes. -/
theorem bundleBindingKey {raw : ByteArray} {era : Era} {job : Job}
    (result : BundleReadback realization Zcash.Primitives.Blake2b256.hash raw era job) :
    let source := result.selection.source
    let plan := result.plan.checked.val
    source.job = job ∧ result.selection.block.transactions[job.txIndex]? = some source.transaction.supported ∧
    source.transaction.bytes = raw ∧ source.transaction.span.Within result.selection.block.span ∧
    plan.commitments.length = source.component.actions.length ∧
    (∀ (index : Nat) (point : Point), plan.commitments[index]? = some point →
      ∃ (action : ActionView) (signature : Span), source.component.actions[index]? = some action ∧
        source.tail.actionSigs[index]? = some signature ∧ Zcash.Validation.Historical.Pallas.decoder action.cv = .ok (some point)) ∧
    plan.bindingKey = Zcash.Primitives.Pallas.bindingKey plan.commitments source.tail.balance ∧
    result.inputs.bindingKey = plan.bindingKey.representation := by
  obtain ⟨count, indexed, _⟩ := indexedBindingKey (R := realization) result.sourcePlan
  exact ⟨result.selection.sameJob, result.selection.atTransaction, result.selection.originalWire.2.1,
    result.selection.originalWire.2.2, count, indexed,
    result.sourcePlan.bindingKey.trans (Zcash.Primitives.Pallas.bindingKey_eq _ _).symm, rfl⟩

theorem bundleBindingKeyMath {raw : ByteArray} {era : Era} {job : Job}
    (result : BundleReadback realization Zcash.Primitives.Blake2b256.hash raw era job) :
    let plan := result.plan.checked.val
    toSW plan.bindingKey = (plan.commitments.map toSW).sum -
      result.selection.source.tail.balance • toSW valueBase := by
  dsimp only
  rw [result.sourcePlan.bindingKey]
  exact Zcash.Primitives.Pallas.bindingKey_spec _ _

abbrev ConcreteExecutedAt := ExecutedAt realization
abbrev ConcreteReceiptCoverage := ReceiptCoverage realization

/-- Concrete checked acceptance for one exactly paired owning receipt. -/
theorem acceptedUse {hash : Interpretation} {algorithms : EncodedAlgorithms}
    {native : HistoricalPrimitives} {before : State} {raw : ByteArray} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {receipts : List Receipt} {source : Occurrence}
    {receipt : Receipt} {reports : Reports}
    (original : source.Original prepared projection raw)
    (paired : (source.job, receipt) ∈ prepared.jobs.zip receipts)
    (shape : SourceReceiptShape prepared source.job receipt)
    (meaning : SourceNativeJob native (nextNativeContext raw before projection.block prepared.era) source.job receipt)
    (calls : NativeCallMeaning algorithms native before raw prepared projection reports)
    (executed : ConcreteExecutedAt hash reports source receipt) :
    ∃ plan, AcceptedUse Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder hash algorithms.spec source prepared projection raw receipts plan :=
  acceptedUseOfCheckedReceipt (R := realization) original paired shape meaning calls executed

/-- The maintained mixed observation consumes the concrete Action route for
the given original pool/transaction index, retaining unrelated native meanings. -/
theorem actionAuthorization {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Interpretation}
    {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives} {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted}
    {tx : Transaction} {pool : Pool} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (coverage : ∀ source receipt, source.pool = pool → source.job.txIndex = ordinal →
      source.Original result.prepared result.commitments.projection raw →
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts →
      SourceReceiptShape result.prepared source.job receipt → ConcreteExecutedAt hash reports source receipt) :
    ∃ (source : Occurrence) (plan : Plan), source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      AcceptedUse Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder hash algorithms.spec source result.prepared
        result.commitments.projection raw result.receipts plan :=
  actionAuthorizationWith (R := realization) observed parent provider calls atTx present coverage

/-- Same accepted step and installed pool state; fixed encodings agree with
only the named group-hash bases. No broader hash-to-curve claim is used. -/
theorem actionInstalledDeltas {Transcript : Type} {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Interpretation}
    {algorithms : EncodedAlgorithms} {native : HistoricalPrimitives} {primitives : Primitives} {reports : Reports}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (calls : NativeCallMeaning algorithms native before raw result.prepared result.commitments.projection reports)
    (coverage : ConcreteReceiptCoverage hash reports result.prepared result.commitments.projection raw result.receipts)
    (bases : FixedBaseAgreement primitives)
    (security : ∀ source plan,
      AcceptedUse Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder hash algorithms.spec source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (ExtractionPremises Zcash.Primitives.Pallas.group primitives algorithms.spec source plan transcript)) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum :=
  installedDeltasWith (R := realization) observed parent provider calls coverage ((protocolBases_iff primitives).mpr bases) security

end Zcash.Validation.Historical.Pallas
