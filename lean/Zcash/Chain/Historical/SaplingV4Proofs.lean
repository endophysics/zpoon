module

public import Zcash.Chain.Historical.SaplingAuthorityProofs
public import Zcash.Validation.Historical.SaplingV4CheckProofs
public import Zcash.Transaction.V4.ValueReadbackProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Upgrades.Historical
open SaplingAuthorization (Plan verifyJob nativeSaplingReceipt)
open SaplingTreeValidation (InitialRootAgreement)
open Zcash.Primitives.Pedersen.Protocol (tree)
open CheckedHistory (AcceptedOccurrence)
open MixedBlockValidation (Accepted)

/-- The actual V4 result comes from the successful mixed finishing gate, not
from a hypothesized match to an independently obtained provider transcript. -/
structure AcceptedV4SaplingUse (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (time : Nat) (result : Accepted) (ordinal : Nat)
    (tx : Transaction) (view : Zcash.Transaction.V4.View)
    (source : SaplingV4.Occurrence) (receipt : Receipt) (plan : Plan) : Prop where
  original : source.Original result.prepared result.commitments.projection raw
  transaction : source.transaction = view
  owner : source.job.txIndex = ordinal
  atTx : result.commitments.projection.block.transactions[ordinal]? = some tx
  paired : (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts
  shape : SourceReceiptShape result.prepared source.job receipt
  inputs : SaplingV4.SourcePlan Coordinates.group hash source plan
  observed : receipt.saplingV4Authorization = some (SaplingV4.batch plan source)
  constructed : SaplingV4.buildPlan Coordinates.group hash source
    ((SaplingV4.batch plan source).spends.map (·.inputs))
    ((SaplingV4.batch plan source).outputs.map (·.inputs)) = .ok plan
  balance : tx.saplingBalance = source.balance
  within : view.span.Within result.commitments.projection.view.span
  composition : SourceMixedPoolComposition sha hash before raw time result
  ledger : SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after

private theorem v4Fields {sha hash cursor} {projection : MixedBlockProjection.Projection}
    {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V4.View}
    (original : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some (.v4 view)) :
    tx.version = Int.ofNat view.version.raw ∧ tx.overwintered = view.version.overwintered ∧
      tx.saplingBalance = view.saplingBalance := by
  obtain ⟨planned, projected, same, found, role⟩ := original.transaction_at_role indexed
  have eq := Option.some.inj (found.symm.trans atTx)
  subst projected
  cases role with
  | @preV5 index body domain bounded transaction plans transactions identity fields rest =>
    change body = .v4 view at same
    subst body
    rw [fields]
    exact ⟨rfl, rfl, rfl⟩
  | v5 => cases same
  | v6 => cases same

private theorem v4ReceiptOwner {sha hash before raw time result ordinal tx view}
    (composition : SourceMixedPoolComposition sha hash before raw time result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingV4.Occurrence) (receipt : Receipt),
      source.Original result.prepared result.commitments.projection raw ∧ source.transaction = view ∧
        source.job.txIndex = ordinal ∧ (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
        SourceReceiptShape result.prepared source.job receipt ∧ tx.saplingBalance = source.balance ∧
        view.span.Within result.commitments.projection.view.span := by
  let prepared := result.prepared
  let projection := result.commitments.projection
  have step := composition.accepted
  have binding := step.binding
  have atPrepared : prepared.block.transactions[ordinal]? = some tx := by
    simpa only [prepared, binding.2.1] using atTx
  have original := composition.original.1.commitments.projection
  obtain ⟨version, flag, balance⟩ := v4Fields original atTx indexed
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨plan, _, wire, _, _, assembled⟩ := original
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  obtain ⟨wire, bytes, _, within⟩ := framed.transaction_at indexed
  change Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next at wire
  have format := wire.2.2.2.choose_spec.2.1
  have nonmodern : ¬ SourceModernAuthorization tx := by
    simp [SourceModernAuthorization, version, format.2.1]
  have ctx : ∃ previous, prepared.scriptContexts[ordinal]? = some previous := by
    cases ordinal with
    | zero => exact ⟨[], V5SignatureDigest.sourcePreparedFold_coinbase_context step.transactionEffects⟩
    | succ index =>
      obtain ⟨previous, _, _, _, _, _, _, _, _, _, _, _, _, _, context, _⟩ :=
        composition.composition.ordered.ordinaryAt (Nat.succ_pos index) atTx
      exact ⟨previous, context⟩
  obtain ⟨previous, context⟩ := ctx
  obtain ⟨receipt, paired, shape⟩ := nativeSaplingReceipt binding.2.2.2 step.exactReceiptShapes
    atPrepared context present
  simp only [ite_eq_right nonmodern] at paired shape
  have streams := SaplingHistory.transactionReadback original atTx indexed
  have nonempty : 0 < view.spends.length + view.saplingOutputs.length := by
    by_contra! empty
    have noSpend : view.spends = [] := List.length_eq_zero_iff.mp (by omega)
    have noOutput : view.saplingOutputs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [semanticHasSaplingBundle, streams.1, streams.2, SaplingHistory.sourceSpends, SaplingHistory.sourceCommitments,
      SaplingTreeOccurrences.outputs, noSpend, noOutput] at present
  have required := wire.binding_iff_nonempty.mpr nonempty
  obtain ⟨signature, signatureAt⟩ := Option.isSome_iff_exists.mp required
  have era : eraAt prepared.before.profile.consensus (prepared.before.height + 1) = some prepared.era := by
    change eraAt result.prepared.before.profile.consensus (result.prepared.before.height + 1) = some result.prepared.era
    rw [binding.1, eraAt_matches_source]
    exact step.admission.eraSelected
  have admitted : prepared.effective.format.acceptsVersion view.version.raw view.version.overwintered
      view.groupId.toNat 0 = true := by
    have accepted : SourceTransactionFormat prepared.era tx :=
      (step.transactions tx (List.mem_of_getElem? atTx)).2.1
    change (formatFor prepared.era).acceptsVersion view.version.raw view.version.overwintered view.groupId.toNat 0 = true
    cases e : prepared.era <;> simp [SourceTransactionFormat, e, version, flag, format.1, format.2.1] at accepted
    all_goals simp [Zcash.Transaction.Historical.Format.acceptsVersion, format.1, format.2.1,
      format.2.2, Zcash.Transaction.V4.saplingV4GroupId]
  let job := verifyJob prepared.before prepared.block ordinal []
  let source : SaplingV4.Occurrence := ⟨job, view, prepared.era, SaplingV4.signaturePolicyAt prepared, signature⟩
  have selected : source.Selected prepared projection :=
    ⟨indexed, rfl, congrArg Block.hash binding.2.1, congrArg Block.rawSha256 binding.2.1, era,
      rfl, rfl, format, admitted, nonempty, signatureAt⟩
  exact ⟨source, receipt, ⟨selected, wire, bytes⟩, rfl, rfl, paired, shape, balance, within⟩

theorem MixedStepObservation.saplingV4Use {sha hash before raw time result ordinal tx view}
    (observed : MixedStepObservation sha hash before raw time result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ source receipt plan, AcceptedV4SaplingUse sha hash before raw time result ordinal tx view source receipt plan := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  obtain ⟨source, receipt, own, transaction, ordinalEq, paired, shape, balance, within⟩ :=
    v4ReceiptOwner composition atTx indexed present
  have selection := own.toSelected.selected
  rw [← shape.1.1] at selection
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have checked := SaplingV4.check_member (MixedBlockValidation.finish_saplingV4Inputs finished) (List.of_mem_zip paired).2
  obtain ⟨plan, inputs, batch, built⟩ := SaplingV4.checkOne_plan own selection checked
  exact ⟨source, receipt, plan, own, transaction, ordinalEq, atTx, paired, shape, inputs, batch, built,
    balance, within, composition, ledger⟩

end Zcash.Validation.Historical.UtxoProvenance
