module

public import Zcash.Chain.Historical.SaplingBalanceProofs

public section

namespace SaplingBalance

open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical Zcash.Primitives.Historical
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement

variable {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    {blocks : List CheckedHistory.AcceptedOccurrence} {model : BalanceModel}
    (step : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (protocol : model.Protocol Coordinates.group)

include step history protocol

/-- Start with two original V5 effects. Each selected witness belongs to the
same returned inventory; use `use.inputs.spendAt` and `.outputAt` at these
indices for the original proof spans and exact native calls. -/
example {ordinal s o : Nat} {tx : Transaction} {view : Zcash.Transaction.V5.View}
    {spend : WireV5.Spend.View} {output : WireV5.Output.View}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v5 view))
    (present : semanticHasSaplingBundle tx = true) (events : SaplingEventsAt model hash result raw ordinal)
    (hs : view.sapling.spends[s]? = some spend) (ho : view.sapling.outputs[o]? = some output) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (w : Witnesses)
      (si : SpendInputs) (oi : OutputInputs) (sw : SpendWitness) (ow : OutputWitness),
      AcceptedUse hash result raw source receipt plan ∧ source.job.txIndex = ordinal ∧
      HiddenBalance model raw source receipt plan w ∧
      plan.spends[s]? = some si ∧ SpendSource Coordinates.group (view.sapling.anchor.map Prod.fst) spend si ∧
      w.spends[s]? = some sw ∧ SpendMeaning Coordinates.group model.primitives si sw ∧
      plan.outputs[o]? = some oi ∧ OutputSource Coordinates.group output oi ∧
      w.outputs[o]? = some ow ∧ OutputMeaning Coordinates.group model.primitives oi ow ∧
      tx.saplingBalance = spendValues w.spends - outputValues w.outputs ∧
      SaplingPosition sha hash blocks before raw result ordinal tx source w.net ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, plan, w, use, same, owner, hidden, _, net, _, _, _, installed, position⟩ :=
    step.saplingBalance (transaction := .v5 view) history atTx indexed present protocol events
  have region : source.component = view.sapling := by rw [Occurrence.component, same]; rfl
  rw [← region] at hs ho
  obtain ⟨si, siAt, sr⟩ := use.inputs.spends.atLeft hs
  obtain ⟨oi, oiAt, orow⟩ := use.inputs.outputs.atLeft ho
  obtain ⟨sw, swAt, sm⟩ := hidden.ordered.spends.atLeft siAt
  obtain ⟨ow, owAt, om⟩ := hidden.ordered.outputs.atLeft oiAt
  rw [region] at sr
  exact ⟨source, receipt, plan, w, si, oi, sw, ow, use, owner, hidden, siAt, sr, swAt, sm,
    oiAt, orow, owAt, om, net, position, installed⟩

/-- V6 Output-only: no Spend witnesses, but still a binding signature. -/
example {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V6.View}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v6 view))
    (present : semanticHasSaplingBundle tx = true) (empty : view.sapling.spends = [])
    (events : SaplingEventsAt model hash result raw ordinal) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (w : Witnesses),
      AcceptedUse hash result raw source receipt plan ∧ HiddenBalance model raw source receipt plan w ∧
      w.spends = [] ∧ tx.saplingBalance = -outputValues w.outputs ∧
      RedJubjub.BindingValid Coordinates.group model.red plan.bindingKey plan.message (source.bindingSig.extract raw) ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, plan, w, use, same, _, hidden, _, net, _, _, _, installed, _⟩ :=
    step.saplingBalance (transaction := .v6 view) history atTx indexed present protocol events
  have region : source.component = view.sapling := by rw [Occurrence.component, same]; rfl
  have count := use.inputs.spends.lengths.trans hidden.ordered.spends.lengths
  have nil : w.spends = [] := by simpa [region, empty] using count.symm
  exact ⟨source, receipt, plan, w, use, hidden, nil, by simpa [Witnesses.net, totalNet, nil, spendValues] using net,
    hidden.statements.binding, installed⟩

/-- An original V5 coinbase with Outputs and no Spends. The witnesses and
binding obligation are conditional on the same protocol and extraction events
as the accepted-use theorem; no fixture openings are assumed here. -/
example {tx : Transaction} {view : Zcash.Transaction.V5.View}
    (atTx : result.commitments.projection.block.transactions[0]? = some tx)
    (indexed : result.commitments.projection.view.transactions[0]? = some (.v5 view))
    (present : semanticHasSaplingBundle tx = true) (empty : view.sapling.spends = [])
    (events : SaplingEventsAt model hash result raw 0) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (w : Witnesses),
      AcceptedUse hash result raw source receipt plan ∧ source.job.previousOutputs = [] ∧
      HiddenBalance model raw source receipt plan w ∧ w.spends = [] ∧
      tx.saplingBalance = -outputValues w.outputs ∧
      RedJubjub.BindingValid Coordinates.group model.red plan.bindingKey plan.message
        (source.bindingSig.extract raw) ∧
      (∃ ordinary table amount orchard ironwood, ∃ start folded : Fold, ∃ contributions fees,
        result.commitments.projection.block.transactions = tx :: ordinary ∧
        SourceOutputInsertion tx (before.height + 1) true 0 before.utxos 0 tx.outputs table amount ∧
        start = sourceCoinbaseFold before tx table amount orchard ironwood ∧
        start.saplingValueDelta = -w.net ∧
        PoolEffects.SourceOrdinaryEffects before (before.height + 1) start ordinary contributions fees folded ∧
        result.prepared.saplingDelta = folded.saplingValueDelta) ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, plan, w, use, same, _, hidden, _, net, _, _, _, installed, position⟩ :=
    step.saplingBalance (transaction := .v5 view) history atTx indexed present protocol events
  have region : source.component = view.sapling := by rw [Occurrence.component, same]; rfl
  have count := use.inputs.spends.lengths.trans hidden.ordered.spends.lengths
  have nil : w.spends = [] := by simpa [region, empty] using count.symm
  rcases position with ⟨_, context, ordinary, table, amount, orchard, ironwood, start, folded,
    contributions, fees, block, insertion, startEq, _, effects, delta, initial⟩ | ⟨positive, _⟩
  · exact ⟨source, receipt, plan, w, use, context, hidden, nil,
      by simpa [Witnesses.net, totalNet, nil, spendValues] using net,
      hidden.statements.binding, ⟨ordinary, table, amount, orchard, ironwood, start, folded,
        contributions, fees, block, insertion, startEq, initial, effects, delta⟩,
      installed⟩
  · exact False.elim (Nat.lt_irrefl 0 positive)

/-- A present V4 bundle is not covered by the modern inventory theorem,
even when its serialized balance is zero. The original view is decisive. -/
example {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V4.View}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) (_zero : tx.saplingBalance = 0) :
    ¬ ModernSapling result := by
  intro modern
  obtain ⟨supported, hs⟩ := modern ordinal tx atTx present
  rw [indexed] at hs
  cases supported <;> cases hs

/-- Every ordinal, including coinbase and non-Sapling transactions. -/
example (modern : ModernSapling result) (events : ∀ i, SaplingEventsAt model hash result raw i) :
    ∃ ws, Rows (SaplingEntry model hash result raw) result.commitments.projection.block.transactions.zipIdx ws ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance - (ws.map saplingNet).sum :=
  (step.saplingInstalledDelta history modern protocol events).2.2

end SaplingBalance
