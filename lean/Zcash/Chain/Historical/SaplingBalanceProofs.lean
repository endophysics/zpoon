module

public import Zcash.Validation.Historical.SaplingBalanceProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger Zcash.Accounting.PoolEffects
open SaplingAuthorization
open ActionAuthorization (TxView)

/-- The selected checked prefix. In particular a coinbase has an empty
signing context, not a fictional ordinary input-resolution step. -/
def SaplingPosition (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List CheckedHistory.AcceptedOccurrence) (before : State) (raw : ByteArray)
    (result : MixedBlockValidation.Accepted) (ordinal : Nat) (tx : Transaction)
    (source : Occurrence) (net : Int) : Prop :=
  (ordinal = 0 ∧ source.job.previousOutputs = [] ∧
    ∃ (ordinary : List Transaction) (table : UtxoTable) (amount : Int) (orchard ironwood : HashSet)
      (start folded : Fold) (contributions : List Contributions) (fees : List Int),
      result.commitments.projection.block.transactions = tx :: ordinary ∧
      SourceOutputInsertion tx (before.height + 1) true 0 before.utxos 0 tx.outputs table amount ∧
      start = sourceCoinbaseFold before tx table amount orchard ironwood ∧
      SourceBlockPoolPrefix before.profile (before.height + 1) start ∧
      PoolEffects.SourceOrdinaryEffects before (before.height + 1) start ordinary contributions fees folded ∧
      result.prepared.saplingDelta = folded.saplingValueDelta ∧ start.saplingValueDelta = -net) ∨
  (0 < ordinal ∧ HistoryDerivedContext sha hash (blocks.map recordedBlock) before raw
      result.commitments.projection.block result.commitments.projection.view ordinal tx source.job.previousOutputs ∧
    ∃ (prior next after start : Fold) (flows : Contributions) (fee : Int)
      (coinbase : Transaction) (leading trailing : List Transaction)
      (leadingFlows trailingFlows : List Contributions) (leadingFees trailingFees : List Int),
      result.commitments.projection.block.transactions = coinbase :: (leading ++ tx :: trailing) ∧
      leading.length + 1 = ordinal ∧ SourceBlockPoolPrefix before.profile (before.height + 1) start ∧
      PoolEffects.SourceOrdinaryEffects before (before.height + 1) start leading leadingFlows leadingFees prior ∧
      PoolEffects.SourceOrdinaryEffect before (before.height + 1) prior tx source.job.previousOutputs flows fee next ∧
      PoolEffects.SourceOrdinaryEffects before (before.height + 1) next trailing trailingFlows trailingFees after ∧
      result.prepared.saplingDelta = after.saplingValueDelta ∧ flows.sapling = Flow.ofBalance net ∧
      next.saplingValueDelta = prior.saplingValueDelta - net)

/-- Only events of actual accepted uses at this ordinal are required. -/
def SaplingEventsAt (model : BalanceModel) (hash : Blake2b256.Interpretation)
    (result : MixedBlockValidation.Accepted) (raw : ByteArray) (ordinal : Nat) : Prop :=
  ∀ (source : Occurrence) receipt plan, source.job.txIndex = ordinal → AcceptedUse hash result raw source receipt plan →
    model.Events Coordinates.group (transcript source receipt plan)

/-- The history, actual source, receipt, plan, extraction and public accounting
are selected once. No need for a security premise about any other ordinal. -/
theorem MixedStepObservation.saplingBalance {sha hash before raw receivedAt result blocks}
    {ordinal : Nat} {tx : Transaction} {transaction : TxView} {model : BalanceModel}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) (protocol : model.Protocol Coordinates.group)
    (events : SaplingEventsAt model hash result raw ordinal) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (w : Witnesses),
      AcceptedUse hash result raw source receipt plan ∧ source.transaction = transaction ∧
      source.job.txIndex = ordinal ∧ HiddenBalance model raw source receipt plan w ∧
      tx.saplingBalance = source.balance ∧ tx.saplingBalance = w.net ∧
      (PoolEffects.sourceContributions tx source.job.previousOutputs).sapling.delta = -w.net ∧
      SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta ∧
      SaplingPosition sha hash blocks before raw result ordinal tx source w.net := by
  obtain ⟨source, receipt, original, same, owner, serialized, paired, shape, composition, ledger, installed, position⟩ :=
    observed.saplingAccounting history atTx indexed present
  obtain ⟨plan, use⟩ := observed.saplingUse original paired shape
  obtain ⟨w, hidden⟩ := use.hiddenBalance protocol (events _ _ _ owner use)
  have net := serialized.trans hidden.balance
  refine ⟨source, receipt, plan, w, use, same, owner, hidden, serialized, net, ?_, composition, ledger, installed, ?_⟩
  · rw [PoolEffects.sourceContributions_sound.sapling, Flow.ofBalance_delta, net]
  · rw [← hidden.balance]
    rcases position with ⟨zero, prefixProof⟩ | ⟨positive, derived, prior, next, after, start, flows, fee,
        coinbase, leading, trailing, lf, tf, lfees, tfees, _, _, _, _, layout, count, _, _, checked,
        first, selected, last, delta, flow, step⟩
    · have context := original.context
      rw [owner, zero, V5SignatureDigest.sourcePreparedFold_coinbase_context composition.accepted.transactionEffects] at context
      exact .inl ⟨zero, (Option.some.inj context).symm, prefixProof⟩
    · exact .inr ⟨positive, derived, prior, next, after, start, flows, fee, coinbase, leading, trailing,
        lf, tf, lfees, tfees, layout, count, checked, first, selected, last, delta, flow, step⟩

/-- V4 without Sapling needs no stronger theorem. A V4 bundle is not covered,
even if its public contribution happens to be zero. -/
def ModernSapling (result : MixedBlockValidation.Accepted) : Prop :=
  ∀ (index : Nat) tx, result.commitments.projection.block.transactions[index]? = some tx →
    semanticHasSaplingBundle tx = true →
    ∃ view : TxView, result.commitments.projection.view.transactions[index]? = some view.supported

/-- One entry per original transaction. `none` is unavailable for any present
bundle, including a zero net. A witness inventory keeps the accepted-use
owner at the actual ordinal, not merely a match on the signed amount. -/
inductive SaplingEntry (model : BalanceModel) (hash : Blake2b256.Interpretation)
    (result : MixedBlockValidation.Accepted) (raw : ByteArray) (site : Transaction × Nat) :
    Option Witnesses → Prop where
  | absent : semanticHasSaplingBundle site.1 = false → site.1.saplingBalance = 0 →
      SaplingEntry model hash result raw site none
  | present {source : Occurrence} {receipt plan w} : semanticHasSaplingBundle site.1 = true →
      source.job.txIndex = site.2 → AcceptedUse hash result raw source receipt plan →
      HiddenBalance model raw source receipt plan w → site.1.saplingBalance = source.balance →
      SaplingEntry model hash result raw site (some w)

def saplingNet (w : Option Witnesses) : Int := (w.map Witnesses.net).getD 0

private theorem inventory_sum {model hash result raw} {txs : List Transaction} {start : Nat} {ws}
    (rows : Rows (SaplingEntry model hash result raw) (txs.zipIdx start) ws) :
    (txs.map Transaction.saplingBalance).sum = (ws.map saplingNet).sum := by
  induction txs generalizing start ws with
  | nil => cases rows; rfl
  | cons tx txs ih =>
    rw [List.zipIdx_cons] at rows
    cases rows with
    | cons entry tail =>
      simp only [List.map_cons, List.sum_cons, ih tail]
      cases entry with
      | absent _ zero => rw [zero]; rfl
      | present _ _ _ hidden serialized => rw [serialized, hidden.balance]; rfl

private theorem ordinary_delta {state height start finish txs}
    (fold : SourceOrdinaries state height start txs finish) :
    finish.saplingValueDelta = start.saplingValueDelta - (txs.map Transaction.saplingBalance).sum := by
  induction fold with
  | empty => simp
  | append step _ ih =>
    rw [ih, step.saplingDelta, List.map_cons, List.sum_cons]
    omega

theorem prepared_sapling_delta {before block prepared} (fold : SourcePreparedFold before block prepared) :
    prepared.saplingDelta = -(block.transactions.map Transaction.saplingBalance).sum := by
  obtain ⟨coinbase, ordinary, _, _, _, _, folded, ordered, _, _, _, _, _, _, folds,
    _, _, _, _, _, _, _, _, sapling, _⟩ := fold
  rw [ordered, sapling, ordinary_delta folds]
  simp only [List.map_cons, List.sum_cons, sourceCoinbaseFold]
  omega

/-- Pure and truthful staged execution. All non-Sapling coordinates, intermediate
checks and fee facts remain available through the independent composition. -/
theorem MixedStepObservation.saplingInstalledDelta {sha hash before raw receivedAt result blocks}
    {model : BalanceModel} (observed : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before) (covered : ModernSapling result)
    (protocol : model.Protocol Coordinates.group)
    (events : ∀ index, SaplingEventsAt model hash result raw index) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ ws, Rows (SaplingEntry model hash result raw) result.commitments.projection.block.transactions.zipIdx ws ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance - (ws.map saplingNet).sum := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition history.poolHistory.1
  have atSite : ∀ (index : Nat) tx, result.commitments.projection.block.transactions[index]? = some tx →
      ∃ w, SaplingEntry model hash result raw (tx, index) w := by
    intro index tx found
    cases present : semanticHasSaplingBundle tx with
    | false =>
      have domain := (composition.accepted.transactions tx (List.mem_of_getElem? found)).2.2.2.2.1
      have empty : tx.saplingSpends = [] ∧ tx.saplingCommitments = [] := by
        simpa [semanticHasSaplingBundle] using present
      exact ⟨none, .absent present ((domain.2.2.resolve_left (fun ne => ne empty.1)).resolve_left
        (fun ne => ne empty.2))⟩
    | true =>
      obtain ⟨view, indexed⟩ := covered index tx found present
      obtain ⟨_, _, _, w, use, _, owner, hidden, serialized, _⟩ :=
        observed.saplingBalance (transaction := view) history found indexed present protocol (events index)
      exact ⟨some w, .present present owner use hidden serialized⟩
  obtain ⟨ws, rows⟩ := Rows.collect (xs := result.commitments.projection.block.transactions.zipIdx)
      (R := SaplingEntry model hash result raw) fun i site h => by
    rw [List.getElem?_zipIdx] at h
    cases found : result.commitments.projection.block.transactions[i]? with
    | none => simp [found] at h
    | some tx =>
      have eq : (tx, i) = site := by simpa [found] using h
      rw [← eq]
      exact atSite i tx found
  refine ⟨composition, ledger, ws, rows, ?_⟩
  rw [composition.composition.installed.sapling, prepared_sapling_delta composition.composition.ordered.source,
    inventory_sum rows, Int.sub_eq_add_neg]

end Zcash.Validation.Historical.UtxoProvenance
