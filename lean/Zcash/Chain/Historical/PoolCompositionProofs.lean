module

public import Zcash.Chain.Historical.LedgerProofs
public import Zcash.Chain.Historical.UtxoMixedProofs
public import Zcash.Validation.Historical.PoolStateEffectsProofs
public import Zcash.Validation.Historical.HistoryChainProofs

@[expose] public section

namespace Zcash.Chain.Historical

open Zcash.Validation.Historical Zcash.Primitives.Historical PoolLedger

theorem SourcePreparedStep.poolComposition {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    SourceInstalledPoolComposition before block prepared receipts after ∧
      SourceLedgerDelta before block prepared.feeTotal after :=
  ⟨⟨PoolEffects.prepared_composition step.transactionEffects, step.coinbaseAccounting,
    step.installedBalances, step.poolStateEffects⟩, step.ledgerDelta⟩

/-- In an active block with no Orchard bundles, only the active flag and
the exact owning anchor insertion are allowed to change in the Orchard slice. -/
theorem SourcePreparedStep.orchard_empty {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (active : prepared.era.hasOrchard = true) (absent : ∀ tx ∈ block.transactions, tx.orchard = none) :
    after.orchard.active = true ∧ after.orchard.current = before.orchard.current ∧
      after.orchard.anchors = before.orchard.anchors.insert before.orchard.current.root before.orchard.current.root ∧
      after.orchard.nullifiers = before.orchard.nullifiers ∧ after.orchard.valueBalance = before.orchard.valueBalance := by
  obtain ⟨_, _, _, _, _, _, _, _, _, owned, _, _⟩ := step.poolStateEffects
  obtain ⟨noCommitments, _, noNullifiers⟩ := owned.noBundles (step.binding.2.1.symm ▸ absent)
  have frame := owned.activeEmpty active noCommitments
  simpa only [step.binding.1, noNullifiers, prepared_orchard_absent_delta step.transactionEffects absent,
    Int.add_zero] using frame

/-- Ironwood's empty active slice applies the same lifecycle rule to its own
parent tree, anchors, nullifiers and balance, including at activation. -/
theorem SourcePreparedStep.ironwood_empty {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (active : prepared.era.hasIronwood = true) (absent : ∀ tx ∈ block.transactions, tx.ironwood = none) :
    after.ironwood.active = true ∧ after.ironwood.current = before.ironwood.current ∧
      after.ironwood.anchors = before.ironwood.anchors.insert before.ironwood.current.root before.ironwood.current.root ∧
      after.ironwood.nullifiers = before.ironwood.nullifiers ∧ after.ironwood.valueBalance = before.ironwood.valueBalance := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, owned, _⟩ := step.poolStateEffects
  obtain ⟨noCommitments, _, noNullifiers⟩ := owned.noBundles (step.binding.2.1.symm ▸ absent)
  have frame := owned.activeEmpty active noCommitments
  simpa only [step.binding.1, noNullifiers, prepared_ironwood_absent_delta step.transactionEffects absent,
    Int.add_zero] using frame

/-- Read the complete format-specific DTO source at a selected accounting
occurrence. A transaction ID or transparent-only byte certificate would not
suffice for the shielded contributions at this ordinal. -/
theorem PoolLedger.SourceMixedPoolComposition.transactionAt
    {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {ordinal : Nat} {tx : Transaction}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx) :
    ∃ view planned, result.commitments.projection.view.transactions[ordinal]? = some view ∧
      planned.view = view ∧ MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx] := by
  have source := composition.original.1.commitments.projection
  have within : ordinal < result.commitments.projection.view.transactions.length := by
    have lengths : result.commitments.projection.view.transactions.length =
        result.commitments.projection.block.transactions.length := source.occurrence_lengths
    rw [lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let view := result.commitments.projection.view.transactions[ordinal]
  have selected : result.commitments.projection.view.transactions[ordinal]? = some view :=
    List.getElem?_eq_getElem within
  obtain ⟨planned, projected, eqView, found, readback⟩ := source.transaction_at_role selected
  have same := Option.some.inj (found.symm.trans atTx)
  subst projected
  exact ⟨view, planned, selected, eqView, readback⟩

private theorem sourcePoolOccurrences_at {transactions : List Transaction} {ordinal : Nat}
    {tx : Transaction} (start : Nat) (atTx : transactions[ordinal]? = some tx) :
    (PoolStateEffects.sourcePoolOccurrences start transactions)[ordinal]? =
      (PoolStateEffects.sourcePoolOccurrences (start + ordinal) [tx]).head? := by
  induction transactions generalizing start ordinal with
  | nil => simp at atTx
  | cons head tail ih =>
      cases ordinal with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atTx
          subst head
          rfl
      | succ ordinal =>
          simp only [List.getElem?_cons_succ] at atTx
          simpa only [PoolStateEffects.sourcePoolOccurrences, List.getElem?_cons_succ, Nat.add_assoc,
            Nat.add_comm 1 ordinal] using ih (start + 1) atTx

/-- Every serialized occurrence retains its own shielded event lists. It is
the same transaction as the full original projection, including its legacy
or modern format fields, not another occurrence with the same leaf. -/
theorem PoolLedger.SourceMixedPoolComposition.eventsAt
    {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {ordinal : Nat} {tx : Transaction}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx) :
    ∃ view planned events, result.commitments.projection.view.transactions[ordinal]? = some view ∧
      planned.view = view ∧ MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx] ∧
      PoolStateEffects.SourcePoolEventReadback result.prepared events ∧
      events[ordinal]? = (PoolStateEffects.sourcePoolOccurrences ordinal [tx]).head? := by
  obtain ⟨view, planned, selected, same, roles⟩ := composition.transactionAt atTx
  obtain ⟨_, events, _, _, readback, _⟩ := composition.composition.effects
  have indexed : events[ordinal]? = (PoolStateEffects.sourcePoolOccurrences ordinal [tx]).head? := by
    rw [show events = PoolStateEffects.sourcePoolOccurrences 0 result.prepared.block.transactions from readback,
      composition.accepted.binding.2.1]
    simpa using sourcePoolOccurrences_at 0 atTx
  exact ⟨view, planned, events, selected, same, roles, readback, indexed⟩

end Zcash.Chain.Historical

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives
open Zcash.Chain.Historical
open Zcash.Chain.Historical.PoolLedger

/-- Recover checked accounting and all installed effects from the actual pure
or truthful staged result. The ordinary preparation equation and the checked
MMR finalizer come from the same observation, not a second candidate. -/
theorem MixedStepObservation.poolComposition {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observation : MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  obtain ⟨source, prepared, finalized⟩ := observation.source
  obtain ⟨step, invariant⟩ := CheckedHistory.finalize_prepared_step parent prepared finalized
  obtain ⟨composed, ledger⟩ := step.poolComposition
  exact ⟨⟨source, step, composed, invariant⟩, ledger⟩

private theorem mixedHistory_values {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (history : MixedExecutionHistory sha hash blocks state) :
    AcceptedHistory state ∧ CheckedHistory.HistoryOf hash blocks state ∧ SourceMonetaryHistory state := by
  induction history with
  | @genesis profile block receipt state initialized =>
      exact ⟨.genesis profile block receipt state initialized, CheckedHistory.initialize_history initialized,
        GenesisOrigin.monetary (initializeGenesis_success_origin profile block receipt state initialized)⟩
  | @step blocks before raw receivedAt result _ observation ih =>
      obtain ⟨reachable, interpreted, monetary⟩ := ih
      obtain ⟨_, prepared, finalized⟩ := observation.source
      have step := (observation.poolComposition reachable).1.accepted
      have binding := step.binding
      have nextHistory := CheckedHistory.finalize_epoch_step raw (binding.1.symm ▸ interpreted) finalized
      exact ⟨.step _ _ _ _ _ _ reachable prepared (CheckedHistory.finalize_refines finalized),
        by simpa only [binding.1, binding.2.1] using nextHistory, step.monetary monetary⟩

/-- One observed execution cut supplies the monetary recurrence, interpreted
MMR with the installed roots, and the original-byte UTXO certificate. A seed
credit is not automatically covered by earlier losses. -/
theorem MixedExecutionHistory.poolHistory {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (history : MixedExecutionHistory sha hash blocks state) :
    AcceptedHistory state ∧ CheckedHistory.HistoryOf hash blocks state ∧ SourceMonetaryHistory state ∧
      CertifiedParent sha hash (blocks.map recordedBlock) state := by
  obtain ⟨reached, mmr, monetary⟩ := mixedHistory_values history
  exact ⟨reached, mmr, monetary, mixed_history_certified_parent history⟩

/-- Bind one ordinary contribution to its complete original DTO and events,
the exact checked ordinary fold cut, and the script context certified by the
same execution history. The context can originate earlier in this candidate. -/
theorem MixedStepObservation.poolContext {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {before : State} {raw : ByteArray}
    {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted} {tx : Transaction}
    {previous : List Output}
    (observation : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (ordinary : 0 < ordinal)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atVector : result.prepared.scriptContexts[ordinal]? = some previous) :
    (∃ view planned events, result.commitments.projection.view.transactions[ordinal]? = some view ∧
      planned.view = view ∧ MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx] ∧
      PoolStateEffects.SourcePoolEventReadback result.prepared events ∧
      events[ordinal]? = (PoolStateEffects.sourcePoolOccurrences ordinal [tx]).head?) ∧
    HistoryDerivedContext sha hash (blocks.map recordedBlock) before raw result.commitments.projection.block
      result.commitments.projection.view ordinal tx previous ∧
    SourceTransaction before.profile.consensus result.prepared.era (before.height + 1)
      result.commitments.projection.block.time tx ∧
    ∃ prior next flows fee, PoolEffects.SourceOrdinaryEffect before (before.height + 1)
      prior tx previous flows fee next ∧ (Zcash.Accounting.PoolEffects.Contributions.deltas flows).total = -fee := by
  obtain ⟨mixed, prepared, _⟩ := observation.source
  have projection := mixed.1.commitments.projection
  obtain ⟨view, wire, _, _, originalAt⟩ := originalBlock_of_mixedSource projection
  have retainedWire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩
      result.commitments.projection.view ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨plan, transactions, exactWire, _, _, assembled⟩ := projection
    have viewEq := congrArg MixedBlockProjection.Projection.view assembled
    exact viewEq ▸ exactWire
  have originalDecode := (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr wire
  have retainedDecode := (Zcash.Block.Supported.decodeExact_view_iff _ _).mpr retainedWire
  have sameView := Except.ok.inj (originalDecode.symm.trans retainedDecode)
  subst view
  have compiled := (observation.poolComposition history.poolHistory.1).1
  obtain ⟨selected, prior, next, _, _, flows, fee, _, _, _, _, _, _, _, context, _, _, _, effect, _⟩ :=
    compiled.composition.ordered.ordinaryAt ordinary atTx
  have samePrevious := Option.some.inj (context.symm.trans atVector)
  subst selected
  exact ⟨compiled.eventsAt atTx,
    prepared_certified_parent_context (mixed_history_certified_parent history) prepared atTx atVector
      (fun earlier _ candidate found => originalAt earlier candidate found),
    compiled.accepted.transactions tx (List.mem_of_getElem? atTx),
    prior, next, flows, fee, effect, effect.negative_fee⟩

end Zcash.Validation.Historical.UtxoProvenance

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Primitives
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedStepObservation)

theorem validateExact_success_poolComposition {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {receipts : Zcash.Validation.Historical.Prepared → List Receipt}
    (parent : AcceptedHistory before)
    (accepted : validateExact sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  cases prepared : prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt with
  | error error => simp [validateExact, prepared, bind, Except.bind] at accepted
  | ok scope =>
      have completed : finish hash sinsemilla pedersen scope (receipts scope.prepared) = .ok result := by
        simpa [validateExact, prepared, bind, Except.bind] using accepted
      exact (MixedStepObservation.pure prepared completed).poolComposition parent

/-- Staged completion at the exact raw endpoint has the same installed pool
composition under its original resource and primitive-truth hypotheses. -/
theorem staged_success_poolComposition {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
    {scope : Prepared} {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (blakeExchange : List Request → List Reply)
    (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Truthful hash requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful hash [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange) (job noteJob : Nat)
    (parent : AcceptedHistory before)
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after :=
  (MixedStepObservation.staged shaExchange blakeExchange shaTruth blakeTruth historyExchange historyTruth
    noteExchange noteTruth saplingExchange saplingTruth job noteJob planned count bound prepared accepted).poolComposition parent

end Zcash.Validation.Historical.MixedBlockValidation
