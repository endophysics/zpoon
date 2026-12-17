module

public import Zcash.Chain.Historical.SigopsSpec
public import Zcash.Chain.Historical.UtxoMixedProofs
public import Zcash.Validation.Historical.PoolEffectsProofs
public import Zcash.Validation.Historical.SigopsProofs

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Types
open Zcash.Pools.Transparent.Script
open MixedBlockValidation (Accepted finish finish_success_plans planNotes_success publishState)
open UtxoProvenance (MixedStepObservation MixedExecutionHistory)

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {state : State} {raw : ByteArray} {receivedAt : Nat} {accepted : Accepted} {plan : Plan}

/-- Covers both `finish` and the real staged `finishM` (under its primitive
transport hypotheses). No native count, native Script meaning, or faithful
DTO assumption. The invariant is needed for ordered input origin only. -/
theorem accepted_source (observed : MixedStepObservation sha hash state raw receivedAt accepted)
    (invariant : StateInvariant state) :
    ∃ plan, fromOriginal accepted.commitments.projection accepted.prepared = some plan ∧
      BlockSource sha hash state raw receivedAt accepted plan := by
  obtain ⟨mixed, prepared, _⟩ := observed.source
  obtain ⟨_, _, scope, receipts, _, finished⟩ := observed.noteCompletion
  obtain ⟨_, _, _, _, scopeEq, receiptEq, planned, _, _, _⟩ := finish_success_plans hash scope receipts accepted finished
  have check : agrees accepted.commitments.projection accepted.prepared accepted.receipts = true := by
    simpa only [Accepted.commitments, Accepted.prepared, scopeEq, receiptEq] using
      (planNotes_success planned).2.2.2.1
  unfold agrees at check
  cases made : fromOriginal accepted.commitments.projection accepted.prepared with
  | none => simp [made] at check
  | some plan =>
    have replies : Replies plan accepted.receipts := (checkReplies_iff _ _).mp (by simpa [made] using check)
    have consumed : accepted.completion.sigops = plan.total := by
      simpa only [Nat.zero_add, replies.sum] using (receipt_fold mixed.2.2.1).1
    have bound : plan.total ≤ maxBlockSigops := consumed ▸ mixed.2.2.2.2.1
    have projection := mixed.1.commitments.projection
    obtain ⟨view, wire, _, _, original⟩ := UtxoProvenance.originalBlock_of_mixedSource projection
    have exactView : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩
        accepted.commitments.projection.view ⟨raw, raw.size, raw.size⟩ := by
      obtain ⟨_, _, exactWire, _, _, assembled⟩ := projection
      unfold Accepted.commitments
      rw [assembled]
      exact exactWire
    have eq := (Zcash.Block.Supported.viewWireSpec_unique wire exactView).1
    subst view
    have inventory := build_inventory (show build accepted.commitments.projection.view.cursor.bytes
      accepted.commitments.projection.view.transactions accepted.prepared.scriptContexts = some plan from made)
    rw [exactView.1] at inventory
    exact ⟨plan, rfl, mixed, exactView,
      PoolEffects.prepareBlock_success_composition _ _ _ _ invariant prepared,
      original, inventory, replies, consumed, bound⟩

/-- Indexed readback of a real ordinary transaction. Its actual resolution
begins after the earlier transactions and advances after every erase. -/
theorem BlockSource.ordinary (source : BlockSource sha hash state raw receivedAt accepted plan)
    {ordinal : Nat} {tx : Transaction} (positive : 0 < ordinal)
    (selected : accepted.commitments.projection.block.transactions[ordinal]? = some tx) :
    ∃ view previous row before after total spentCoinbase,
      UtxoProvenance.OriginalTransaction sha hash raw accepted.commitments.projection.view ordinal view tx ∧
      accepted.prepared.scriptContexts[ordinal]? = some previous ∧ plan.transactions[ordinal]? = some row ∧
      TransactionSource raw ordinal view previous row ∧
      SourceResolvedInputs state.profile.consensus (state.height + 1) before tx.inputs after previous total spentCoinbase := by
  obtain ⟨view, original⟩ := source.original ordinal tx selected
  obtain ⟨previous, row, ctx, atRow, meaning⟩ := source.inventory.occurrence ordinal view original.indexed
  obtain ⟨actual, _, _, _, _, _, _, _, _, _, _, _, _, _, found, _, _, _, effect, _⟩ :=
    source.ordered.ordinaryAt positive selected
  have same := Option.some.inj (found.symm.trans ctx)
  subst actual
  obtain ⟨_, _, _, _, resolved, _⟩ := effect.evidence
  exact ⟨_, _, _, _, _, _, _, original, ctx, atRow, meaning, resolved⟩

/-- Use the table at this very input cut, not the parent or final candidate. -/
theorem resolved_at {consensus : Zcash.Network.Historical.Consensus} {height : Nat}
    {before after : UtxoTable} {inputs : List TxInput} {previous : List Output}
    {total : Int} {cb : Bool} (run : SourceResolvedInputs consensus height before inputs after previous total cb)
    {i : Nat} {input : TxInput} (found : inputs[i]? = some input) :
    ∃ coin, SourceInputOrigin ((inputs.take i).foldl (fun table txin => table.erase txin.point) before)
      input coin ∧ previous[i]? = some coin.output := by
  induction run generalizing i with
  | empty => simp at found
  | spend origin _ _ _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at found
              subst input
              exact ⟨_, origin, rfl⟩
    | succ i => exact ih found

/-- One successful interpreter receipt, with the exact occurrence's ordered
previous outputs. Its returned integer plays no role in the validity premise. -/
theorem BlockSource.script_valid (source : BlockSource sha hash state raw receivedAt accepted plan)
    (valid : ScriptValidity) (truth : ValidScriptReplies valid (nextNativeContext raw state
      accepted.commitments.projection.block accepted.prepared.era) accepted.receipts)
    {i : Nat} {row : TransactionCount} (atRow : plan.transactions[i]? = some row) :
    valid (nextNativeContext raw state accepted.commitments.projection.block accepted.prepared.era)
      row.index row.previous := by
  obtain ⟨header, tail, eq, _, _, rows⟩ := source.replies
  obtain ⟨r, mem, kind, index, previous, _⟩ := rows.receiptAt (List.mem_of_getElem? atRow)
  have member : r ∈ accepted.receipts := by rw [eq]; exact List.mem_cons_of_mem _ mem
  have ok := (receipt_fold source.mixed.2.2.1).2 r member
  simpa only [index, previous] using truth r member kind ok

/-- The very same genesis-derived execution supplies the invariant and each
creator, including earlier-in-block origins. No second ancestry/table premise. -/
theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}
    (history : MixedExecutionHistory sha hash blocks state)
    (observed : MixedStepObservation sha hash state raw receivedAt accepted) :
    ∃ plan, BlockSource sha hash state raw receivedAt accepted plan ∧
      ∀ i tx previous, accepted.commitments.projection.block.transactions[i]? = some tx →
        accepted.prepared.scriptContexts[i]? = some previous →
        UtxoProvenance.HistoryDerivedContext sha hash (blocks.map UtxoProvenance.recordedBlock)
          state raw accepted.commitments.projection.block accepted.commitments.projection.view i tx previous := by
  have parent := UtxoProvenance.mixed_history_certified_parent history
  obtain ⟨plan, _, source⟩ := accepted_source observed parent.invariant
  refine ⟨plan, source, ?_⟩
  intro i tx previous found context
  exact UtxoProvenance.prepared_certified_parent_context parent observed.source.2.1 found context
    (fun j _ earlier atEarlier => source.original j earlier atEarlier)

/-- In particular, contradictory replies cannot produce a state, regardless
of the values returned by the note-tree or MMR primitives. -/
theorem mismatch_retains {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    (hash : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (before : State) (mismatch : agrees scope.commitments.projection scope.prepared receipts = false) :
    publishState before (finish hash sinsemilla pedersen scope receipts) = before := by
  cases result : finish hash sinsemilla pedersen scope receipts with
  | error => rfl
  | ok success =>
    obtain ⟨_, _, _, _, _, _, planned, _, _, _⟩ := finish_success_plans hash scope receipts success result
    have := (planNotes_success planned).2.2.2.1
    simp [mismatch] at this

/-- No earlier error or commitment check can turn an over-limit plan into
an installed state. Replies need not be assumed truthful, or even successful. -/
theorem over_limit_retains {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    (hash : Blake2b256.Interpretation) (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (before : State) (made : fromOriginal scope.commitments.projection scope.prepared = some plan)
    (above : maxBlockSigops < plan.total) :
    publishState before (finish hash sinsemilla pedersen scope receipts) = before := by
  cases result : finish hash sinsemilla pedersen scope receipts with
  | error => rfl
  | ok success =>
    obtain ⟨_, _, _, _, _, _, planned, _, _, _⟩ := finish_success_plans hash scope receipts success result
    have replies : Replies plan receipts := (checkReplies_iff _ _).mp
      (by simpa [agrees, made] using (planNotes_success planned).2.2.2.1)
    obtain ⟨_, _, _, _, _, final⟩ := MixedBlockValidation.finish_success_steps hash scope receipts success result
    obtain ⟨completion, folded, installed⟩ := CheckedHistory.finalize_success_completion final
    have done := completeReceipts_success_source_completion _ _ _ _ _ folded
    rw [over_limit replies done above] at installed
    contradiction

/-- The publication cut is the only state passed to the next candidate. -/
theorem rejection_continues (before : State) (failure : MixedBlockValidation.Error)
    (next : State → Except MixedBlockValidation.Error Accepted) :
    next (publishState before (.error failure)) = next before := rfl

end Zcash.Validation.Historical.Sigops
