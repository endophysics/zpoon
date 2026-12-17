module

public import Zcash.Chain.Historical.UtxoBytesProofs
public import Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives
open Zcash.Primitives.Historical (Block Receipt)
open Zcash.Network.Historical (Profile)
open Zcash.Commitments.History (HashCall)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Chain.Historical (AcceptedHistory)
open Zcash.Types (OutPoint)
open MixedBlockValidation (finish_success_source prepare_success_source prepare_success_preparation
  finish_success_steps staged_success_source staged_success_preparation finishM_success_truthful Accepted)

/-- A successful pair of mixed stages on a full original block buffer. The
staged form retains the landed refinement's resource domain and primitive
truthfulness conditions. Neither form asserts the native meaning of receipts. -/
inductive MixedStepObservation (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (before : State) (raw : ByteArray) (receivedAt : Nat) (result : MixedBlockValidation.Accepted) : Prop where
  | pure {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} :
      MixedBlockValidation.prepare sha hash before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result →
      MixedStepObservation sha hash before raw receivedAt result
  | staged {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {scope : MixedBlockValidation.Prepared}
      {receipts : List Receipt} {plan : MixedBlockProjection.Plan}
      (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
      (blakeExchange : List Request → List Reply)
      (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
      (blakeTruth : ∀ requests, Truthful hash requests (blakeExchange requests))
      (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
      (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
        Truthful hash [request] replies)
      (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
      (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
      (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
      (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange) (job noteJob : Nat) :
      MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan →
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () →
      MixedBlockCommitments.Staged.ResourceBound plan →
      MixedBlockValidation.prepareExactM (m := Id) shaExchange blakeExchange job before
        ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      MixedBlockValidation.finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob
        scope receipts = .ok result →
      MixedStepObservation sha hash before raw receivedAt result

/-- Both observations refine the same mixed source and the actual ordinary
preparation and checked finalizer, on the DTO and receipts carried by `result`. -/
theorem MixedStepObservation.source {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) :
    MixedBlockValidation.Source sha hash before ⟨raw, 0, raw.size⟩ receivedAt result ∧
      prepareBlock before result.commitments.projection.block receivedAt = .ok result.prepared ∧
      CheckedHistory.finalize hash result.prepared result.receipts = .ok result.after := by
  cases observed with
  | pure prepared finished =>
      have source := finish_success_source sha hash before _ receivedAt _ _ result
        (prepare_success_source sha hash before _ receivedAt _ prepared) finished
      have ordinary := prepare_success_preparation sha hash before _ receivedAt _ prepared
      obtain ⟨_, scope, receipts, _, _, finalized⟩ := finish_success_steps hash _ _ result finished
      exact ⟨source, by simpa only [Accepted.commitments, Accepted.prepared, scope] using ordinary,
        by simpa only [Accepted.prepared, scope, receipts] using finalized⟩
  | staged shaExchange blakeExchange shaTruth blakeTruth historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob
      planned count bound prepared finished =>
      have source := staged_success_source sha hash shaExchange blakeExchange shaTruth blakeTruth
        historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob before planned count bound
        receivedAt _ _ result prepared finished
      have ordinary := staged_success_preparation sha hash shaExchange blakeExchange shaTruth blakeTruth
        historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob before planned count bound
        receivedAt _ _ result prepared finished
      have direct := finishM_success_truthful hash blakeExchange blakeTruth historyExchange historyTruth
        noteExchange noteTruth saplingExchange saplingTruth job noteJob _ _ result finished
      obtain ⟨_, scope, receipts, _, _, finalized⟩ := finish_success_steps hash _ _ result direct
      exact ⟨source, ordinary, by simpa only [Accepted.prepared, scope, receipts] using finalized⟩

/-- Recover the exact source-bound scope and pure completion under the
Sinsemilla and Pedersen interpretations of this step, including for a truthful staged run. -/
theorem MixedStepObservation.noteCompletion {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) :
    ∃ (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt),
      MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ receivedAt scope ∧
      MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
  obtain ⟨sinsemilla, pedersen, scope, receipts, finished⟩ :
      ∃ (sinsemilla : Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt),
        MixedBlockValidation.finish hash sinsemilla pedersen scope receipts = .ok result := by
    cases observed with
    | pure _ finished => exact ⟨_, _, _, _, finished⟩
    | staged _ blakeExchange _ blakeTruth historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob
        _ _ _ _ finished =>
        exact ⟨_, _, _, _, finishM_success_truthful hash blakeExchange blakeTruth historyExchange historyTruth
          noteExchange noteTruth saplingExchange saplingTruth job noteJob _ _ result finished⟩
  have binding := (finish_success_steps hash scope receipts result finished).2.1
  exact ⟨sinsemilla, pedersen, scope, receipts, by simpa only [binding] using observed.source.1.1, finished⟩

/-- Genesis initialization followed by the actual mixed steps, each appended
at its installed height with its original buffer, projected DTO and post-state
pool roots. This observes installation, not native authorization. -/
inductive MixedExecutionHistory (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) :
    List CheckedHistory.AcceptedOccurrence → State → Prop where
  | genesis {profile : Profile} {block : Block} {receipt : Receipt} {state : State} :
      initializeGenesis profile block receipt = .ok state → MixedExecutionHistory sha hash [] state
  | step {blocks : List CheckedHistory.AcceptedOccurrence} {before : State} {raw : ByteArray}
      {receivedAt : Nat} {result : MixedBlockValidation.Accepted} :
      MixedExecutionHistory sha hash blocks before →
      MixedStepObservation sha hash before raw receivedAt result →
      MixedExecutionHistory sha hash (blocks ++ [⟨raw, result.commitments.projection.block,
        before.height + 1, CheckedHistory.PoolRoots.ofState result.after⟩]) result.after

private theorem mixed_history_refines {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : MixedExecutionHistory sha hash blocks state) :
    AcceptedHistory state ∧ CertifiedParent sha hash (blocks.map recordedBlock) state := by
  induction observed with
  | @genesis profile block receipt state initialized =>
      exact ⟨.genesis profile block receipt state initialized,
        .genesis (initializeGenesis_success_origin profile block receipt state initialized),
        by simp [CertifiedBlocks], initializeGenesis_stateInvariant profile block receipt state initialized⟩
  | @step blocks before raw receivedAt result _ observation ih =>
      obtain ⟨reachable, projected, certified, _⟩ := ih
      obtain ⟨mixed, prepared, finished⟩ := observation.source
      obtain ⟨source, invariant⟩ := CheckedHistory.finalize_prepared_step reachable prepared finished
      refine ⟨.step _ _ _ _ _ _ reachable prepared (CheckedHistory.finalize_refines finished),
        ⟨?_, ?_, invariant⟩⟩
      · simpa [List.map_append, recordedBlock] using ProjectedHistory.step raw projected source
      · intro index occurrence found
        simp only [List.map_append, List.map_singleton] at found
        by_cases earlier : index < (blocks.map recordedBlock).length
        · rw [List.getElem?_append_left earlier] at found
          exact certified index occurrence found
        · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at found
          split at found
          · cases found
            exact originalBlock_of_mixedSource mixed.1.commitments.projection
          · contradiction

/-- The same mixed execution supplies the projected history, original block
certificates for every recorded occurrence, and the invariant of the installed
state. There is no opaque parser or native history-append premise. -/
theorem mixed_history_certified_parent {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : MixedExecutionHistory sha hash blocks state) :
    CertifiedParent sha hash (blocks.map recordedBlock) state :=
  (mixed_history_refines observed).2

/-- Exact lookup at the installed cut, with byte-bound original creators for
precisely its live outputs. The observation itself supplies the certificates. -/
theorem mixed_original_inventory {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : MixedExecutionHistory sha hash blocks state) :
    ∃ events, HistoryTrace state.profile.consensus (blocks.map recordedBlock) events ∧
      Inventory events state.utxos ∧ ∀ (key : OutPoint) (coin : Utxo),
        state.utxos[key]? = some coin ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          origin.coin = coin ∧ OriginalRecordedCreator sha hash (blocks.map recordedBlock) state origin :=
  (mixed_history_certified_parent observed).original_inventory

end Zcash.Validation.Historical.UtxoProvenance
