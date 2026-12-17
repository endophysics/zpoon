module

public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Primitives.Blake2b256.Proofs
public import Zcash.Chain.Historical.UtxoMixedProofs

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteBlake

open Zcash.Primitives
open Zcash.Primitives.Historical (Receipt)
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open MixedBlockValidation (Accepted Source)

/-- The selected executable hash refines the byte model for every input. -/
theorem hash_model : Blake2b256.hash = Blake2b256.Model.hash :=
  funext fun p => funext (Blake2b256.hash_eq_model p)

theorem exchange_truth (requests : List Blake2b256.Batch.Request) :
    Blake2b256.Batch.Truthful Blake2b256.Model.hash requests (exchange requests) :=
  Blake2b256.ideal_hash_truthful requests

theorem history_truth (call : HashCall) (request : Blake2b256.Batch.Request) (replies : List Blake2b256.Batch.Reply)
    (returned : historyExchange call request = .ok replies) :
    Blake2b256.Batch.Truthful Blake2b256.Model.hash [request] replies := by
  cases Except.ok.inj returned
  exact exchange_truth [request]

theorem history_success {α : Type} (job : Nat) (phase : HistoryStaged.Phase)
    {plan : Plan α} {value : α}
    (ok : HistoryStaged.run (m := Id) historyExchange job phase plan = .ok value) :
    Plan.eval Blake2b256.Model.hash plan = .ok value :=
  HistoryStaged.run_success_eval historyExchange history_truth job phase ok

/-- The existing per-message transport budget is strictly inside the RFC counter domain. -/
theorem budget_counter_domain (msg : ByteArray)
    (bound : msg.size ≤ Blake2b256.Batch.maxInputBytes) : msg.size < 2^128 := by
  unfold Blake2b256.Batch.maxInputBytes at bound
  omega

theorem budget_counter_exact (msg : ByteArray) (i : Nat)
    (bound : msg.size ≤ Blake2b256.Batch.maxInputBytes) :
    let n := min msg.size (128 * (i + 1))
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec).toNat = n :=
  Blake2b256.Exec.counter_exact msg i (budget_counter_domain msg bound)

theorem prepare_nu8 (sha : Sha256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (boundary : MixedBlockValidation.nu8Preflight state = true) :
    prepare sha state cursor receivedAt = .error (.prepare (.unsupported .nu8)) :=
  MixedBlockValidation.prepare_nu8 sha Blake2b256.hash state cursor receivedAt boundary

theorem prepareExactM_nu8 [Monad m]
    (shaExchange : List Sha256.Batch.Request → m (List Sha256.Batch.Reply))
    (job : Nat) (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (boundary : MixedBlockValidation.nu8Preflight state = true) :
    prepareExactM shaExchange job state cursor receivedAt = pure (.error (.prepare (.unsupported .nu8))) :=
  MixedBlockValidation.prepareExactM_nu8 shaExchange _ job state cursor receivedAt boundary

theorem publish_error (state : State) (error : MixedBlockValidation.Error) :
    MixedBlockValidation.publishState state (.error error) = state := rfl

theorem validateExact_source (sha : Sha256.Interpretation) (sinsemilla : Sinsemilla) (pedersen : Pedersen)
    (state : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha sinsemilla pedersen state cursor receivedAt receipts = .ok result) :
    Source sha Blake2b256.Model.hash state cursor receivedAt result := by
  rw [← hash_model]
  exact MixedBlockValidation.validateExact_success_source sha Blake2b256.hash state cursor receivedAt receipts result accepted

/-- Concrete execution observations retain source planning and the existing operational bounds.
SHA and note-tree exchanges remain interpreted assumptions; neither BLAKE channel is supplied by the caller. -/
inductive Step (sha : Sha256.Interpretation) (before : State) (raw : ByteArray)
    (receivedAt : Nat) (result : Accepted) : Prop where
  | pure {sinsemilla : Sinsemilla} {pedersen : Pedersen} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} :
      prepare sha before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      finish sinsemilla pedersen scope receipts = .ok result → Step sha before raw receivedAt result
  | staged {sinsemilla : Sinsemilla} {pedersen : Pedersen} {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
      {plan : MixedBlockProjection.Plan}
      (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
      (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
      (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
      (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
      (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
      (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange) (job noteJob : Nat) :
      MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan →
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () →
      MixedBlockCommitments.Staged.ResourceBound plan →
      prepareExactM (m := Id) shaExchange job before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope →
      finishM (m := Id) noteExchange saplingExchange job noteJob scope receipts = .ok result →
      Step sha before raw receivedAt result

theorem validateExactM_step (sha : Sha256.Interpretation)
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
    {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (before : State) (raw : ByteArray) {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExactM (m := Id) shaExchange noteExchange saplingExchange job noteJob
      before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    Step sha before raw receivedAt result := by
  cases prepared : prepareExactM (m := Id) shaExchange job before ⟨raw, 0, raw.size⟩ receivedAt with
  | error error => simp [validateExactM, prepared, bind, pure] at accepted
  | ok scope =>
      have finished : finishM (m := Id) noteExchange saplingExchange job noteJob scope
          (receipts scope.prepared) = .ok result := by
        simpa [validateExactM, prepared, bind, pure] using accepted
      exact .staged shaExchange shaTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob
        planned count bound prepared finished

theorem Step.mixed {sha before raw receivedAt result} (step : Step sha before raw receivedAt result) :
    UtxoProvenance.MixedStepObservation sha Blake2b256.Model.hash before raw receivedAt result := by
  cases step with
  | pure prepared finished =>
      apply UtxoProvenance.MixedStepObservation.pure
      · simpa only [prepare, hash_model] using prepared
      · simpa only [finish, hash_model] using finished
  | staged shaExchange shaTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob planned count bound prepared finished =>
      exact .staged shaExchange exchange shaTruth exchange_truth historyExchange history_truth
        noteExchange noteTruth saplingExchange saplingTruth job noteJob planned count bound prepared finished

theorem Step.source {sha before raw receivedAt result} (step : Step sha before raw receivedAt result) :
    Source sha Blake2b256.Model.hash before ⟨raw, 0, raw.size⟩ receivedAt result ∧
      prepareBlock before result.commitments.projection.block receivedAt = .ok result.prepared ∧
      CheckedHistory.finalize Blake2b256.Model.hash result.prepared result.receipts = .ok result.after :=
  step.mixed.source

/-- Successful staged preparation and completion reproduce the same pure
adapter result, without identifying transport failures with pure failures. -/
theorem staged_success_pure (sha : Sha256.Interpretation)
    (shaExchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (shaTruth : ∀ requests, Sha256.Batch.Truthful sha requests (shaExchange requests))
    {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) noteExchange saplingExchange job noteJob scope receipts = .ok result) :
    prepare sha state cursor receivedAt = .ok scope ∧ finish sinsemilla pedersen scope receipts = .ok result := by
  have truthHash : ∀ requests, Blake2b256.Batch.Truthful Blake2b256.hash requests (exchange requests) := by
    simpa only [hash_model] using exchange_truth
  have historyHash : ∀ call request replies, historyExchange call request = .ok replies →
      Blake2b256.Batch.Truthful Blake2b256.hash [request] replies := by
    simpa only [hash_model] using history_truth
  have completed := MixedBlockValidation.finishM_success_truthful Blake2b256.hash exchange truthHash
    historyExchange historyHash noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result accepted
  have boundary : MixedBlockValidation.nu8Preflight state = false := by
    cases h : MixedBlockValidation.nu8Preflight state <;>
      simp [prepareExactM, MixedBlockValidation.prepareExactM, h] at prepared ⊢
  change MixedBlockValidation.prepareExactM (m := Id) shaExchange exchange job state cursor receivedAt = .ok scope at prepared
  cases decoded : MixedBlockCommitments.Staged.decodeExactM (m := Id) shaExchange exchange job cursor with
  | error error =>
      simp [MixedBlockValidation.prepareExactM, boundary, decoded] at prepared
  | ok commitments =>
      have pureDecoded := (MixedBlockCommitments.Staged.decodeExactM_truthful sha Blake2b256.hash
        shaExchange exchange job planned count bound shaTruth truthHash commitments).mp decoded
      have scopeResult : MixedBlockValidation.prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [MixedBlockValidation.prepareExactM, boundary, decoded, bind, pure] using prepared
      constructor
      · simpa [prepare, MixedBlockValidation.prepare, boundary, pureDecoded, bind, pure, Except.bind, Except.mapError] using scopeResult
      · exact completed

/-- The actual installed Sapling state is the checked tree-plan result. -/
theorem Step.saplingTree {sha before raw receivedAt result} (step : Step sha before raw receivedAt result) :
    ∃ pedersen : Pedersen,
      Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
        (SaplingTreeValidation.plan result.prepared result.commitments.projection) = .ok result.completion.sapling := by
  obtain ⟨_, pedersen, scope, receipts, _, finished⟩ := step.mixed.noteCompletion
  obtain ⟨_, _, _, _, sameScope, _, _, _, _, _, _, tree⟩ :=
    MixedBlockValidation.finish_success_plans _ scope receipts result finished
  exact ⟨pedersen, by simpa only [MixedBlockValidation.Accepted.prepared,
    MixedBlockValidation.Accepted.commitments, sameScope] using tree⟩

theorem Step.checked {sha before raw receivedAt result} (step : Step sha before raw receivedAt result) :
    SaplingAuthorization.check Blake2b256.Model.hash result.commitments.projection result.receipts = .ok () ∧
    ScriptExecution.check Blake2b256.Model.hash result.commitments.projection result.prepared result.receipts = .ok () ∧
    MixedBlockValidation.HeaderSource Blake2b256.Model.hash result.checked := by
  obtain ⟨_, _, scope, receipts, _, finished⟩ := step.mixed.noteCompletion
  exact ⟨MixedBlockValidation.finish_sapling finished, MixedBlockValidation.finish_scripts finished,
    MixedBlockValidation.checkHeader_success_source _ _ _
      (MixedBlockValidation.finish_success_steps _ scope receipts result finished).1⟩

theorem publish_success (state : State) (result : Accepted) :
    MixedBlockValidation.publishState state (.ok result : Except MixedBlockValidation.Error Accepted) = result.after := rfl

end Zcash.Validation.Historical.ConcreteBlake
