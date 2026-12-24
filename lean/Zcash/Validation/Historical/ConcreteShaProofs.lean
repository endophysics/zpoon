module

public import Zcash.Validation.Historical.ConcreteShaExec
public import Zcash.Primitives.Sha256.Batch.Concrete
public import Zcash.Validation.Historical.ConcreteBlakeProofs
public import Zcash.Validation.Historical.ScriptShaProofs
public import Zcash.Validation.Historical.ScriptExecutionProofs

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteSha

open Zcash.Primitives
open Zcash.Primitives.Historical (Receipt)
open Zcash.Upgrades.Historical (branchId)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open MixedBlockValidation (Accepted Source)
open MixedBlockCommitments.Staged (ResourceBound rawBytes headerBytes legacyInputs)

/-- The guarded original fingerprint, header and pre-V5 source intervals
fit FIPS independently of the size of the enclosing backing buffer. -/
theorem standard_inputs {plan : MixedBlockProjection.Plan} (bound : ResourceBound plan) :
    Sha256.Standard (rawBytes plan) ∧ Sha256.Standard (headerBytes plan) ∧
    ∀ item ∈ legacyInputs 0 plan.transactions, Sha256.Standard item.2 := by
  refine ⟨Sha256.Batch.standard_input (Nat.le_trans bound.1 (by decide)),
    Sha256.Batch.standard_input bound.2.1, ?_⟩
  exact fun item member => Sha256.Batch.standard_input (bound.2.2.1 item member)

/-- Association and source binding, not a premise that all native receipt
results are valid. The SHA, BLAKE and recovery guards are part of execution. -/
structure Installed (before : State) (raw : ByteArray) (receivedAt : Nat) (result : Accepted) : Prop where
  step : ConcreteBlake.Step Sha256.Model.hash before raw receivedAt result
  recovery : MixedBlockValidation.checkConcreteRecovery result.checked.scope result.receipts = .ok ()
  script : ScriptSha.check result.receipts = true

private theorem mapped_ok {r : Except MixedBlockValidation.Error Accepted} {result : Accepted} :
    r.mapError Error.validation = .ok result ↔ r = .ok result := by
  cases r <;> simp [Except.mapError]

theorem validateExact_installed {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {receipts : Prepared → List Receipt} {result : Accepted}
    (ok : validateExact sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    Installed before raw receivedAt result := by
  cases prepared : ConcreteBlake.prepare Sha256.hash before ⟨raw, 0, raw.size⟩ receivedAt with
  | error e => simp [validateExact, prepared] at ok
  | ok scope =>
    let rows := receipts scope.prepared
    have check : ScriptSha.check rows = true := by
      cases h : ScriptSha.check rows with
      | true => rfl
      | false =>
        unfold rows at h
        simp [validateExact, prepared, h] at ok
    have finish : MixedBlockValidation.finishConcreteRecovery Blake2b256.hash sinsemilla pedersen scope rows = .ok result := by
      unfold rows at check ⊢
      simpa [validateExact, prepared, check, mapped_ok] using ok
    cases recovery : MixedBlockValidation.checkConcreteRecovery scope rows with
    | error e => simp [MixedBlockValidation.finishConcreteRecovery, recovery, bind, Except.bind] at finish
    | ok u =>
      cases u
      have done : MixedBlockValidation.finish Blake2b256.hash sinsemilla pedersen scope rows = .ok result := by
        simpa [MixedBlockValidation.finishConcreteRecovery, recovery, bind, Except.bind] using finish
      have h := MixedBlockValidation.finish_success_steps _ _ _ _ done
      rw [show Sha256.hash = Sha256.Model.hash from funext Sha256.hash_eq_model] at prepared
      exact ⟨.pure prepared done, by rw [h.2.1, h.2.2.1]; exact recovery, by rw [h.2.2.1]; exact check⟩

theorem Installed.source {before raw receivedAt result} (ok : Installed before raw receivedAt result) :
    Source Sha256.Model.hash Blake2b256.Model.hash before ⟨raw, 0, raw.size⟩ receivedAt result ∧
      prepareBlock before result.commitments.projection.block receivedAt = .ok result.prepared ∧
      CheckedHistory.finalize Blake2b256.Model.hash result.prepared result.receipts = .ok result.after :=
  ok.step.source

theorem validateExact_source {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {receipts : Prepared → List Receipt} {result : Accepted}
    (ok : validateExact sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    Source Sha256.Model.hash Blake2b256.Model.hash before ⟨raw, 0, raw.size⟩ receivedAt result ∧
      prepareBlock before result.commitments.projection.block receivedAt = .ok result.prepared ∧
      CheckedHistory.finalize Blake2b256.Model.hash result.prepared result.receipts = .ok result.after :=
  (validateExact_installed ok).source

/-- Neither the SHA transport nor a universal Script oracle is a premise.
The residual interpretation covers only the calls still sent to providers. -/
theorem Installed.input_source {before raw receivedAt result} (ok : Installed before raw receivedAt result)
    {p : ScriptSha.Residual} (residual : ScriptSha.Truthful p result.receipts)
    {r : Receipt} {tx : ScriptDigest.TxView} {i : Nat} {wire : Zcash.Transaction.Transparent.Wire.InputView}
    (member : r ∈ result.receipts) (choice : ScriptExecution.selected result.commitments.projection result.prepared r.job = some tx)
    (ordinary : 0 < r.job.txIndex) (original : tx.Wire) (found : tx.supported.inputs[i]? = some wire) :
    ∃ t coin events signing, r.scriptExecution = some t ∧ t.job = r.job ∧
      t.version = ScriptExecution.version tx ∧ t.branch = tx.branch ∧ tx.branch = branchId result.prepared.era ∧
      ScriptExecution.admitted result.prepared tx = true ∧ t.inputs[i]? = some ⟨i,events,signing⟩ ∧
      ScriptExecution.InputSource Blake2b256.Model.hash (ScriptSha.primitives p) tx r.job.previousOutputs i wire coin events :=
  ScriptExecution.input_source ok.step.checked.2.1 (ScriptSha.truthful ok.script residual) member choice ordinary original found

/-- Closing the observational channel cannot change the local SHA replies.
Successful checked execution reproduces the pure installation, not merely a tip hash. -/
theorem validateExactM_installed {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (job noteJob : Nat) (before : State) (raw : ByteArray) {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : ResourceBound plan) (receivedAt : Nat) (receipts : Prepared → List Receipt) (result : Accepted)
    (ok : validateExactM (m := Id) note sapling job noteJob before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result) :
    validateExact sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts = .ok result ∧
    Installed before raw receivedAt result := by
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨raw, 0, raw.size⟩
  change (match ConcreteBlake.prepareExactM (m := Id) Sha256.Batch.localExchange job before cursor receivedAt with
    | .error e => Except.error (.validation e : Error)
    | .ok scope => finishObservedM (m := Id) ConcreteBlake.exchange ConcreteBlake.historyExchange
        note sapling job noteJob scope (receipts scope.prepared)) = .ok result at ok
  cases prepared : ConcreteBlake.prepareExactM (m := Id) Sha256.Batch.localExchange job before cursor receivedAt with
  | error e => simp [prepared] at ok
  | ok scope =>
    let rows := receipts scope.prepared
    have h : finishObservedM (m := Id) ConcreteBlake.exchange ConcreteBlake.historyExchange note sapling
        job noteJob scope rows = .ok result := by simpa only [prepared] using ok
    cases check : ScriptSha.check rows with
    | false => simp [finishObservedM, check, pure] at h
    | true =>
      cases recovery : MixedBlockValidation.checkConcreteRecovery scope rows with
      | error e => simp [finishObservedM, check, MixedBlockValidation.finishMConcreteRecovery, recovery, bind, pure, Except.mapError] at h
      | ok u =>
        cases u
        have done : ConcreteBlake.finishM (m := Id) note sapling job noteJob scope rows = .ok result := by
          apply mapped_ok.mp
          simpa [finishObservedM, check, MixedBlockValidation.finishMConcreteRecovery, recovery,
            ConcreteBlake.finishM, bind, pure] using h
        obtain ⟨start, finish⟩ := ConcreteBlake.staged_success_pure _ _ Sha256.Batch.localExchange_truth
          note noteTruth sapling saplingTruth job noteJob before planned count bound receivedAt scope rows result prepared done
        rw [← show Sha256.hash = Sha256.Model.hash from funext Sha256.hash_eq_model] at start
        have pureOk : validateExact sinsemilla pedersen before cursor receivedAt receipts = .ok result := by
          unfold ConcreteBlake.finish at finish
          unfold rows at check recovery finish
          simp [validateExact, cursor, start, check, MixedBlockValidation.finishConcreteRecovery,
            recovery, bind, Except.bind, finish, Except.mapError]
        exact ⟨pureOk, validateExact_installed pureOk⟩

end Zcash.Validation.Historical.ConcreteSha
