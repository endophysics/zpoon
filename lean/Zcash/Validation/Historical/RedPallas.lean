module

public import Zcash.Validation.Historical.RedPallas.Coverage
import all Zcash.Validation.Historical.Pallas.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Primitives.Historical Zcash.Pools.Orchard.Statement
open Zcash.Accounting.PoolEffects Zcash.Upgrades.Historical
open Zcash.Primitives.Blake2b256 renaming hash → h256
open Zcash.Validation.Historical.ActionAuthorization Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Commitments.History (HashCall)
open Zcash.Primitives.Blake2b256.Batch (Request Reply)
open MixedBlockValidation (Accepted)

/-- The gate on the exact prepared scope and receipts consumed by the ordinary
mixed finisher. This is obtained from execution, not supplied by the provider. -/
structure Installed (before : State) (raw : ByteArray) (receivedAt : Nat) (reports : Attachments)
    (result : Accepted) : Prop where
  step : MixedStepObservation Zcash.Primitives.Sha256.hash h256 before raw receivedAt result
  authorized : (inspect result.checked.scope result.receipts reports).verdict = .ok ()

variable {before : State} {raw : ByteArray} {receivedAt : Nat} {reports : Attachments} {result : Accepted}

private theorem installed {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    {scope : MixedBlockValidation.Prepared} {rows : List Receipt}
    (step : MixedStepObservation Zcash.Primitives.Sha256.hash h256 before raw receivedAt result)
    (finished : MixedBlockValidation.finish h256 sinsemilla pedersen scope rows = .ok result)
    (checked : (inspect scope rows reports).verdict = .ok ()) : Installed before raw receivedAt reports result := by
  obtain ⟨_, same, receipts, _⟩ := MixedBlockValidation.finish_success_steps _ _ _ _ finished
  exact ⟨step, by rw [same, receipts]; exact checked⟩

private theorem map_ok {value : Except MixedBlockValidation.Error Accepted} :
    value.mapError Error.validation = .ok result ↔ value = .ok result := by
  cases value <;> simp [Except.mapError]

theorem validateExact_installed {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    {receipts : Prepared → List Receipt}
    (ok : validateExact sinsemilla pedersen before ⟨raw, 0, raw.size⟩ receivedAt receipts reports = .ok result) :
    Installed before raw receivedAt reports result := by
  cases prepared : MixedBlockValidation.prepare Zcash.Primitives.Sha256.hash h256 before
      ⟨raw, 0, raw.size⟩ receivedAt with
  | error e => simp [validateExact, prepared, Except.mapError, bind, Except.bind] at ok
  | ok scope =>
    have done : finish sinsemilla pedersen scope (receipts scope.prepared) reports = .ok result := by
      simpa [validateExact, prepared, Except.mapError, bind, Except.bind] using ok
    cases checked : (inspect scope (receipts scope.prepared) reports).verdict with
    | error e => simp [finish, checked, bind, Except.bind] at done
    | ok u =>
      have success : MixedBlockValidation.finish h256 sinsemilla pedersen scope (receipts scope.prepared) = .ok result := by
        simpa [finish, checked, bind, Except.bind, map_ok] using done
      exact installed (.pure prepared success) success checked

/-- The runtime performs the gate and the existing finisher in two steps,
with a transport boundary in between. Under the same exchange interpretation
these are precisely the two successful observations of `finishM`. -/
theorem finishM_of_steps
    (blake : List Request → List Reply)
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (checked : (inspect scope rows reports).verdict = .ok ())
    (finished : MixedBlockValidation.finishM (m := Id) blake history note sapling job noteJob
      scope rows = .ok result) :
    finishM (m := Id) blake history note sapling job noteJob scope rows reports = .ok result := by
  simp [finishM, checked, finished, bind, pure, Except.mapError]

/-- Staged success retains the original structural and resource domain.
Only the existing hash and tree transports require truthful interpretation. -/
theorem validateExactM_installed {sinsemilla : Sinsemilla} {pedersen : Pedersen}
    (sha : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blake : List Request → List Reply)
    (shaTruth : ∀ reqs, Zcash.Primitives.Sha256.Batch.Truthful Zcash.Primitives.Sha256.hash reqs (sha reqs))
    (blakeTruth : ∀ reqs, Zcash.Primitives.Blake2b256.Batch.Truthful h256 reqs (blake reqs))
    (history : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, history call request = .ok replies →
      Zcash.Primitives.Blake2b256.Batch.Truthful h256 [request] replies)
    (note : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla note)
    (sapling : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen sapling)
    (job noteJob : Nat) {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receipts : Prepared → List Receipt)
    (ok : validateExactM (m := Id) sha blake history note sapling job noteJob before
      ⟨raw, 0, raw.size⟩ receivedAt receipts reports = .ok result) : Installed before raw receivedAt reports result := by
  cases prepared : MixedBlockValidation.prepareExactM (m := Id) sha blake job before
      ⟨raw, 0, raw.size⟩ receivedAt with
  | error e => simp [validateExactM, prepared, bind, pure] at ok
  | ok scope =>
    have done : finishM (m := Id) blake history note sapling job noteJob scope (receipts scope.prepared) reports = .ok result := by
      simpa [validateExactM, prepared, bind, pure] using ok
    cases checked : (inspect scope (receipts scope.prepared) reports).verdict with
    | error e => simp [finishM, checked, pure] at done
    | ok u =>
      have success : MixedBlockValidation.finishM (m := Id) blake history note sapling job noteJob
          scope (receipts scope.prepared) = .ok result := by
        unfold finishM at done
        rw [checked] at done
        exact map_ok.mp done
      exact installed (.staged sha blake shaTruth blakeTruth history historyTruth note noteTruth sapling saplingTruth
        job noteJob planned count bound prepared success)
        (MixedBlockValidation.finishM_success_truthful h256 blake blakeTruth history historyTruth note noteTruth
          sapling saplingTruth job noteJob _ _ _ success) checked

theorem Installed.inventory (ok : Installed before raw receivedAt reports result) (parent : AcceptedHistory before) :
    (inspect result.checked.scope result.receipts reports).items.map Item.job =
      sourceVerifyJobs result.prepared.before result.prepared.block result.prepared.scriptContexts 0
        result.prepared.block.transactions :=
  RedPallas.inventory ok.authorized (ok.step.poolComposition parent).1.accepted.binding.2.2.2

/-- Local evidence for one present bundle, before any interpretation of the
provider's proof result. This includes the original per-Action nonidentity rule. -/
structure Authorized (reports : Attachments) (result : Accepted) (raw : ByteArray)
    (source : Occurrence) (plan : Plan) : Prop where
  original : source.Original result.prepared result.commitments.projection raw
  paired : ∃ (i : Nat) (receipt : Receipt), result.prepared.jobs[i]? = some source.job ∧ result.receipts[i]? = some receipt ∧
    SourceReceiptShape result.prepared source.job receipt ∧ receipt.ok = true ∧
    reports[i]? = some (some (Pallas.readback source plan))
  constructed : ∃ checked, buildPlan Zcash.Primitives.Pallas.group Pallas.decoder h256 source = .ok checked ∧
    checked.val = plan
  inputs : SourcePlan Zcash.Primitives.Pallas.group h256 source plan
  checked : verifyInputs (Pallas.readback source plan) = .ok ()

/-- For *each* present pool and transaction index. No assumption of SDK
signature validity, aggregate-proof truth or extraction is used. -/
theorem Installed.localAuthorization (ok : Installed before raw receivedAt reports result)
    (parent : AcceptedHistory before) {ordinal : Nat} {tx : Transaction} {pool : Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : Occurrence) (plan : Plan), source.pool = pool ∧ source.job.txIndex = ordinal ∧
      bundle.valueBalance = source.tail.balance ∧ source.transaction.span.Within result.commitments.projection.view.span ∧
      Authorized reports result raw source plan := by
  obtain ⟨source, receipt, original, same, index, balance, within, paired, shape⟩ :=
    ok.step.actionAuthorizationOwner parent atTx present
  obtain ⟨i, position⟩ := List.mem_iff_getElem?.mp paired
  obtain ⟨hj, hr⟩ := List.getElem?_zip_eq_some.mp position
  obtain ⟨p, report, valid, nativeOk⟩ := checkedAt ok.authorized original hj hr
  exact ⟨source, p.checked.val, same, index, balance, within, original,
    ⟨i, receipt, hj, hr, shape, nativeOk, report⟩, ⟨p.checked, p.built, rfl⟩,
    buildPlan_sound original.wire p.built, valid⟩

/-- Independent equations on the original octets, not predicates on an SDK
success bit. The binding signature follows even when there are no enabled
economic spends. -/
theorem Authorized.signatures {source : Occurrence} {plan : Plan}
    (authorization : Authorized reports result raw source plan) :
    source.transaction.CommonMessage h256 source.job.previousOutputs plan.message ∧
    (∀ (i : Nat) (action : ActionView), source.component.actions[i]? = some action →
      ∃ (span : Zcash.Encoding.Fields.Span) (key : Point), source.tail.actionSigs[i]? = some span ∧
        Point.Decodes action.rk key ∧ key ≠ .identity ∧ SignatureSpan raw source.tail.span span ∧
        Zcash.Primitives.RedPallas.Valid .spendAuth action.rk.toWireBytes plan.message.val (span.extract raw)) ∧
    plan.bindingKey = Zcash.Primitives.Pallas.bindingKey plan.commitments source.tail.balance ∧
    SignatureSpan raw source.tail.span source.tail.bindingSig ∧
    Zcash.Primitives.RedPallas.Valid .binding plan.bindingKey.representation.toWireBytes plan.message.val
      (source.tail.bindingSig.extract raw) := by
  have original := authorization.original
  rw [← original.bytes]
  refine ⟨authorization.inputs.message, ?_, bindingKeySigned authorization.inputs,
    bindingSpan original.wire original.selected.region original.selected.tail, binding authorization.checked⟩
  intro i action selected
  obtain ⟨span, key, atSpan, canonical, nonidentity, valid⟩ := spendAt authorization.inputs authorization.checked selected
  exact ⟨span, key, atSpan, canonical, nonidentity,
    spendSpan original.wire original.selected.region original.selected.tail atSpan, valid⟩

/-- Only truth of the aggregate call on this exact provider row remains.
The report and the compact receipt are paired by physical position, not by
searching for an equal key or an equal transaction. -/
def AggregateMeaning (proof : Aggregate) (reports : Attachments) (result : Accepted) : Prop :=
  ∀ (i : Nat) (job : Job) (r : Receipt) (inputs : Pallas.SdkInputs),
    result.prepared.jobs[i]? = some job → result.receipts[i]? = some r →
    SourceReceiptShape result.prepared job r → r.ok = true → reports[i]? = some (some inputs) →
    proof inputs.revision inputs.instances inputs.proof

theorem Authorized.acceptedUse {source : Occurrence} {plan : Plan} {proof : Aggregate}
    (authorized : Authorized reports result raw source plan) (aggregate : AggregateMeaning proof reports result) :
    AcceptedUse Zcash.Primitives.Pallas.group Pallas.decoder h256 (algorithms proof) source
      result.prepared result.commitments.projection raw result.receipts plan := by
  obtain ⟨i, receipt, hj, hr, shape, nativeOk, reported⟩ := authorized.paired
  exact ⟨authorized.original, ⟨receipt, List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hr⟩), shape⟩,
    authorized.constructed, authorized.inputs, verified authorized.checked (aggregate i _ _ _ hj hr shape nativeOk reported)⟩

/-- As for the historical Pallas route, the balance result needs the
revision-qualified extraction and commitment-security premises. Deterministic
verification does not discharge those assumptions. -/
theorem Installed.actionInstalledDeltas {Transcript : Type} {primitives : Primitives} {proof : Aggregate}
    (ok : Installed before raw receivedAt reports result) (parent : AcceptedHistory before)
    (aggregate : AggregateMeaning proof reports result) (bases : Zcash.Primitives.Pallas.FixedBaseAgreement primitives)
    (security : ∀ source plan,
      AcceptedUse Zcash.Primitives.Pallas.group Pallas.decoder h256 (algorithms proof) source result.prepared
        result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (Pallas.ExtractionPremises Zcash.Primitives.Pallas.group primitives
        (algorithms proof) source plan transcript)) :
    SourceMixedPoolComposition Zcash.Primitives.Sha256.hash h256 before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet Zcash.Primitives.Pallas.group primitives .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum := by
  have atIndex (pool : Pool) : ∀ (ordinal : Nat) tx, result.commitments.projection.block.transactions[ordinal]? = some tx →
      ∃ net, PoolNet Zcash.Primitives.Pallas.group primitives pool tx net := by
    intro ordinal tx atTx
    cases projected : pool.projected tx with
    | none => exact ⟨0, .absent projected⟩
    | some bundle =>
      obtain ⟨source, plan, samePool, _, balance, _, authorized⟩ := ok.localAuthorization parent atTx projected
      have accepted := authorized.acceptedUse aggregate
      obtain ⟨_, ⟨extraction⟩⟩ := security source plan accepted
      obtain ⟨witnesses, ordered, hidden⟩ := accepted.hiddenBalance Zcash.Primitives.Pallas.laws
        (extraction.withBases ((Zcash.Primitives.Pallas.protocolBases_iff primitives).mpr bases))
      exact ⟨totalNet witnesses, .present projected samePool balance ordered hidden⟩
  obtain ⟨orchard, orchardNet⟩ := Pallas.orderedNets (atIndex .orchard)
  obtain ⟨ironwood, ironwoodNet⟩ := Pallas.orderedNets (atIndex .ironwood)
  obtain ⟨composition, ledger⟩ := ok.step.poolComposition parent
  exact ⟨composition, ledger, orchard, ironwood, orchardNet, ironwoodNet,
    installed_action_deltas composition.composition orchardNet ironwoodNet⟩

end Zcash.Validation.Historical.RedPallas
