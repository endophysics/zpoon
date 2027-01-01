module
import all Zcash.Validation.Historical.MixedBlockValidationExec

public import Zcash.Validation.Historical.IronwoodRecoveryOwnership
public import Zcash.Validation.Historical.IronwoodRecoveryProofs

@[expose] public section

namespace Zcash.Validation.Historical.IronwoodRecovery

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Orchard Zcash.Upgrades.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open UtxoProvenance (MixedExecutionHistory MixedStepObservation)
open MixedBlockValidation (Accepted finish finishM planNotes publishState)
open IronwoodRecoveryOwnership

variable {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {before : State} {raw : ByteArray} {receivedAt : Nat} {result : Accepted}
  {p : Recovery.Primitives} {view : Zcash.Transaction.V6.View}

/-- One complete scheduled occurrence. The Action verifier's wire ownership
is used for readback, not its proof truth. The indexed receipt below is the
separate recovery job, whose context contains no previous outputs. -/
structure AcceptedBundle (p : Recovery.Primitives) (raw : ByteArray) (result : Accepted)
    (view : Zcash.Transaction.V6.View) (r : Receipt) : Prop where
  original : result.commitments.projection.view.transactions.head? = some (.v6 view)
  bytes : view.bytes = raw
  coinbase : ∃ tx bundle, result.prepared.block.transactions.head? = some tx ∧
    tx.ironwood = some bundle ∧ SourceCoinbaseShape tx
  owner : ∃ a : ActionAuthorization.Occurrence,
    a.Original result.prepared result.commitments.projection raw ∧ a.pool = .ironwood ∧
    a.job.txIndex = 0 ∧ a.transaction = .v6 view ∧ a.component = view.ironwood ∧
    a.transaction.span.Within result.commitments.projection.view.span
  active : result.prepared.era.hasIronwood = true
  branch : view.branchId.toNat = branchId result.prepared.era
  schedule : jobs result.prepared = [r.job]
  receipts : responses result.receipts = [r]
  position : ∃ i : Nat, result.prepared.jobs[i]? = some r.job ∧ result.receipts[i]? = some r ∧
    SourceReceiptShape result.prepared r.job r ∧ ∀ j : Nat, result.prepared.jobs[j]? = some r.job → j = i
  bound : r.job = expected result.prepared
  success : r.ok = true
  completion : r.recoveredOutputs = result.completion.ironwoodRecovered
  inventory : Inventory p view result.prepared.block.rawSha256 r.ironwoodRecovery result.completion.ironwoodRecovered
  monetary : ∀ o ∈ result.completion.ironwoodRecovered,
    SourceMoney result.prepared.before.profile.consensus o.value ∧ o.plaintextVersion = 3

/-- No success flag, note, chosen native job, or correctness of an opaque
recovery operation is supplied by the caller. -/
theorem accepted (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (truth : Truthful p result.receipts) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    match selected result.commitments.projection with
    | none => jobs result.prepared = [] ∧ responses result.receipts = [] ∧ result.completion.ironwoodRecovered = []
    | some v => ∃ r, AcceptedBundle p raw result v r := by
  obtain ⟨composition, ledger⟩ := observed.poolComposition history.poolHistory.1
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have checked := MixedBlockValidation.finish_recovery finished
  refine ⟨composition, ledger, ?_⟩
  cases active : selected result.commitments.projection with
  | none => exact absent checked active
  | some v =>
    obtain ⟨head, nonempty⟩ := selected_some.mp active
    obtain ⟨era, branch, r, scheduled, replies, bound, success, outputs, inventory⟩ := present truth checked active
    obtain ⟨tx, bundle, source, _, first, component, shape, original, pool, ordinal, same, region, within, _⟩ :=
      source_from_view composition head nonempty
    have bytes : v.bytes = raw := by
      simpa only [same, ActionAuthorization.TxView.bytes] using original.bytes
    exact ⟨r, head, bytes, ⟨tx, bundle, first, component, shape⟩,
      ⟨source, original, pool, ordinal, same, region, within⟩, era, branch, scheduled, replies,
      selected_receipt_at composition.accepted.exactReceiptShapes scheduled replies, bound,
      success, outputs, inventory, observed_money_version observed⟩

/-- Read any ordinal directly at the installed step. All views and intervals
belong to the same parent-selected transaction and original block buffer. -/
theorem AcceptedBundle.actionAt {r : Receipt} (bundle : AcceptedBundle p raw result view r)
    {i : Nat} {a : WireV5.Action.View} (found : view.ironwood.actions[i]? = some a) :
    (∃ first last, WireV5.Action.ViewWireSpec first a last ∧ first.bytes = raw ∧
      a.span.length = WireV5.Action.wireBytes ∧ a.encCiphertext.start = a.span.start + 160 ∧
      a.encCiphertext.stop = a.span.start + 740 ∧ a.outCiphertext.start = a.span.start + 740 ∧
      a.outCiphertext.stop = a.span.stop ∧ (a.materialize raw).WellFormed) ∧
    ∃ t o n, r.ironwoodRecovery[i]? = some t ∧ r.recoveredOutputs[i]? = some o ∧
      result.completion.ironwoodRecovered[i]? = some o ∧
      Entry p raw result.prepared.block.rawSha256 view.branchId.toNat i a t o n ∧
      SourceMoney result.prepared.before.profile.consensus o.value ∧ o.plaintextVersion = 3 := by
  obtain ⟨source, original, pool, _, _, region, _⟩ := bundle.owner
  obtain ⟨t, o, n, trace, output, entry⟩ := bundle.inventory.atAction found
  rw [bundle.bytes] at entry
  exact ⟨action_at original pool (by rw [region]; exact found), t, o, n, trace,
    by rw [bundle.completion]; exact output, output, entry, bundle.monetary o (List.mem_of_getElem? output)⟩

/-- Even an arbitrary exchange cannot publish after this deterministic
preflight has failed. No primitive-truth premise is required for refusal. -/
theorem refusal_retains {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {error : MixedBlockValidation.Error} (failed : planNotes scope receipts = .error error)
    (prior : State) (hash : Blake2b256.Interpretation) (sinsemilla : NoteTree.Sinsemilla)
    (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (exchange : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply)
    (history : Zcash.Commitments.History.HashCall → Blake2b256.Batch.Request →
      Except HistoryStaged.Error (List Blake2b256.Batch.Reply))
    (trees : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)) (job noteJob : Nat) :
    publishState prior (finish hash sinsemilla pedersen scope receipts) = prior ∧
    publishState prior (finishM (m := Id) exchange history trees saplingExchange job noteJob scope receipts) = prior := by
  constructor
  · cases h : finish hash sinsemilla pedersen scope receipts with
    | error => rfl
    | ok accepted =>
      obtain ⟨_, _, _, _, _, _, plan, _⟩ := MixedBlockValidation.finish_success_plans hash scope receipts accepted h
      simp [failed] at plan
  · have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
    change MixedBlockValidation.planNotesFor .native scope receipts = .error error at failed
    cases h : MixedBlockValidation.checkHeaderM (m := Id) exchange job scope <;>
      simp only [finishM, MixedBlockValidation.finishForM, MixedBlockValidation.finishBoundM,
        MixedBlockValidation.withHistoryPlanM, h,
        bind, pure, ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, mapId] <;> try rfl
    cases sent : SaplingTreeStaged.run (m := Id) saplingExchange (MixedBlockValidation.saplingContext noteJob scope)
        (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) with
    | error => rfl
    | ok built => cases built <;> simp [Except.map, Except.mapError, failed, publishState]

/-- A contradiction at the exact completion fold suffices to rule out publication,
even if another preflight check refuses before the contradiction is reached. -/
theorem disagreement {scope : MixedBlockValidation.Prepared} {receipts : List Receipt}
    {native : Completion} (read : CheckedHistory.readCompletion scope.prepared receipts = .ok native)
    (diff : check scope.commitments.projection scope.prepared receipts native.ironwoodRecovered ≠ .ok ()) :
    ∃ e, planNotes scope receipts = .error e := by
  cases h : planNotes scope receipts with
  | error e => exact ⟨e, rfl⟩
  | ok notes =>
    obtain ⟨_, _, folded, _, matched, _⟩ := MixedBlockValidation.planNotes_success h
    cases Except.ok.inj (read.symm.trans folded)
    exact (diff matched).elim

end Zcash.Validation.Historical.IronwoodRecovery
