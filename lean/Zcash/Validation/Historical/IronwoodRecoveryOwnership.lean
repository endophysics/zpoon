module

public import Zcash.Validation.Historical.ActionAuthorizationOwnership
public import Zcash.Encoding.Fields.LocalityProofs

@[expose] public section

namespace Zcash.Validation.Historical.IronwoodRecoveryOwnership

open Zcash.Types Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical.ActionAuthorization
open Zcash.Pools.Orchard.WireV5

private theorem index_zero (xs : List α) : xs[0]? = xs.head? := by cases xs <;> rfl

/-- The selected Ironwood component can only be the independently serialized
V6 component, never the identically shaped Orchard component. -/
theorem original_v6 {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) (pool : source.pool = .ironwood) :
    ∃ view : Zcash.Transaction.V6.View,
      source.transaction = .v6 view ∧ source.component = view.ironwood ∧
      Zcash.Transaction.V6.SelectsV6 view.version view.groupId ∧
      view.branchId.toNat = Zcash.Upgrades.Historical.branchId prepared.era ∧
      view.bytes = raw ∧ Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
  have region := original.selected.region
  have wire := original.wire
  have branch := original.selected.branch
  have bytes := original.bytes
  cases tx : source.transaction with
  | v5 view => simp [tx, pool, TxView.region] at region
  | v6 view =>
      simp only [tx, pool, TxView.region, Option.some.injEq] at region
      have wire' : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
        simpa [tx, TxView.Wire] using wire
      have branch' : view.branchId.toNat = Zcash.Upgrades.Historical.branchId prepared.era := by
        simpa [tx, TxView.branch] using branch
      have bytes' : view.bytes = raw := by simpa [tx, TxView.bytes] using bytes
      exact ⟨view, rfl, region.symm, wire'.2.2.choose_spec.2.1, branch', bytes', wire'⟩

/-- Every indexed Action is read from the canonical count in the original
V6 Ironwood component. The complete Action grammar supplies the original
field encodings and both ciphertext intervals. -/
theorem action_at {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) (pool : source.pool = .ironwood)
    {index : Nat} {action : Action.View} (atAction : source.component.actions[index]? = some action) :
    ∃ first last, Action.ViewWireSpec first action last ∧ first.bytes = raw ∧
      action.span.length = Action.wireBytes ∧
      action.encCiphertext.start = action.span.start + 160 ∧
      action.encCiphertext.stop = action.span.start + 740 ∧
      action.outCiphertext.start = action.span.start + 740 ∧
      action.outCiphertext.stop = action.span.stop ∧
      (Action.View.materialize raw action).WellFormed := by
  obtain ⟨view, transaction, component, _, _, bytes, wire⟩ := original_v6 original pool
  obtain ⟨middle, front, _, componentWire, _⟩ := wire.2.2
  obtain ⟨afterActions, counted, _⟩ := componentWire.2.2
  have indexed : view.ironwood.actions[index]? = some action := by simpa [component] using atAction
  obtain ⟨first, last, step, firstBytes, _, _, _⟩ := counted.at_index Action.elementMinimum indexed
  have rawBytes : first.bytes = raw := firstBytes.trans (front.advances.2.1.trans bytes)
  have width := step.consumes.position_eq
  have extents := step.ciphertext_extents
  have well := step.materialize_wellFormed
  refine ⟨first, last, step, rawBytes, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Zcash.Encoding.Fields.Span.length, step.1, step.2.1, width]
    omega
  · simpa only [step.1] using extents.1
  · simpa only [step.1] using extents.2.1
  · simpa only [step.1] using extents.2.2.1
  · simpa only [step.2.1] using extents.2.2.2
  · simpa only [rawBytes] using well

/-- Recovery inventory retains the transaction ordinal and never schedules a
job for an absent Ironwood bundle. -/
def recoveryJob (state : State) (block : Block) (ordinal : Nat) : Job :=
  semanticBaseJob state block .ironwoodCoinbaseRecovery ordinal 0 [] ByteArray.empty ByteArray.empty [] none

def isRecovery (job : Job) : Bool :=
  match job.kind with
  | .ironwoodCoinbaseRecovery => true
  | _ => false

def sourceRecoveryJobs (state : State) (block : Block) : Nat → List Transaction → List Job
  | _, [] => []
  | ordinal, tx :: rest =>
      (if isCoinbase tx && tx.ironwood.isSome then [recoveryJob state block ordinal] else []) ++
        sourceRecoveryJobs state block (ordinal + 1) rest

private theorem joinSplitProofs_not_recovery (state : State) (block : Block)
    (era : Zcash.Upgrades.Historical.Era) (ordinal index : Nat)
    (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (semanticJoinSplitProofJobs state block era ordinal index splits).filter isRecovery = [] := by
  induction splits generalizing index with
  | nil => rfl
  | cons _ rest ih =>
      cases era <;> simp only [semanticJoinSplitProofJobs, List.filter_cons, isRecovery,
        semanticBaseJob, Bool.false_eq_true, ite_false, ih]

private theorem joinSplits_not_recovery (state : State) (block : Block)
    (era : Zcash.Upgrades.Historical.Era) (ordinal : Nat) (tx : Transaction) :
    (semanticJoinSplitJobs state block era ordinal tx).filter isRecovery = [] := by
  cases splits : tx.joinSplits <;>
    simp only [semanticJoinSplitJobs, splits, List.filter_nil, List.filter_cons,
      isRecovery, semanticBaseJob, Bool.false_eq_true, ite_false, joinSplitProofs_not_recovery]

private theorem filterOptional (p : Prop) [Decidable p] (job : Job) :
    (if p then [job] else []).filter isRecovery =
      if p ∧ isRecovery job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isRecovery job <;> simp [chosen, kept]

private theorem filterOptionalElse (p : Prop) [Decidable p] (job : Job) :
    (if p then [] else [job]).filter isRecovery =
      if ¬p ∧ isRecovery job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isRecovery job <;> simp [chosen, kept]

theorem transaction_recovery_jobs (state : State) (block : Block)
    (era : Zcash.Upgrades.Historical.Era) (contexts : List (List Output))
    (start : Nat) (txs : List Transaction) :
    (semanticTransactionJobs state block era contexts start txs).filter isRecovery =
      sourceRecoveryJobs state block start txs := by
  induction txs generalizing contexts start with
  | nil => rfl
  | cons _ _ ih =>
      simp only [semanticTransactionJobs, sourceRecoveryJobs, List.filter_append, List.filter_cons,
        filterOptional, joinSplits_not_recovery, ih, recoveryJob, isRecovery, semanticBaseJob,
        Bool.false_eq_true, and_false, ite_false,
        List.nil_append, List.append_nil, and_true]

theorem canonical_recovery_jobs {prepared : Prepared} (canonical : CanonicalPlan prepared) :
    prepared.jobs.filter isRecovery =
      sourceRecoveryJobs prepared.before prepared.block 0 prepared.block.transactions := by
  rw [canonical]
  simp only [CanonicalNativePlan, List.filter_append, List.filter_cons, List.filter_nil,
    transaction_recovery_jobs, filterOptional, filterOptionalElse, isRecovery, semanticBaseJob,
    Bool.false_eq_true, and_false, ite_false, List.append_nil]

theorem ordinary_recovery_jobs_empty {state : State} {height : Nat} {initial final : Fold}
    {transactions : List Transaction}
    (ordinary : SourceOrdinaries state height initial transactions final) (block : Block) (start : Nat) :
    sourceRecoveryJobs state block start transactions = [] := by
  induction ordinary generalizing start with
  | empty => rfl
  | append step rest ih => simp [sourceRecoveryJobs, step.ordinary, ih]

theorem coinbase_is_coinbase {tx : Transaction} (shape : SourceCoinbaseShape tx) :
    isCoinbase tx = true := by
  obtain ⟨input, inputs, hash, index, _, _⟩ := shape
  simp [isCoinbase, inputs, OutPoint.isNull, hash, index, Hash32.zero]

/-- Admission and the ordered ordinary fold force exactly one recovery job
when the coinbase component is present, and no such job when it is absent. -/
theorem recovery_inventory {prepared : Prepared}
    (canonical : CanonicalPlan prepared)
    {coinbase : Transaction} {ordinary : List Transaction} {initial final : Fold}
    (transactions : prepared.block.transactions = coinbase :: ordinary)
    (shape : SourceCoinbaseShape coinbase)
    (fold : SourceOrdinaries prepared.before (prepared.before.height + 1) initial ordinary final) :
    prepared.jobs.filter isRecovery =
      if coinbase.ironwood.isSome then [recoveryJob prepared.before prepared.block 0] else [] := by
  rw [canonical_recovery_jobs canonical, transactions]
  simp [sourceRecoveryJobs, coinbase_is_coinbase shape, ordinary_recovery_jobs_empty fold]

/-- Derive the complete recovery schedule directly from an accepted
composition, rather than taking the job or coinbase classification as input. -/
theorem composition_inventory {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result) :
    ∃ coinbase, result.prepared.block.transactions.head? = some coinbase ∧
      SourceCoinbaseShape coinbase ∧
      result.prepared.jobs.filter isRecovery =
        if coinbase.ironwood.isSome then [recoveryJob result.prepared.before result.prepared.block 0] else [] := by
  have step := composition.accepted
  obtain ⟨cb, ordinary, table, amount, orchard, ironwood, folded, txs, inserted,
    a, b, c, d, e, ordinaries, f, g, h, i, j, contexts, k⟩ := step.transactionEffects
  obtain ⟨coinbase, others, admitted, shape, _⟩ := step.admission.coinbase
  have sameBlock := step.binding.2.1
  have cbEq : cb = coinbase := by
    have same : cb :: ordinary = coinbase :: others := txs.symm.trans admitted
    exact List.cons.inj same |>.1
  subst cb
  have preparedTxs : result.prepared.block.transactions = coinbase :: ordinary := by
    rw [sameBlock, txs]
  have ordinary' : SourceOrdinaries result.prepared.before (result.prepared.before.height + 1)
      (sourceCoinbaseFold before coinbase table amount orchard ironwood) ordinary folded := by
    simpa only [step.binding.1] using ordinaries
  exact ⟨coinbase, by simp [preparedTxs], shape,
    recovery_inventory step.binding.2.2.2 preparedTxs shape ordinary'⟩

/-- Read the original V6 Ironwood coinbase and its actual prepared DTO from
one observed execution and accepted parent. -/
theorem coinbase_source {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {coinbase : Transaction} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (head : result.prepared.block.transactions.head? = some coinbase)
    (present : coinbase.ironwood = some bundle) :
    ∃ (source : Occurrence) (receipt : Receipt),
      source.Original result.prepared result.commitments.projection raw ∧
      source.pool = .ironwood ∧ source.job.txIndex = 0 ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt ∧
      result.prepared.block.transactions[0]? = some coinbase ∧
      SourceCoinbaseShape coinbase := by
  obtain ⟨cb, cbHead, shape, _⟩ := composition_inventory composition
  have same : cb = coinbase := Option.some.inj (cbHead.symm.trans head)
  subst cb
  have atHead : result.prepared.block.transactions[0]? = some coinbase := by
    simpa only [index_zero] using head
  have projected : result.commitments.projection.block.transactions[0]? = some coinbase := by
    rw [← composition.accepted.binding.2.1]
    exact atHead
  obtain ⟨source, receipt, original, pool, index, _, within, paired, receiptShape⟩ :=
    owner_of_composition composition projected (pool := .ironwood) present
  exact ⟨source, receipt, original, pool, index, within, paired, receiptShape,
    atHead, shape⟩

/-- Exact receipt shapes align the actual job and its successful receipt at
the same position; no native semantic interpretation is used. -/
theorem receipt_at_job {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    (shapes : ExactNativeReceiptShapes prepared jobs receipts) {job : Job}
    (member : job ∈ jobs) :
    ∃ (index : Nat) (receipt : Receipt), jobs[index]? = some job ∧ receipts[index]? = some receipt ∧
      SourceReceiptShape prepared job receipt := by
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons first jobs ih =>
      cases receipts with
      | nil => exact False.elim shapes
      | cons receipt receipts =>
          obtain ⟨shape, rest⟩ := shapes
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨0, receipt, rfl, rfl, shape⟩
          · obtain ⟨index, reply, atJob, atReceipt, replyShape⟩ := ih rest later
            exact ⟨index + 1, reply, by simpa using atJob, by simpa using atReceipt, replyShape⟩

theorem recovery_receipt_at {prepared : Prepared} {receipts : List Receipt} {job : Job}
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    (inventory : prepared.jobs.filter isRecovery = [job]) :
    ∃ (index : Nat) (receipt : Receipt), prepared.jobs[index]? = some job ∧ receipts[index]? = some receipt ∧
      receipt.job = job ∧ SourceReceiptShape prepared job receipt := by
  have filtered : job ∈ prepared.jobs.filter isRecovery := by rw [inventory]; simp
  obtain ⟨index, receipt, atJob, atReceipt, shape⟩ :=
    receipt_at_job shapes (List.mem_filter.mp filtered).1
  exact ⟨index, receipt, atJob, atReceipt, shape.1.1, shape⟩

theorem isRecovery_eq_beq (job : Job) :
    isRecovery job = (job.kind == .ironwoodCoinbaseRecovery) := by
  cases h : job.kind <;> simp only [isRecovery, h] <;> decide

theorem singleton_filter_unique {α : Type} {p : α → Bool} {items : List α} {value : α}
    (inventory : items.filter p = [value]) {i j : Nat}
    (atI : items[i]? = some value) (atJ : items[j]? = some value) : i = j := by
  have kept : p value = true := by
    have mem : value ∈ items.filter p := by rw [inventory]; simp
    exact (List.mem_filter.mp mem).2
  induction items generalizing i j with
  | nil => simp at atI
  | cons first rest ih =>
      cases selected : p first with
      | false =>
          have tail : rest.filter p = [value] := by simpa [selected] using inventory
          cases i with
          | zero =>
              have same : first = value := by simpa using atI
              simp [same, kept] at selected
          | succ i =>
              cases j with
              | zero =>
                  have same : first = value := by simpa using atJ
                  simp [same, kept] at selected
              | succ j =>
                  exact congrArg Nat.succ (ih tail (by simpa using atI) (by simpa using atJ))
      | true =>
          have tail : rest.filter p = [] := by
            have eq : first :: rest.filter p = [value] := by
              simpa only [List.filter_cons, selected, ↓reduceIte] using inventory
            exact (List.cons.inj eq).2
          have noTail : value ∉ rest := by
            intro member
            have : value ∈ rest.filter p := List.mem_filter.mpr ⟨member, kept⟩
            simp [tail] at this
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j => exact False.elim (noTail (List.mem_of_getElem? (by simpa using atJ)))
          | succ i => exact False.elim (noTail (List.mem_of_getElem? (by simpa using atI)))

theorem selected_receipt_at {prepared : Prepared} {receipts : List Receipt} {receipt : Receipt}
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    (jobs : prepared.jobs.filter (fun j => j.kind == .ironwoodCoinbaseRecovery) = [receipt.job])
    (replies : receipts.filter (fun r => r.job.kind == .ironwoodCoinbaseRecovery) = [receipt]) :
    ∃ (index : Nat), prepared.jobs[index]? = some receipt.job ∧ receipts[index]? = some receipt ∧
      SourceReceiptShape prepared receipt.job receipt ∧
      ∀ other, prepared.jobs[other]? = some receipt.job → other = index := by
  have inventory : prepared.jobs.filter isRecovery = [receipt.job] := by
    simpa only [show isRecovery = (fun j => j.kind == .ironwoodCoinbaseRecovery) from
      funext isRecovery_eq_beq] using jobs
  obtain ⟨index, reply, atJob, atReply, bound, shape⟩ := recovery_receipt_at shapes inventory
  have kept : (reply.job.kind == .ironwoodCoinbaseRecovery) = true := by
    have mem : receipt.job ∈ prepared.jobs.filter isRecovery := by rw [inventory]; simp
    rw [bound]
    simpa only [isRecovery_eq_beq] using (List.mem_filter.mp mem).2
  have memReply : reply ∈ receipts.filter (fun r => r.job.kind == .ironwoodCoinbaseRecovery) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? atReply, kept⟩
  rw [replies] at memReply
  have same : reply = receipt := by simpa using memReply
  subst reply
  exact ⟨index, atJob, atReply, shape, fun other atOther =>
    singleton_filter_unique inventory atOther atJob⟩

/-- Nonempty original Ironwood actions imply a present projected coinbase
bundle. The witness comes from the same complete V6 projection record. -/
theorem present_from_view {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {view : Zcash.Transaction.V6.View}
    (originalHead : result.commitments.projection.view.transactions.head? = some (.v6 view))
    (nonempty : view.ironwood.actions ≠ []) :
    ∃ coinbase bundle, result.prepared.block.transactions.head? = some coinbase ∧
      coinbase.ironwood = some bundle ∧ SourceCoinbaseShape coinbase := by
  obtain ⟨coinbase, head, shape, _⟩ := composition_inventory composition
  have indexed : result.commitments.projection.block.transactions[0]? = some coinbase := by
    rw [← composition.accepted.binding.2.1]
    simpa only [index_zero] using head
  obtain ⟨_, planned, atView, eqView, roles⟩ := composition.transactionAt indexed
  have viewAt : result.commitments.projection.view.transactions[0]? = some (.v6 view) := by
    simpa only [index_zero] using originalHead
  have same : planned.view = .v6 view := eqView.trans (Option.some.inj (atView.symm.trans viewAt))
  cases roles with
  | @v6 _ actual admission _ _ _ record _ =>
      have eq : actual = view := by
        simpa [MixedBlockProjection.PlannedTransaction.view] using same
      subst actual
      have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩
          result.commitments.projection.view ⟨raw, raw.size, raw.size⟩ := by
        obtain ⟨plan, _, wire, _, _, assembled⟩ := composition.original.1.commitments.projection
        exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
      obtain ⟨wire, _, _, _⟩ := framed.v6_transaction_at viewAt
      obtain ⟨middle, _, _, component, _⟩ := wire.2.2
      obtain ⟨_, _, tailWire⟩ := component.2.2
      cases actions : view.ironwood.actions with
      | nil => exact False.elim (nonempty actions)
      | cons action rest =>
          cases tail : view.ironwood.tail with
          | none => simp [actions, tail] at tailWire
          | some tail =>
              cases bundleAt : V6Projection.sourceComponentBundle view.ironwood with
              | none => simp [V6Projection.sourceComponentBundle, tail] at bundleAt
              | some bundle =>
                  exact ⟨coinbase, bundle, head, record.ironwood.trans bundleAt, shape⟩
  | @preV5 _ old domain _ _ _ _ _ _ _ =>
      have oldEq : old = .v6 view := by
        simpa [MixedBlockProjection.PlannedTransaction.view] using same
      rw [oldEq] at domain
      exact False.elim domain
  | v5 => simp [MixedBlockProjection.PlannedTransaction.view] at same

/-- The selected source is exactly the original head V6 view, not an
extensionally equal Action from another transaction or pool. -/
theorem source_from_view {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {view : Zcash.Transaction.V6.View}
    (originalHead : result.commitments.projection.view.transactions.head? = some (.v6 view))
    (nonempty : view.ironwood.actions ≠ []) :
    ∃ (coinbase : Transaction) (bundle : Zcash.Pools.Orchard.Historical.Bundle)
      (source : Occurrence) (receipt : Receipt),
      result.prepared.block.transactions.head? = some coinbase ∧
      coinbase.ironwood = some bundle ∧ SourceCoinbaseShape coinbase ∧
      source.Original result.prepared result.commitments.projection raw ∧
      source.pool = .ironwood ∧ source.job.txIndex = 0 ∧
      source.transaction = .v6 view ∧ source.component = view.ironwood ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt := by
  obtain ⟨coinbase, bundle, head, present, shape⟩ :=
    present_from_view composition originalHead nonempty
  obtain ⟨source, receipt, original, pool, index, within, paired, receiptShape, _, _⟩ :=
    coinbase_source composition head present
  have indexed : result.commitments.projection.view.transactions[0]? = some (.v6 view) := by
    simpa only [index_zero] using originalHead
  have actual : source.transaction.supported = .v6 view := by
    have readback := original.original
    rw [index] at readback
    exact Option.some.inj (readback.symm.trans indexed)
  have tx : source.transaction = .v6 view := by
    cases h : source.transaction with
    | v5 old => simp [h, TxView.supported] at actual
    | v6 old =>
        have same : old = view := by simpa [h, TxView.supported] using actual
        exact congrArg TxView.v6 same
  have component : source.component = view.ironwood := by
    have region := original.selected.region
    simpa [tx, pool, TxView.region] using region.symm
  exact ⟨coinbase, bundle, source, receipt, head, present, shape, original, pool, index,
    tx, component, within, paired, receiptShape⟩

theorem observed_money_version {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : UtxoProvenance.MixedStepObservation sha hash before raw receivedAt result) :
    ∀ output ∈ result.completion.ironwoodRecovered,
      SourceMoney result.prepared.before.profile.consensus output.value ∧ output.plaintextVersion = 3 := by
  have rules := observed.source.1.2.2.2.2
  rcases rules with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, recovered, _⟩
  exact recovered

/-- A history supplies the accepted parent needed for original source
ownership, while the observation supplies the actual completion facts. -/
theorem observed_source_from_view {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {before : State} {raw : ByteArray}
    {receivedAt : Nat} {result : MixedBlockValidation.Accepted} {view : Zcash.Transaction.V6.View}
    (history : UtxoProvenance.MixedExecutionHistory sha hash blocks before)
    (observed : UtxoProvenance.MixedStepObservation sha hash before raw receivedAt result)
    (originalHead : result.commitments.projection.view.transactions.head? = some (.v6 view))
    (nonempty : view.ironwood.actions ≠ []) :
    ∃ (coinbase : Transaction) (bundle : Zcash.Pools.Orchard.Historical.Bundle)
      (source : Occurrence) (receipt : Receipt),
      result.prepared.block.transactions.head? = some coinbase ∧
      coinbase.ironwood = some bundle ∧ SourceCoinbaseShape coinbase ∧
      source.Original result.prepared result.commitments.projection raw ∧
      source.pool = .ironwood ∧ source.job.txIndex = 0 ∧
      source.transaction = .v6 view ∧ source.component = view.ironwood ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt :=
  source_from_view (observed.poolComposition history.poolHistory.1).1 originalHead nonempty

theorem head_record_from_view {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {view : Zcash.Transaction.V6.View}
    (originalHead : result.commitments.projection.view.transactions.head? = some (.v6 view)) :
    ∃ coinbase, result.prepared.block.transactions.head? = some coinbase ∧
      V6ComputedProjection.Record hash view.bytes view coinbase ∧ SourceCoinbaseShape coinbase := by
  obtain ⟨coinbase, head, shape, _⟩ := composition_inventory composition
  have indexed : result.commitments.projection.block.transactions[0]? = some coinbase := by
    rw [← composition.accepted.binding.2.1]
    simpa only [index_zero] using head
  obtain ⟨_, planned, atView, eqView, roles⟩ := composition.transactionAt indexed
  have viewAt : result.commitments.projection.view.transactions[0]? = some (.v6 view) := by
    simpa only [index_zero] using originalHead
  have same : planned.view = .v6 view := eqView.trans (Option.some.inj (atView.symm.trans viewAt))
  cases roles with
  | @v6 _ actual admission _ _ _ record _ =>
      have eq : actual = view := by
        simpa [MixedBlockProjection.PlannedTransaction.view] using same
      subst actual
      exact ⟨coinbase, head, record, shape⟩
  | @preV5 _ old domain _ _ _ _ _ _ _ =>
      have oldEq : old = .v6 view := by
        simpa [MixedBlockProjection.PlannedTransaction.view] using same
      rw [oldEq] at domain
      exact False.elim domain
  | v5 => simp [MixedBlockProjection.PlannedTransaction.view] at same

/-- An empty original Ironwood component has no recovery job, including
when other transactions contain Ironwood bundles. -/
theorem absent_from_view {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {view : Zcash.Transaction.V6.View}
    (originalHead : result.commitments.projection.view.transactions.head? = some (.v6 view))
    (empty : view.ironwood.actions = []) :
    result.prepared.jobs.filter isRecovery = [] := by
  obtain ⟨coinbase, head, record, _⟩ := head_record_from_view composition originalHead
  have viewAt : result.commitments.projection.view.transactions[0]? = some (.v6 view) := by
    simpa only [index_zero] using originalHead
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩
      result.commitments.projection.view ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨plan, _, wire, _, _, assembled⟩ := composition.original.1.commitments.projection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  obtain ⟨wire, _, _, _⟩ := framed.v6_transaction_at viewAt
  obtain ⟨_, _, _, component, _⟩ := wire.2.2
  obtain ⟨_, _, tailWire⟩ := component.2.2
  have tail : view.ironwood.tail = none := by
    cases selected : view.ironwood.tail with
    | none => rfl
    | some tail => simp [empty, selected] at tailWire
  have absent : coinbase.ironwood = none := by
    rw [record.ironwood]
    simp [V6Projection.sourceComponentBundle, tail]
  obtain ⟨cb, cbHead, _, inventory⟩ := composition_inventory composition
  have same : cb = coinbase := Option.some.inj (cbHead.symm.trans head)
  subst cb
  simpa [absent] using inventory

end Zcash.Validation.Historical.IronwoodRecoveryOwnership
