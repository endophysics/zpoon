module

public import Zcash.Validation.Historical.SigopsExec
public import Zcash.Validation.Historical.SigopsWireProofs
public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Types Zcash.Transaction Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script

private theorem transaction_source (raw : ByteArray) (i : Nat) (view : Supported.View)
    (previous : List Output) (aligned : previous.length = if i = 0 then 0 else view.inputs.length) :
    TransactionSource raw i view previous (transaction raw i view previous) := by
  refine ⟨rfl, rfl, aligned, by simp [transaction], by simp [transaction], ?_, ?_⟩
  · intro j wire found
    simp only [transaction, List.getElem?_mapIdx, found, Option.map_some, List.getElem?_toArray]
    refine ⟨_, rfl, rfl, count_spec _ _, ?_⟩
    split
    · rfl
    · rename_i ordinary
      have bound : j < previous.length := by
        rw [aligned, ite_eq_right ordinary]
        exact (List.getElem?_eq_some_iff.mp found).1
      refine ⟨previous[j], List.getElem?_eq_getElem bound, ?_⟩
      simp only [List.getElem?_eq_getElem bound, Option.bind_some]
      exact p2sh_spec _ _
  · intro j wire found
    simp only [transaction, List.getElem?_map, found, Option.map_some]
    exact ⟨_, rfl, rfl, count_spec _ _⟩

/-- Readback is by index on both lists, not by set inclusion or byte value. -/
theorem build_inventory {raw : ByteArray} {views : List Supported.View} {contexts : List (List Output)}
    {plan : Plan} (built : build raw views contexts = some plan) : Inventory raw views contexts plan := by
  let rows := (views.zip contexts).mapIdx fun i pair => transaction raw i pair.1 pair.2
  unfold build at built
  split at built <;> try contradiction
  rename_i lengths
  dsimp only at built
  split at built <;> try contradiction
  rename_i aligned
  cases built
  refine ⟨lengths, by simp [lengths], ?_⟩
  intro i view found
  have bound : i < contexts.length := by rw [lengths]; exact (List.getElem?_eq_some_iff.mp found).1
  have atContext := List.getElem?_eq_getElem bound
  have pair : (views.zip contexts)[i]? = some (view, contexts[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨found, atContext⟩
  have atRow : rows[i]? = some (transaction raw i view contexts[i]) := by
    simp only [rows, List.getElem?_mapIdx, pair, Option.map_some]
  have cardinality := List.all_eq_true.mp aligned _ (List.mem_of_getElem? atRow)
  exact ⟨_, _, atContext, atRow, transaction_source _ _ _ _ (by simpa [transaction] using cardinality)⟩

private theorem rows_sound {rows : List TransactionCount} {receipts : List Receipt}
    (ok : checkRows rows receipts = true) : ReplyRows rows receipts := by
  induction receipts generalizing rows with
  | nil => cases rows <;> simp [checkRows] at ok; exact .nil
  | cons receipt receipts ih =>
    by_cases scripts : receipt.job.kind = .scripts
    · cases rows with
      | nil => simp [checkRows, scripts] at ok
      | cons row rest =>
        simp only [checkRows, scripts, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ok
        exact .script scripts ok.1.1 ok.1.2.1 ok.1.2.2 (ih ok.2)
    · simp only [checkRows, ite_eq_right scripts, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .other scripts ok.1.1 ok.1.2 (ih ok.2)

private theorem ReplyRows.checked {rows : List TransactionCount} {receipts : List Receipt}
    (source : ReplyRows rows receipts) : checkRows rows receipts = true := by
  induction source with
  | nil => rfl
  | script scripts index previous amount _ ih => simp [checkRows, scripts, index, previous, amount, ih]
  | other scripts header amount _ ih => simp [checkRows, scripts, header, amount, ih]

theorem checkReplies_iff (plan : Plan) (receipts : List Receipt) :
    checkReplies plan receipts = true ↔ Replies plan receipts := by
  constructor
  · cases receipts with
    | nil => simp [checkReplies]
    | cons header rest =>
      simp only [checkReplies, Bool.and_eq_true, decide_eq_true_eq]
      intro ok
      exact ⟨_, _, rfl, ok.1.1, ok.1.2, rows_sound ok.2⟩
  · rintro ⟨header, rest, rfl, kind, amount, tail⟩
    simp [checkReplies, kind, amount, tail.checked]

theorem ReplyRows.sum {rows : List TransactionCount} {receipts : List Receipt}
    (source : ReplyRows rows receipts) :
    (receipts.map Receipt.sigops).sum = (rows.map TransactionCount.additional).sum := by
  induction source with
  | nil => rfl
  | script _ _ _ amount _ ih => simp [amount, ih]
  | other _ _ amount _ ih => simp [amount, ih]

theorem Replies.sum {plan : Plan} {receipts : List Receipt} (source : Replies plan receipts) :
    (receipts.map Receipt.sigops).sum = plan.total := by
  obtain ⟨header, rest, rfl, _, amount, tail⟩ := source
  simp [Plan.total, amount, tail.sum]

/-- In particular, a valid Script report exists for each charged transaction,
even when its additional count is zero. -/
theorem ReplyRows.receiptAt {rows : List TransactionCount} {receipts : List Receipt}
    (source : ReplyRows rows receipts) {row : TransactionCount} (member : row ∈ rows) :
    ∃ r ∈ receipts, r.job.kind = .scripts ∧ r.job.txIndex = row.index ∧
      r.job.previousOutputs = row.previous ∧ r.sigops = row.additional := by
  induction source with
  | nil => simp at member
  | @script head rows receipt receipts kind idx previous amount _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨receipt, List.mem_cons_self, kind, idx, previous, amount⟩
    · obtain ⟨r, mem, fields⟩ := ih later
      exact ⟨r, List.mem_cons_of_mem _ mem, fields⟩
  | other _ _ _ _ ih =>
    obtain ⟨r, mem, fields⟩ := ih member
    exact ⟨r, List.mem_cons_of_mem _ mem, fields⟩

/-- Read the *existing* completion fold. No `SourceNativeJob` interpretation
is used, even for the header. Tree updates cannot modify the running count. -/
theorem receipt_fold {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {initial : Nat} {completion : Completion}
    (done : SourceReceiptCompletion prepared jobs receipts initial completion) :
    completion.sigops = initial + (receipts.map Receipt.sigops).sum ∧ ∀ r ∈ receipts, r.ok = true := by
  induction jobs generalizing receipts initial completion with
  | nil => cases receipts <;> simp [SourceReceiptCompletion] at done; subst completion; simp
  | cons job jobs ih =>
    cases receipts with
    | nil => simp [SourceReceiptCompletion] at done
    | cons receipt receipts =>
      rw [SourceReceiptCompletion] at done
      obtain ⟨shape, tail, folded, update⟩ := done
      obtain ⟨amount, success⟩ := ih folded
      have unchanged : completion.sigops = tail.sigops := by
        cases kind : job.kind <;> simp only [kind] at update
        all_goals first
          | rw [update]; rfl
          | obtain ⟨_, _, _, _, rfl⟩ := update; rfl
          | obtain ⟨_, _, rfl⟩ := update; rfl
      exact ⟨by simp [unchanged, amount, Nat.add_assoc], by simpa using And.intro shape.1.2.1 success⟩

/-- Receipt agreement discharges the exact check performed by `acceptPrepared`;
this equivalence says nothing about the remaining acceptance conditions. -/
theorem limit_iff {plan : Plan} {receipts : List Receipt} {prepared : Prepared} {completion : Completion}
    (source : Replies plan receipts)
    (done : SourceReceiptCompletion prepared prepared.jobs receipts 0 completion) :
    require (completion.sigops ≤ maxBlockSigops) RejectReason.sigops = .ok () ↔
      plan.total ≤ maxBlockSigops := by
  simp [require, (receipt_fold done).1, source.sum]

theorem over_limit {plan : Plan} {receipts : List Receipt} {prepared : Prepared} {completion : Completion}
    (source : Replies plan receipts)
    (done : SourceReceiptCompletion prepared prepared.jobs receipts 0 completion)
    (above : maxBlockSigops < plan.total) :
    acceptPrepared prepared completion = .error .sigops := by
  have exceeds : ¬ completion.sigops ≤ maxBlockSigops := by
    rw [(receipt_fold done).1, source.sum, Nat.zero_add]
    exact Nat.not_le.mpr above
  simp only [acceptPrepared, require, decide_eq_false exceeds, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A redeem script is a slice of the unlocking field; the previous locking
script selects it but is not itself charged as another original field. -/
theorem redeem_count_le_unlock (unlock lock : ByteArray) :
    ((p2sh unlock lock).map Redeem.count).getD 0 ≤ 20 * unlock.size := by
  cases h : p2sh unlock lock with
  | none => simp [h]
  | some redeem =>
    have bounds := p2sh_span_bounds h
    have count := p2sh_interval_count_bound h
    simp only [h, Option.map_some, Option.getD_some]
    omega

/-- Arithmetic transport consequence of a source byte-budget bound. This
does not assert anything about a foreign implementation's returned value. -/
theorem numeric_transport (total bytes : Nat)
    (bound : total ≤ 40 * bytes) (size : bytes ≤ maxBlockBytes) :
    total ≤ 80000000 ∧ total < 2 ^ 32 ∧ total < 2 ^ 64 := by
  have maxSize : maxBlockBytes = 2000000 := rfl
  rw [maxSize] at size
  omega

private theorem sum_mapIdx_le {α : Type} (xs : List α) (f : Nat → α → Nat) (g : α → Nat)
    (bound : ∀ i x, f i x ≤ g x) :
    (xs.mapIdx f).sum ≤ (xs.map g).sum := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapIdx_cons, List.map_cons, List.sum_cons]
    have tail := ih (fun i => f (i + 1)) (fun i x => bound (i + 1) x)
    have head := bound 0 x
    omega

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (bound : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := bound x
    omega

private theorem map_mapIdx {α β γ : Type} (xs : List α) (f : Nat → α → β) (g : β → γ) :
    (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [List.mapIdx_cons, List.map_cons, ih]

private theorem extract_length (raw : ByteArray) (span : Zcash.Encoding.Fields.Span) :
    (span.extract raw).size ≤ span.length := by
  simp only [Zcash.Encoding.Fields.Span.extract, Zcash.Encoding.Fields.Span.length,
    ByteArray.size_extract]
  omega

private theorem sum_twenty {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map (fun x => 20 * f x)).sum = 20 * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem transaction_bounds (raw : ByteArray) (ordinal : Nat) (view : Supported.View)
    (previous : List Output) :
    (transaction raw ordinal view previous).legacy ≤ 20 * (inputBytes view.inputs + outputBytes view.outputs) ∧
    (transaction raw ordinal view previous).additional ≤ 20 * inputBytes view.inputs := by
  let spent := previous.toArray
  have inputLegacy := sum_mapIdx_le view.inputs
    (fun _ wire => count .legacy (wire.scriptSig.extract raw))
    (fun wire => 20 * wire.scriptSig.length)
    (by intro i wire; have h := count_bound .legacy (wire.scriptSig.extract raw)
        have sz := extract_length raw wire.scriptSig; omega)
  have inputAdditional := sum_mapIdx_le view.inputs
    (fun i wire => (((if ordinal = 0 then none else
      spent[i]?.bind fun output => p2sh (wire.scriptSig.extract raw) output.scriptPubKey)).map Redeem.count).getD 0)
    (fun wire => 20 * wire.scriptSig.length)
    (by
      intro i wire
      have sz := extract_length raw wire.scriptSig
      by_cases zero : ordinal = 0
      · simp [zero]
      · simp only [zero, ite_false]
        cases found : spent[i]? with
        | none => simp [found]
        | some output =>
          simp only [found, Option.bind_some]
          have h := redeem_count_le_unlock (wire.scriptSig.extract raw) output.scriptPubKey
          omega)
  have outputLegacy := sum_map_le view.outputs
    (fun wire => count .legacy (wire.scriptPubKey.extract raw))
    (fun wire => 20 * wire.scriptPubKey.length)
    (by intro wire; have h := count_bound .legacy (wire.scriptPubKey.extract raw)
        have sz := extract_length raw wire.scriptPubKey; omega)
  simp only [sum_twenty] at inputLegacy inputAdditional outputLegacy
  simp only [transaction, TransactionCount.legacy, TransactionCount.additional,
    map_mapIdx, InputCount.additional, List.map_map, Function.comp_apply]
  change (view.inputs.mapIdx (fun _ wire => count .legacy (wire.scriptSig.extract raw))).sum +
    (view.outputs.map (fun wire => count .legacy (wire.scriptPubKey.extract raw))).sum ≤
      20 * (inputBytes view.inputs + outputBytes view.outputs) ∧
    (view.inputs.mapIdx (fun i wire => (((if ordinal = 0 then none else
      spent[i]?.bind fun output => p2sh (wire.scriptSig.extract raw) output.scriptPubKey)).map Redeem.count).getD 0)).sum ≤
      20 * inputBytes view.inputs
  simp only [inputBytes, outputBytes]
  omega

/-- Pre-limit arithmetic over the actual constructed plan and exact supported
block frame. No receipt, interpreter, or consensus-sigop-limit premise occurs. -/
theorem pre_limit_bound {raw : ByteArray} {view : Zcash.Block.Supported.View}
    {contexts : List (List Output)} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view
      ⟨raw, raw.size, raw.size⟩)
    (built : build raw view.transactions contexts = some plan) :
    plan.legacy ≤ 20 * (blockInputBytes view.transactions + blockOutputBytes view.transactions) ∧
    (plan.transactions.map TransactionCount.additional).sum ≤ 20 * blockInputBytes view.transactions ∧
    plan.total ≤ 20 * (2 * blockInputBytes view.transactions + blockOutputBytes view.transactions) ∧
    blockInputBytes view.transactions + blockOutputBytes view.transactions ≤ raw.size ∧
    plan.total ≤ 40 * raw.size := by
  unfold build at built
  split at built <;> try contradiction
  rename_i lengths
  dsimp only at built
  split at built <;> try contradiction
  cases built
  have legacy := sum_mapIdx_le (view.transactions.zip contexts)
    (fun i pair => (transaction raw i pair.1 pair.2).legacy)
    (fun pair => 20 * (inputBytes pair.1.inputs + outputBytes pair.1.outputs))
    (fun i pair => (transaction_bounds raw i pair.1 pair.2).1)
  have extra := sum_mapIdx_le (view.transactions.zip contexts)
    (fun i pair => (transaction raw i pair.1 pair.2).additional)
    (fun pair => 20 * inputBytes pair.1.inputs)
    (fun i pair => (transaction_bounds raw i pair.1 pair.2).2)
  have left : ((view.transactions.zip contexts).map Prod.fst) = view.transactions :=
    List.map_fst_zip (by omega)
  simp only [map_mapIdx, sum_twenty] at legacy extra
  have sums : ((view.transactions.zip contexts).map
      (fun pair => inputBytes pair.1.inputs + outputBytes pair.1.outputs)).sum =
      blockInputBytes view.transactions + blockOutputBytes view.transactions := by
    have generic : ∀ (xs : List (Supported.View × List Output)),
        (xs.map (fun p => inputBytes p.1.inputs + outputBytes p.1.outputs)).sum =
        (xs.map (fun p => inputBytes p.1.inputs)).sum +
          (xs.map (fun p => outputBytes p.1.outputs)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [generic]
    have hi := congrArg (fun xs => (xs.map (fun v => inputBytes v.inputs)).sum) left
    have ho := congrArg (fun xs => (xs.map (fun v => outputBytes v.outputs)).sum) left
    simp only [List.map_map] at hi ho
    change ((view.transactions.zip contexts).map
      (fun p => inputBytes p.1.inputs)).sum = blockInputBytes view.transactions at hi
    change ((view.transactions.zip contexts).map
      (fun p => outputBytes p.1.outputs)).sum = blockOutputBytes view.transactions at ho
    omega
  have sumsInput : ((view.transactions.zip contexts).map
      (fun pair => inputBytes pair.1.inputs)).sum = blockInputBytes view.transactions := by
    have hi := congrArg (fun xs => (xs.map (fun v => inputBytes v.inputs)).sum) left
    simp only [List.map_map] at hi
    exact hi
  rw [sums] at legacy
  rw [sumsInput] at extra
  have fields := block_fields_bound wire
  simp only [Plan.legacy, Plan.total, map_mapIdx] at *
  omega

/-- Width safety for a size-admissible exact source block, before any receipt
completion or sigop-limit decision. Foreign result correctness is separate. -/
theorem pre_limit_transport {raw : ByteArray} {view : Zcash.Block.Supported.View}
    {contexts : List (List Output)} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view
      ⟨raw, raw.size, raw.size⟩)
    (built : build raw view.transactions contexts = some plan)
    (size : raw.size ≤ maxBlockBytes) :
    plan.total ≤ 80000000 ∧ plan.total < 2 ^ 32 ∧ plan.total < 2 ^ 64 :=
  numeric_transport _ _ (pre_limit_bound wire built).2.2.2.2 size

/-- A receipt bound follows only for replies agreeing with this source plan;
it does not assert that a foreign provider returned such a reply. -/
theorem pre_limit_receipt_transport {raw : ByteArray} {view : Zcash.Block.Supported.View}
    {contexts : List (List Output)} {plan : Plan} {receipts : List Receipt}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view
      ⟨raw, raw.size, raw.size⟩)
    (built : build raw view.transactions contexts = some plan)
    (size : raw.size ≤ maxBlockBytes) (source : Replies plan receipts)
    (receipt : Receipt) (member : receipt ∈ receipts) :
    receipt.sigops ≤ 80000000 ∧ receipt.sigops < 2 ^ 32 ∧ receipt.sigops < 2 ^ 64 := by
  have bound : receipt.sigops ≤ (receipts.map Receipt.sigops).sum := by
    clear source wire built size
    induction receipts with
    | nil => simp at member
    | cons head tail ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp member with rfl | later
      · omega
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  rw [source.sum] at bound
  have transport := pre_limit_transport wire built size
  omega

theorem transport_bound {plan : Plan} {receipts : List Receipt} (source : Replies plan receipts)
    (limit : plan.total ≤ maxBlockSigops) (r : Receipt) (mem : r ∈ receipts) : r.sigops < 2 ^ 32 := by
  have bound : r.sigops ≤ (receipts.map Receipt.sigops).sum := by
    clear source limit
    induction receipts with
    | nil => simp at mem
    | cons head tail ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | later
      · omega
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  rw [source.sum] at bound
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound limit) (by decide)

end Zcash.Validation.Historical.Sigops
