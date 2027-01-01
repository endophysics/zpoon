module

public import Zcash.Runtime.Historical.WorkerCompletionTreeSource
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Validation.Historical.NoteTreeReadbackProofs
public import Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
public import Zcash.Transaction.V4.LayoutProofs
public import Zcash.Pools.Sapling.WireV5.ExtentProofs
public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Validation.Historical Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Transaction

private theorem orchardWidth {a b : Cursor} {view : Orchard.WireV5.View}
    (wire : Orchard.WireV5.ViewWireSpec a view b) : 820 * view.actions.length ≤ b.position - a.position := by
  have width := wire.position_eq_width
  have tail := wire.2.2.choose_spec.2
  cases actions : view.actions <;> cases auth : view.tail <;> simp [actions, auth] at width tail ⊢
  omega

private theorem frontWidths {a b : Cursor} {view : V5.View} (wire : V5.FrontWireSpec a view b) :
    756 * view.sapling.outputs.length ≤ b.position - a.position ∧
    820 * view.orchard.actions.length ≤ b.position - a.position := by
  obtain ⟨_, _, _, envelopeEnd, envelope, body⟩ := wire
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have e := envelope.advances.position_le
  have br := (V5.wordConsumes branch).advances.position_le
  have l := (V5.wordConsumes lock).advances.position_le
  have ex := (V5.wordConsumes expiry).advances.position_le
  have i := (inputs.advances Transparent.Wire.inputWireMinimum).position_le
  have o := (outputs.advances Transparent.Wire.outputWireMinimum).position_le
  have oNext := orchard.advances.position_le
  have sNext := sapling.advances.position_le
  have sw := sapling.wire_length
  rw [Span.length, sapling.1, sapling.2.1, Sapling.WireV5.encodedSize] at sw
  have ow := orchardWidth orchard
  omega

private abbrev SaplingRows (view : Supported.View) := SaplingTreeOccurrences.outputs view
private abbrev ActionRows := NoteTreeOccurrences.wireCommitments

private theorem v5Count (v : V5.View) : (ActionRows .orchard (.v5 v)).length ≤ v.orchard.actions.length := by
  cases tail : v.orchard.tail <;> simp [NoteTreeOccurrences.wireCommitments, NoteTreeOccurrences.selected,
    NoteTreeOccurrences.component, tail, bind, Option.bind, pure]

private theorem v6Counts (v : V6.View) :
    (ActionRows .orchard (.v6 v)).length ≤ v.orchard.actions.length ∧
      (ActionRows .ironwood (.v6 v)).length ≤ v.ironwood.actions.length := by
  constructor
  · cases tail : v.orchard.tail <;> simp [NoteTreeOccurrences.wireCommitments, NoteTreeOccurrences.selected,
      NoteTreeOccurrences.component, tail, bind, Option.bind, pure]
  · cases tail : v.ironwood.tail <;> simp [NoteTreeOccurrences.wireCommitments, NoteTreeOccurrences.selected,
      NoteTreeOccurrences.component, tail, bind, Option.bind, pure]

private theorem transactionWidths {a b : Cursor} {view : Supported.View}
    (wire : Supported.ViewWireSpec a view b) :
    756 * (SaplingRows view).length ≤ view.span.length ∧
    820 * ((ActionRows .orchard view).length + (ActionRows .ironwood view).length) ≤ view.span.length := by
  cases view with
  | legacy | v3 => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | v4 v =>
    have extent := Zcash.Transaction.V4.ViewWireSpec.wire_length wire
    change 756 * (v.saplingOutputs.map _).length ≤ v.span.length ∧ 0 ≤ v.span.length
    simp only [List.length_map]
    exact ⟨by omega, Nat.zero_le _⟩
  | v5 v =>
    obtain ⟨bytes, first, last, mid, env, _, body⟩ := wire
    have ⟨s, o⟩ := frontWidths (show V5.FrontWireSpec a v b from ⟨bytes, first, last, mid, env, body⟩)
    have count := v5Count v
    change 756 * (v.sapling.outputs.map _).length ≤ v.span.length ∧
      820 * ((ActionRows .orchard (.v5 v)).length + 0) ≤ v.span.length
    simp only [List.length_map, Span.length, first, last]
    omega
  | v6 v =>
    obtain ⟨middle, front, ironwood⟩ := Zcash.Transaction.V6.ViewWireSpec.pool_source wire
    have ⟨s, o⟩ := frontWidths front
    have left := front.advances.position_le
    have right := ironwood.advances.position_le
    have i := orchardWidth ironwood
    have ⟨oCount, iCount⟩ := v6Counts v
    change 756 * (v.sapling.outputs.map _).length ≤ v.span.length ∧
      820 * ((ActionRows .orchard (.v6 v)).length + (ActionRows .ironwood (.v6 v)).length) ≤ v.span.length
    have first := Zcash.Transaction.V6.ViewWireSpec.start_eq wire
    have last := Zcash.Transaction.V6.ViewWireSpec.stop_eq wire
    simp only [List.length_map, Span.length]
    change v.span.start = a.position at first
    change v.span.stop = b.position at last
    rw [first, last]
    change 820 * v.orchard.actions.length ≤ middle.position - a.position at o
    change 756 * v.sapling.outputs.length ≤ middle.position - a.position at s
    omega

private theorem coversWidth {start spans stop} (covers : Zcash.Block.Framing.Covers start spans stop) :
    (spans.map Span.length).sum = stop - start ∧ start ≤ stop := by
  induction covers with
  | nil => simp
  | cons positive _ ih =>
    simp only [List.map_cons, List.sum_cons, Span.length, ih.1]
    exact ⟨by omega, by omega⟩

private theorem transactionWidthsAll (xs : List Supported.View)
    (wire : ∀ v ∈ xs, Supported.ViewWireSpec v.cursor v v.next) :
    756 * (xs.flatMap SaplingRows).length ≤ (xs.map fun v => v.span.length).sum ∧
    820 * ((xs.flatMap (ActionRows .orchard)).length + (xs.flatMap (ActionRows .ironwood)).length) ≤
      (xs.map fun v => v.span.length).sum := by
  induction xs with
  | nil => simp
  | cons v rest ih =>
    obtain ⟨oneSapling, oneAction⟩ := transactionWidths (wire v List.mem_cons_self)
    obtain ⟨tailSapling, tailAction⟩ := ih (fun x mem => wire x (List.mem_cons_of_mem _ mem))
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact ⟨by omega, by omega⟩

private theorem flatLength (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = (xs.map fun a => (f a).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The guarded note-tree count limits follow from independent fixed-width
records in the admitted block, not from either staged tree's acceptance.
The prepared counts are exactly the aggregates of the original DTO fold. -/
theorem treeExtents {sha hash cursor proj prep}
    (source : MixedBlockProjection.Source sha hash cursor proj) (binding : prep.block = proj.block)
    (counts : SourcePreparedFold prep.before prep.block prep) :
    820 * (prep.orchardCommitments + prep.ironwoodCommitments) ≤ proj.block.rawSize ∧
      756 * prep.saplingCommitments ≤ proj.block.rawSize := by
  obtain ⟨plan, txs, wire, framed, role, rfl⟩ := source
  have ⟨sapling, action⟩ := transactionWidthsAll plan.view.transactions (fun v mem =>
    (wire.transaction_at (List.getElem?_of_mem mem).choose_spec).1)
  have spans := (coversWidth wire.coverage).1
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at spans
  have rawSize : prep.block.rawSize = plan.view.span.stop - plan.view.span.start := by
    rw [binding]
    change (BlockProjection.originalBlockBytes plan.view).size = _
    rw [BlockProjection.originalBlockBytes_eq wire, ByteArray.size_extract, wire.2.1, wire.2.2.1]
    change min cursor.limit cursor.bytes.size - cursor.position = cursor.limit - cursor.position
    rw [Nat.min_eq_left wire.advances.1.2]
  have size := congrArg List.length (SaplingTreeOccurrences.transactionSource_commitments role)
  rw [framed] at size
  simp only [flatLength, List.length_map] at size
  have ac (pool : NoteTreeOccurrences.Pool) :=
    congrArg List.length (NoteTreeOccurrences.transactionSource_commitments pool role)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s, o, i⟩ := counts
  rw [binding] at s o i
  change prep.saplingCommitments = (txs.map fun tx => tx.saplingCommitments.length).sum at s
  change prep.orchardCommitments = (txs.map fun tx => Orchard.Historical.actionCount tx.orchard).sum at o
  change prep.ironwoodCommitments = (txs.map fun tx => Orchard.Historical.actionCount tx.ironwood).sum at i
  have exactCount (pool : NoteTreeOccurrences.Pool) :
      (plan.view.transactions.flatMap (ActionRows pool)).length =
        (txs.map (fun tx => Orchard.Historical.actionCount (NoteTreeOccurrences.transactionBundle pool tx))).sum := by
    have eq := ac pool
    rw [framed, flatLength (NoteTreeOccurrences.transactionCommitments pool)] at eq
    rw [eq]
    congr 1
    apply List.map_congr_left
    intro tx _
    unfold NoteTreeOccurrences.transactionCommitments NoteTreeOccurrences.bundleCommitments Orchard.Historical.actionCount
    cases NoteTreeOccurrences.transactionBundle pool tx <;> simp
  rw [exactCount .orchard, exactCount .ironwood] at action
  change 820 * ((txs.map fun tx => Orchard.Historical.actionCount tx.orchard).sum +
    (txs.map fun tx => Orchard.Historical.actionCount tx.ironwood).sum) ≤ _ at action
  rw [← o, ← i] at action
  have usedSapling : (plan.view.transactions.flatMap SaplingRows).length = prep.saplingCommitments := by
    rw [flatLength, s]
    exact size
  rw [usedSapling] at sapling
  rw [← binding]
  omega

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
