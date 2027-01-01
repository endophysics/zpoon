module

public import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
public import Zcash.Validation.Historical.ScriptSigningSizes
public import Zcash.Transaction.V6.LayoutProofs
public import Zcash.Transaction.Digest.V5.EffectsProofs
public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs
import all Zcash.Transaction.Digest.V5.EffectsExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools Zcash.Validation.Historical
open Zcash.Primitives Zcash.Transaction.Digest.V5 Zcash.Transaction.Digest.V5.Staged
open MixedBlockCommitments.Staged
open Zcash.Transaction.V5 (wordConsumes)
open MixedBlockProjection (Plan PlannedTransaction)

/- Total logical preimage bytes across the dependency tree, counting each
child digest at its parent. This bound is independent of frontier scheduling. -/
mutual
  def Work.payload : Work → Nat
    | .done .. => 0
    | .hash _ _ a cs b => a.size + 32 * cs.length + b.size + payloads cs
  termination_by structural w => w

  def Work.payloads : List Work → Nat
    | [] => 0
    | w :: ws => payload w + payloads ws
  termination_by structural ws => ws
end

private theorem fold_width {α : Type} (write : ByteArray → α → ByteArray) (width : α → Nat)
    (rows : List α) (init : ByteArray)
    (each : ∀ a row, row ∈ rows → (write a row).size ≤ a.size + width row) :
    (rows.foldl write init).size ≤ init.size + (rows.map width).sum := by
  induction rows generalizing init with
  | nil => simp
  | cons row rest ih =>
    have first := each init row (by simp)
    have tail := ih (write init row) (fun a r m => each a r (by simp [m]))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

private theorem counted_bytes {α : Type} {element : Cursor → α → Cursor → Prop}
    {c n : Cursor} {rows : List α} (wire : CountedSpec element c rows n)
    (changeAt : ∀ {a r b}, element a r b → a.AdvancesAtLeast b 0)
    (width : α → Nat) (widthAt : ∀ {a r b}, element a r b → width r ≤ b.position - a.position) :
    (rows.map width).sum ≤ n.position - c.position := by
  obtain ⟨k, start, count, _, steps⟩ := wire
  have advance := count.consumes.advances.position_le
  have sum {k} {a b : Cursor} {rows} (steps : Steps element k a rows b) :
      a.position + (rows.map width).sum ≤ b.position := by
    induction steps with
    | nil => simp
    | cons first _ ih =>
      have lo := (changeAt first).position_le
      have sz := widthAt first
      simp only [List.map_cons, List.sum_cons]
      omega
  have := sum steps
  omega

private theorem widthSum_compact {α : Type} {element : Cursor → α → Cursor → Prop}
    {c n : Cursor} {rows : List α} (wire : CountedSpec element c rows n)
    {minimum : Nat} (minWire : ElementMinimum minimum element) (width : α → Nat)
    (widthAt : ∀ {a r b}, element a r b → width r ≤ b.position - a.position)
    (backing : c.bytes.size ≤ 2000000) : (rows.map width).sum ≤ 2000000 := by
  have adv := wire.advances minWire
  have reduced : ElementMinimum 0 element := by
    intro a r b h
    have step := minWire h
    exact ⟨step.1, step.2.1, step.2.2.1, by have := step.2.2.2.1; omega, step.2.2.2.2⟩
  have extent := counted_bytes wire (fun h => reduced h) width widthAt
  have endBound := Nat.le_trans adv.2.2.2.2 adv.1.2
  omega

private theorem foldSmall {α : Type} (write : ByteArray → α → ByteArray) (width : Nat) (rows : List α)
    (each : ∀ a row, row ∈ rows → (write a row).size ≤ a.size + width) :
    (rows.foldl write ByteArray.empty).size ≤ width * rows.length := by
  simpa only [ByteArray.size_empty, Nat.zero_add] using
    ScriptSigningSizes.fold_bytes write width rows each ByteArray.empty

private theorem counted_count {α : Type} {element : Cursor → α → Cursor → Prop}
    {c n : Cursor} {rows : List α} (wire : CountedSpec element c rows n)
    {minimum : Nat} (minWire : ElementMinimum minimum element) (backing : c.bytes.size ≤ 2000000) :
    minimum * rows.length ≤ 2000000 := by
  have rowsBound := widthSum_compact wire minWire (fun _ => minimum)
    (fun h => by have := (minWire h).2.2.2.1; omega) backing
  have eq : (rows.map (fun _ => minimum)).sum = minimum * rows.length := by
    clear rowsBound wire
    induction rows with
    | nil => simp
    | cons row rest ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  rwa [eq] at rowsBound

private theorem join_size (fields : List ByteArray) (init : ByteArray) :
    (fields.foldl ByteArray.fastAppend init).size = init.size + (fields.map ByteArray.size).sum := by
  induction fields generalizing init with
  | nil => simp
  | cons field rest ih =>
    simp [ih, ByteArray.fastAppend_eq, ByteArray.size_append, Nat.add_assoc]

private theorem extract_width (raw : ByteArray) (s : Span) : (s.extract raw).size ≤ s.length := by
  simp only [Span.extract, Span.length, ByteArray.size_extract]
  omega

private theorem slice_width (raw : ByteArray) (start width : Nat) :
    (raw.extract start (start + width)).size ≤ width := by
  rw [ByteArray.size_extract]
  omega

private theorem input_width {c n : Cursor} {row : Zcash.Transaction.Transparent.Wire.InputView}
    (h : Zcash.Transaction.Transparent.Wire.InputWireSpec c row n) :
    n.position = c.position + 40 + compactSizeWidth row.scriptSig.length + row.scriptSig.length := by
  obtain ⟨_, _, _, ⟨_, hash, _⟩, ⟨_, index, _⟩, script, ⟨_, sequence, _⟩⟩ := h
  have eh := hash.1.position_eq
  have ei := index.1.position_eq
  have es := script.position_eq_width
  have en := sequence.1.position_eq
  omega

private theorem output_width {c n : Cursor} {row : Zcash.Transaction.Transparent.Wire.OutputView}
    (h : Zcash.Transaction.Transparent.Wire.OutputWireSpec c row n) :
    n.position = c.position + 8 + compactSizeWidth row.scriptPubKey.length + row.scriptPubKey.length := by
  obtain ⟨_, amount, script⟩ := h
  have ea := amount.1.position_eq
  have es := script.position_eq_width
  dsimp only at es
  omega

private theorem script_field_size (bytes : ByteArray) (span : Span) :
    (Fields.transparentScriptField bytes span).size ≤ 9 + span.length := by
  have h := extract_width bytes span
  have w := ScriptSigningSizes.compact_width (span.extract bytes).size
  simp only [Fields.transparentScriptField, appendVarBytes_size, ByteArray.size_empty]
  omega

private theorem scripts_size {c n : Cursor} {rows : List Zcash.Transaction.Transparent.Wire.InputView}
    (h : CountedSpec Zcash.Transaction.Transparent.Wire.InputWireSpec c rows n)
    (small : c.bytes.size ≤ 2000000) (raw : ByteArray) :
    ((rows.map (fun r => Fields.transparentScriptField raw r.scriptSig)).foldl
      ByteArray.fastAppend ByteArray.empty).size ≤ 2000000 := by
  rw [join_size, ByteArray.size_empty, Nat.zero_add, List.map_map]
  apply widthSum_compact h Zcash.Transaction.Transparent.Wire.inputWireMinimum _ _ small
  intro a r b wire
  have sz := script_field_size raw r.scriptSig
  have position := input_width wire
  dsimp only [Function.comp_apply]
  omega

private theorem outputs_size {c n : Cursor} {rows : List Zcash.Transaction.Transparent.Wire.OutputView}
    (h : CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec c rows n)
    (small : c.bytes.size ≤ 2000000) (raw : ByteArray) :
    (outputsMessage raw rows).size ≤ 4000000 := by
  have extent := widthSum_compact h Zcash.Transaction.Transparent.Wire.outputWireMinimum
    (fun r => 8 + compactSizeWidth r.scriptPubKey.length + r.scriptPubKey.length)
    (fun wire => by have := output_width wire; omega) small
  have count := counted_count h Zcash.Transaction.Transparent.Wire.outputWireMinimum small
  have body := fold_width (appendOutput raw)
    (fun r => 17 + r.scriptPubKey.length) rows ByteArray.empty (by
      intro a r _
      have payload := extract_width raw r.scriptPubKey
      have framing := ScriptSigningSizes.compact_width (r.scriptPubKey.extract raw).size
      simp only [appendOutput, appendVarBytes_size, appendI64_size]
      omega)
  have terms : (rows.map (fun r => 17 + r.scriptPubKey.length)).sum ≤
      (rows.map (fun r => 8 + compactSizeWidth r.scriptPubKey.length + r.scriptPubKey.length)).sum +
        9 * rows.length := by
    clear body extent count h
    induction rows with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  change (outputsMessage raw rows).size ≤ _ at body
  simp only [ByteArray.size_empty, Nat.zero_add] at body
  change 9 * rows.length ≤ 2000000 at count
  omega

private theorem v5_spend_widths (rows : List Sapling.WireV5.Spend.View)
    (count : 96 * rows.length ≤ 2000000) (anchor : Zcash.Types.Hash32) :
    (saplingSpendCompactMessage rows).size ≤ 2000000 ∧
      (saplingSpendNoncompactMessage anchor rows).size ≤ 2000000 ∧
      (Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage rows).size ≤ 2000000 := by
  unfold saplingSpendCompactMessage saplingSpendNoncompactMessage
    Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.le_trans (foldSmall _ 96 _ ?_) count <;>
    intro a row _ <;>
    simp [appendHash, ByteArray.fastAppend_eq, ByteArray.size_append,
      Zcash.Types.Hash32.toWireBytes_size]

private theorem sapling_output_widths {c n : Cursor} {rows : List Sapling.WireV5.Output.View}
    (wire : CountedSpec Sapling.WireV5.Output.ViewWireSpec c rows n)
    (small : c.bytes.size ≤ 2000000) (raw : ByteArray) :
    (saplingOutputCompactMessage raw rows).size ≤ 2000000 ∧
      (saplingOutputMemoMessage raw rows).size ≤ 2000000 ∧
      (saplingOutputNoncompactMessage raw rows).size ≤ 2000000 := by
  have count := counted_count wire Sapling.WireV5.Output.elementMinimum small
  have outWidth (row : Sapling.WireV5.Output.View) (hit : row ∈ rows) :
      row.outCiphertextSpan.length = 80 := by
    obtain ⟨first,last,shape,_⟩ := wire.member_range Sapling.WireV5.Output.elementMinimum hit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,out⟩ := shape
    exact bytesSpec_length out
  unfold saplingOutputCompactMessage saplingOutputMemoMessage saplingOutputNoncompactMessage
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.le_trans (foldSmall _ 756 _ ?_) count <;>
    intro a row hit <;>
    simp only [appendHash, ByteArray.fastAppend_eq, ByteArray.size_append,
      Zcash.Types.Hash32.toWireBytes_size]
  · have := slice_width raw row.encCiphertextSpan.start 52
    omega
  · have := slice_width raw (row.encCiphertextSpan.start + 52) 512
    rw [show row.encCiphertextSpan.start + 52 + 512 = row.encCiphertextSpan.start + 564 by omega] at this
    omega
  · have part := slice_width raw (row.encCiphertextSpan.start + 564) 16
    rw [show row.encCiphertextSpan.start + 564 + 16 = row.encCiphertextSpan.start + 580 by omega] at part
    have tail := extract_width raw row.outCiphertextSpan
    change (raw.extract row.outCiphertextSpan.start row.outCiphertextSpan.stop).size ≤ _ at tail
    rw [outWidth row hit] at tail
    omega

private theorem action_widths {c n : Cursor} {rows : List Orchard.WireV5.Action.View}
    (wire : CountedSpec Orchard.WireV5.Action.ViewWireSpec c rows n)
    (small : c.bytes.size ≤ 2000000) (raw : ByteArray) :
    (orchardActionCompactMessage raw rows).size ≤ 2000000 ∧
      (orchardActionMemoMessage raw rows).size ≤ 2000000 ∧
      (orchardActionNoncompactMessage raw rows).size ≤ 2000000 := by
  have count := counted_count wire Orchard.WireV5.Action.elementMinimum small
  have outWidth (row : Orchard.WireV5.Action.View) (hit : row ∈ rows) :
      row.outCiphertext.length = 80 := by
    obtain ⟨first,last,shape,_⟩ := wire.member_range Orchard.WireV5.Action.elementMinimum hit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := shape
    exact bytesSpec_length out
  unfold orchardActionCompactMessage orchardActionMemoMessage orchardActionNoncompactMessage
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.le_trans (foldSmall _ 820 _ ?_) count <;>
    intro a row hit <;>
    simp only [appendHash, ByteArray.fastAppend_eq, ByteArray.size_append,
      Zcash.Types.Hash32.toWireBytes_size]
  · have := slice_width raw row.encCiphertext.start 52
    omega
  · have := slice_width raw (row.encCiphertext.start + 52) 512
    rw [show row.encCiphertext.start + 52 + 512 = row.encCiphertext.start + 564 by omega] at this
    omega
  · have part := slice_width raw (row.encCiphertext.start + 564) 16
    rw [show row.encCiphertext.start + 564 + 16 = row.encCiphertext.start + 580 by omega] at part
    have tail := extract_width raw row.outCiphertext
    change (raw.extract row.outCiphertext.start row.outCiphertext.stop).size ≤ _ at tail
    rw [outWidth row hit] at tail
    omega

private theorem prevseq_widths (rows : List Zcash.Transaction.Transparent.Wire.InputView)
    (count : 41 * rows.length ≤ 2000000) :
    (prevoutsMessage rows).size ≤ 2000000 ∧ (sequenceMessage rows).size ≤ 2000000 := by
  unfold prevoutsMessage sequenceMessage
  refine ⟨?_,?_⟩ <;> refine Nat.le_trans (foldSmall _ 41 _ ?_) count <;>
    intro a row _ <;> simp [appendOutPoint, appendHash, appendUInt32, appendLE_size,
      ByteArray.fastAppend_eq, ByteArray.size_append, Zcash.Types.Hash32.toWireBytes_size]

private theorem sum_sized (xs : List ByteArray) (k : Nat) (h : ∀ x ∈ xs, x.size = k) :
    (xs.map ByteArray.size).sum = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.mul_succ, Nat.add_comm]

private theorem sapling_auth {c n : Cursor} {view : Sapling.WireV5.View}
    (wire : Sapling.WireV5.ViewWireSpec c view n) (small : c.bytes.size ≤ 2000000) :
    ((view.spendProofs.map (·.extract c.bytes) ++ view.spendAuthSigs.map (·.extract c.bytes) ++
      view.outputProofs.map (·.extract c.bytes) ++ view.bindingSig.toList.map (·.extract c.bytes)).foldl
      ByteArray.fastAppend ByteArray.empty).size ≤ 8000064 := by
  have wf := wire.materialize_wellFormed
  obtain ⟨_,_,_,_,proofCount,sigCount,outCount,proofSize,sigSize,outSize,bindingSize,_⟩ := wf
  have caps := wire
  obtain ⟨_,_,_,_,spends,outputs,_⟩ := caps
  have spendCap := counted_count spends Sapling.WireV5.Spend.elementMinimum small
  have sourceBytes := (spends.advances Sapling.WireV5.Spend.elementMinimum).2.1
  have outCap := counted_count outputs Sapling.WireV5.Output.elementMinimum (sourceBytes.symm ▸ small)
  have proof := sum_sized _ _ proofSize
  have sig := sum_sized _ _ sigSize
  have out := sum_sized _ _ outSize
  simp only [Sapling.WireV5.View.materialize, List.length_map] at proofCount sigCount outCount
  change 96 * view.spends.length ≤ 2000000 at spendCap
  change 756 * view.outputs.length ≤ 2000000 at outCap
  simp only [Sapling.WireV5.View.materialize, List.length_map, Sapling.WireV5.proofBytes,
    Sapling.WireV5.spendAuthSigBytes] at proof sig out
  have binding : (List.map ByteArray.size (List.map (·.extract c.bytes) view.bindingSig.toList)).sum ≤ 64 := by
    cases hv : view.bindingSig with
    | none => simp
    | some field =>
      simp only [Sapling.WireV5.View.materialize, hv, Option.map_some,
        Sapling.WireV5.OptionalSized, Sapling.WireV5.bindingSigBytes] at bindingSize
      simp [bindingSize]
  rw [join_size]
  simp only [List.map_append, List.sum_append, ByteArray.size_empty, Nat.zero_add, proof,sig,out]
  omega

private theorem action_auth {c n : Cursor} {view : Orchard.WireV5.View}
    (wire : Orchard.WireV5.ViewWireSpec c view n) (small : c.bytes.size ≤ 2000000) :
    ((match view.tail with
      | none => []
      | some t => t.proof.extract c.bytes ::
          t.actionSigs.map (fun s : Span => s.extract c.bytes) ++ [t.bindingSig.extract c.bytes]).foldl
            ByteArray.fastAppend ByteArray.empty).size ≤ 4000064 := by
  have caps := wire
  obtain ⟨_,_,after,actions,tails⟩ := caps
  have width := counted_count actions Orchard.WireV5.Action.elementMinimum small
  change 820 * view.actions.length ≤ 2000000 at width
  cases ht : view.tail with
  | none => simp
  | some t =>
    have tail : Orchard.WireV5.Tail.ViewWireSpec view.actions.length after t n := by
      cases ha : view.actions with
      | nil => simp [ht, ha] at tails
      | cons a as => simpa [ht, ha] using tails
    have same := (actions.advances Orchard.WireV5.Action.elementMinimum).2.1
    have wf := tail.materialize_wellFormed
    rw [same] at wf
    obtain ⟨_,_,count,each,binding⟩ := wf
    have all {xs : List ByteArray} (h : Orchard.WireV5.ListAll (fun s => s.size = Orchard.WireV5.Tail.actionSigBytes) xs) :
        ∀ x ∈ xs, x.size = Orchard.WireV5.Tail.actionSigBytes := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact h.1
        · exact ih h.2 x tail
    have sig := sum_sized _ _ (all each)
    simp only [Orchard.WireV5.Tail.View.materialize, List.length_map,
      Orchard.WireV5.Tail.actionSigBytes] at sig count
    change (t.bindingSig.extract c.bytes).size = 64 at binding
    have body := ScriptSigningSizes.extract_bound c.bytes t.proof.start t.proof.stop
    change (t.proof.extract c.bytes).size ≤ c.bytes.size at body
    simp only [join_size, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_nil, List.sum_nil, Nat.add_zero, ByteArray.size_empty, Nat.zero_add, sig, binding]
    omega

private def Rated (node : Node) (total : Nat) : Prop :=
  WithinLimit node ∧ Work.payload (compile node) ≤ total

@[simp] private theorem compileChildren_length (ns : List Node) : (compileChildren ns).length = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [compileChildren, ih]

@[simp] private theorem fitsChildren_iff (ns : List Node) :
    Work.FitsChildren Blake2b256.Batch.maxInputBytes (compileChildren ns) ↔
      ∀ n ∈ ns, WithinLimit n := by
  induction ns with
  | nil => simp [compileChildren, Work.FitsChildren]
  | cons n ns ih => simp [compileChildren, Work.FitsChildren, ih, WithinLimit]

@[simp] private theorem leaf_rated {s p msg cap} :
    Rated (.leaf s p msg) cap ↔ msg.size ≤ Blake2b256.Batch.maxInputBytes ∧ msg.size ≤ cap := by
  simp [Rated, Node.leaf, WithinLimit, compile, compileChildren, Work.Fits, Work.FitsChildren,
    Work.payload, Work.payloads, ByteArray.size_empty]

@[simp] private theorem within_leaf {s p msg cap} :
    WithinLimit (.leaf s p msg) cap ↔ msg.size ≤ cap := by
  simp [Node.leaf, WithinLimit, compile, compileChildren, Work.Fits, Work.FitsChildren,
    ByteArray.size_empty]

@[simp] private theorem payload_leaf {s p msg} : Work.payload (compile (.leaf s p msg)) = msg.size := by
  simp [Node.leaf, compile, compileChildren, Work.payload, Work.payloads]

@[simp] private theorem parent_rated {s p cs suffix leading cap} :
    Rated (.parent s p cs suffix leading) cap ↔
      leading.size + 32 * cs.length + suffix.size ≤ Blake2b256.Batch.maxInputBytes ∧
        (∀ n ∈ cs, WithinLimit n) ∧
        leading.size + 32 * cs.length + suffix.size +
          Work.payloads (compileChildren cs) ≤ cap := by
  simp only [Rated, Node.parent, WithinLimit, compile, Work.Fits, Work.payload, compileChildren_length]
  rw [fitsChildren_iff, ← and_assoc]
  rfl

@[simp] private theorem payloads_nil : Work.payloads (compileChildren []) = 0 := rfl
@[simp] private theorem payloads_cons (n : Node) (ns : List Node) :
    Work.payloads (compileChildren (n :: ns)) =
      Work.payload (compile n) + Work.payloads (compileChildren ns) := rfl

private theorem ratedTransparent {a b c : Cursor} {view : Zcash.Transaction.V5.View}
    (ins : CountedSpec Zcash.Transaction.Transparent.Wire.InputWireSpec a view.inputs b)
    (outs : CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec b view.outputs c)
    (small : a.bytes.size ≤ 2000000) : Rated (transparentNode view) 8000096 := by
  have count := counted_count ins Zcash.Transaction.Transparent.Wire.inputWireMinimum small
  obtain ⟨prev, seq⟩ := prevseq_widths view.inputs count
  have out := outputs_size outs (by rw [(ins.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1]; exact small) view.bytes
  unfold transparentNode
  split
  · simp [Blake2b256.Batch.maxInputBytes]
  · simp [prevoutsNode, sequenceNode, outputsNode, Blake2b256.Batch.maxInputBytes] at *
    first | omega | done

private theorem rated_spends5 (view : Zcash.Transaction.V5.View)
    (count : 96 * view.sapling.spends.length ≤ 2000000) : Rated (saplingSpendsNode view) 4000064 := by
  cases hs : view.sapling.spends with
  | nil => simp [saplingSpendsNode, hs, Blake2b256.Batch.maxInputBytes]
  | cons a as =>
    cases ha : view.sapling.anchor with
    | none => simp [saplingSpendsNode, hs, ha, Blake2b256.Batch.maxInputBytes]
    | some pair =>
      obtain ⟨anchor, span⟩ := pair
      obtain ⟨c,n,_⟩ := v5_spend_widths (a :: as) (hs ▸ count) anchor
      simp [saplingSpendsNode, hs, ha, Blake2b256.Batch.maxInputBytes]
      omega

private theorem rated_spends6 (view : Zcash.Transaction.V6.View)
    (count : 96 * view.sapling.spends.length ≤ 2000000) :
    Rated (Zcash.Transaction.Digest.V6.saplingSpendsNode view) 4000064 := by
  cases hs : view.sapling.spends with
  | nil => simp [Zcash.Transaction.Digest.V6.saplingSpendsNode, hs, Blake2b256.Batch.maxInputBytes]
  | cons a as =>
    obtain ⟨c,_,n⟩ := v5_spend_widths (a :: as) (hs ▸ count) Zcash.Types.Hash32.zero
    simp [Zcash.Transaction.Digest.V6.saplingSpendsNode, hs,
      Zcash.Transaction.Digest.V6.saplingSpendCompactMessage, Zcash.Transaction.Digest.V6.Node.parent,
      Zcash.Transaction.Digest.V6.Node.leaf, Blake2b256.Batch.maxInputBytes]
    omega

private theorem rated_outputs (view : Zcash.Transaction.V5.View)
    (c : (saplingOutputCompactMessage view.bytes view.sapling.outputs).size ≤ 2000000)
    (m : (saplingOutputMemoMessage view.bytes view.sapling.outputs).size ≤ 2000000)
    (n : (saplingOutputNoncompactMessage view.bytes view.sapling.outputs).size ≤ 2000000) :
    Rated (saplingOutputsNode view) 6000096 := by
  unfold saplingOutputsNode
  split
  · simp [Blake2b256.Batch.maxInputBytes]
  · simp [Blake2b256.Batch.maxInputBytes] at *
    omega

private theorem ratedSapling5 (view : Zcash.Transaction.V5.View)
    (s : Rated (saplingSpendsNode view) 4000064) (o : Rated (saplingOutputsNode view) 6000096) :
    Rated (saplingNode view) 10000232 := by
  obtain ⟨sf,ss⟩ := s
  obtain ⟨ofit,os⟩ := o
  unfold saplingNode
  split
  · simp [Blake2b256.Batch.maxInputBytes]
  · split <;> simp [sf, ofit, appendI64_size] <;> simp [Blake2b256.Batch.maxInputBytes] <;> omega

private theorem ratedSapling6 (view : Zcash.Transaction.V6.View)
    (s : Rated (Zcash.Transaction.Digest.V6.saplingSpendsNode view) 4000064)
    (o : Rated (saplingOutputsNode view.common) 6000096) :
    Rated (Zcash.Transaction.Digest.V6.saplingNode view) 10000232 := by
  have same : Zcash.Transaction.Digest.V6.saplingOutputsNode view = saplingOutputsNode view.common := by
    unfold Zcash.Transaction.Digest.V6.saplingOutputsNode saplingOutputsNode
    rfl
  obtain ⟨sf,ss⟩ := s
  obtain ⟨ofit,os⟩ := o
  unfold Zcash.Transaction.Digest.V6.saplingNode
  rw [same]
  split
  · simp [Zcash.Transaction.Digest.V6.Node.leaf, Blake2b256.Batch.maxInputBytes]
  · split <;> simp [Zcash.Transaction.Digest.V6.Node.leaf, Zcash.Transaction.Digest.V6.Node.parent,
      sf, ofit, appendI64_size] <;> simp [Blake2b256.Batch.maxInputBytes] <;> omega

private theorem rated_action5 (view : Zcash.Transaction.V5.View)
    (c : (orchardActionCompactMessage view.bytes view.orchard.actions).size ≤ 2000000)
    (m : (orchardActionMemoMessage view.bytes view.orchard.actions).size ≤ 2000000)
    (n : (orchardActionNoncompactMessage view.bytes view.orchard.actions).size ≤ 2000000) :
    Rated (orchardNode view) 6000137 := by
  unfold orchardNode
  split
  · simp [Blake2b256.Batch.maxInputBytes]
  · simp [Blake2b256.Batch.maxInputBytes, appendLE_size, appendI64_size, appendHash,
      ByteArray.fastAppend_eq, ByteArray.size_append, Zcash.Types.Hash32.toWireBytes_size] at *
    omega
  · simp [Blake2b256.Batch.maxInputBytes]

private theorem rated_action6 {s c m n sp cp mp np} (raw : ByteArray) (pool : Orchard.WireV5.View)
    (cb : (orchardActionCompactMessage raw pool.actions).size ≤ 2000000)
    (mb : (orchardActionMemoMessage raw pool.actions).size ≤ 2000000)
    (nb : (orchardActionNoncompactMessage raw pool.actions).size ≤ 2000000) :
    Rated (Zcash.Transaction.Digest.V6.actionPoolNode s c m n sp cp mp np raw pool) 6000137 := by
  unfold Zcash.Transaction.Digest.V6.actionPoolNode
  split
  · simp [Blake2b256.Batch.maxInputBytes]
  · simp [Zcash.Transaction.Digest.V6.actionCompactMessage, Zcash.Transaction.Digest.V6.actionMemoMessage,
      Zcash.Transaction.Digest.V6.actionNoncompactMessage, Zcash.Transaction.Digest.V6.Node.parent,
      Zcash.Transaction.Digest.V6.Node.leaf,
      Blake2b256.Batch.maxInputBytes, appendLE_size, appendI64_size] at *
    omega
  · simp [Blake2b256.Batch.maxInputBytes]

private def authScripts (view : Zcash.Transaction.V5.View) : ByteArray :=
  Fields.transparentScriptsMessage view

private def saplingAuth (view : Zcash.Transaction.V5.View) : ByteArray :=
  Fields.saplingAuthorizationMessage view

private def orchardAuth (view : Zcash.Transaction.V5.View) : ByteArray :=
  Fields.orchardAuthorizationMessage view

private abbrev FrontExtents (v : Zcash.Transaction.V5.View) : Prop :=
  Rated (transparentNode v) 8000096 ∧
  96 * v.sapling.spends.length ≤ 2000000 ∧
  Rated (saplingOutputsNode v) 6000096 ∧
  (orchardActionCompactMessage v.bytes v.orchard.actions).size ≤ 2000000 ∧
  (orchardActionMemoMessage v.bytes v.orchard.actions).size ≤ 2000000 ∧
  (orchardActionNoncompactMessage v.bytes v.orchard.actions).size ≤ 2000000 ∧
  (authScripts v).size ≤ 2000000 ∧ (saplingAuth v).size ≤ 8000064 ∧
  (orchardAuth v).size ≤ 4000064

private theorem pool_effects {a b : Cursor} {pool : Orchard.WireV5.View}
    (source : Orchard.WireV5.ViewWireSpec a pool b) (small : a.bytes.size ≤ 2000000)
    (raw : ByteArray) :
    (orchardActionCompactMessage raw pool.actions).size ≤ 2000000 ∧
      (orchardActionMemoMessage raw pool.actions).size ≤ 2000000 ∧
      (orchardActionNoncompactMessage raw pool.actions).size ≤ 2000000 := by
  obtain ⟨_,_,_,rows,_⟩ := source
  exact action_widths rows small raw

private theorem front_extents {a b : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.FrontWireSpec a view b) (small : a.bytes.size ≤ 2000000) :
    FrontExtents view := by
  have source := wire
  obtain ⟨cursorEq, _, _, _, envelope, body⟩ := wire
  have ⟨_,_,_,_,_,_,branch,lock,expiry,ins,outs,sap,orchard⟩ := body
  have expiryBytes := (wordConsumes expiry).bytes_eq.trans ((wordConsumes lock).bytes_eq.trans
    ((wordConsumes branch).bytes_eq.trans envelope.advances.2.1))
  have inSmall : _ := expiryBytes.symm ▸ small
  have t := ratedTransparent ins outs inSmall
  have s := scripts_size ins inSmall view.bytes
  obtain ⟨first,last,sapling,sameSap,_⟩ := source.sapling_source
  have shape := sapling
  obtain ⟨_,_,afterSpends,_,spends,outputs,_⟩ := shape
  have sapSmall := sameSap.symm ▸ small
  have sp := counted_count spends Sapling.WireV5.Spend.elementMinimum sapSmall
  have bis := (spends.advances Sapling.WireV5.Spend.elementMinimum).2.1
  obtain ⟨cs,ms,ns⟩ := sapling_output_widths outputs (bis.symm ▸ sapSmall) view.bytes
  have sa := sapling_auth sapling sapSmall
  obtain ⟨start,orch,sameOrch,_⟩ := source.orchard_source
  have orchSmall := sameOrch.symm ▸ small
  obtain ⟨co,mo,no⟩ := pool_effects orch orchSmall view.bytes
  have oa := action_auth orch orchSmall
  have backing : view.bytes = a.bytes := congrArg Cursor.bytes cursorEq
  refine ⟨t,sp,rated_outputs view cs ms ns,co,mo,no,s,?_,?_⟩
  · simpa only [saplingAuth, Fields.saplingAuthorizationMessage, Fields.saplingAuthorizationFields,
      Fields.join, backing, sameSap] using sa
  · cases hh : view.orchard.tail <;>
      simpa only [orchardAuth, Fields.orchardAuthorizationMessage, Fields.orchardAuthorizationFields,
        Fields.join, hh, backing, sameOrch] using oa

/-- A uniformly bounded whole dependency tree, not an assumed successful
worker check. Each preparation frontier is a subset of this tree. -/
def DigestEnvelope (node : Node) : Prop :=
  WithinLimit node ∧ Work.payload (compile node) ≤ 31000000 ∧ (compile node).weight ≤ 32

private theorem header_message (view : Zcash.Transaction.V5.View) :
    (headerMessage view).size = 20 := by
  simp [headerMessage, appendUInt32, appendLE_size]

private theorem v5_rated {a b : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec a view b) (small : a.bytes.size ≤ 2000000) :
    Rated (Zcash.Transaction.Identity.V5.tree view) 31000000 ∧
      Rated (Zcash.Transaction.AuthorizationCommitment.V5.tree view) 31000000 := by
  obtain ⟨cursorEq,start,stop,after,e,_,body⟩ := wire
  obtain ⟨tr,sp,out,c,m,n,sc,sa,oa⟩ :=
    front_extents (show Zcash.Transaction.V5.FrontWireSpec a view b from
      ⟨cursorEq,start,stop,after,e,body⟩) small
  obtain ⟨tf,ts⟩ := tr
  obtain ⟨sf,ss⟩ := ratedSapling5 view (rated_spends5 view sp) out
  obtain ⟨ofit,os⟩ := rated_action5 view c m n
  constructor
  · simp [Zcash.Transaction.Identity.V5.tree, headerNode, header_message, tf, sf, ofit]
    simp [Blake2b256.Batch.maxInputBytes]
    omega
  · change (Fields.transparentScriptsMessage view).size ≤ _ at sc
    change (Fields.saplingAuthorizationMessage view).size ≤ _ at sa
    change (Fields.orchardAuthorizationMessage view).size ≤ _ at oa
    simp [Zcash.Transaction.AuthorizationCommitment.V5.tree, Blake2b256.Batch.maxInputBytes]
    omega

private theorem auth_extra (rows : List ByteArray) (anchor : Option Zcash.Types.Hash32) :
    ((rows ++ anchor.toList.map Zcash.Types.Hash32.toWireBytes).foldl
      ByteArray.fastAppend ByteArray.empty).size ≤
      (rows.foldl ByteArray.fastAppend ByteArray.empty).size + 32 := by
  rw [join_size, join_size]
  cases anchor <;> simp [List.map_append, List.sum_append, Zcash.Types.Hash32.toWireBytes_size]

private theorem orchardAuth_extra (raw : ByteArray) (pool : Orchard.WireV5.View) :
    (Zcash.Transaction.AuthorizationCommitment.V6.actionAuthorizationFields raw pool |>.foldl
      ByteArray.fastAppend ByteArray.empty).size ≤
        ((match pool.tail with
          | none => []
          | some t => t.proof.extract raw ::
            t.actionSigs.map (fun s : Span => s.extract raw) ++ [t.bindingSig.extract raw]).foldl
              ByteArray.fastAppend ByteArray.empty).size + 32 := by
  cases h : pool.tail with
  | none => simp [Zcash.Transaction.AuthorizationCommitment.V6.actionAuthorizationFields, h]
  | some t =>
    simp [Zcash.Transaction.AuthorizationCommitment.V6.actionAuthorizationFields, h]

private theorem v6_rated {a b : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec a view b) (small : a.bytes.size ≤ 2000000) :
    Rated (Zcash.Transaction.Identity.V6.tree view) 31000000 ∧
      Rated (Zcash.Transaction.AuthorizationCommitment.V6.tree view) 31000000 := by
  obtain ⟨middle,front,iron⟩ := wire.pool_source
  obtain ⟨tr,sp,out,c,m,n,sc,sa,oa⟩ := front_extents front small
  obtain ⟨tf,ts⟩ := tr
  obtain ⟨sf,ss⟩ := ratedSapling6 view (rated_spends6 view sp) out
  obtain ⟨ofit,os⟩ : Rated (Zcash.Transaction.Digest.V6.orchardNode view) 6000137 :=
    rated_action6 view.bytes view.orchard c m n
  have ironSmall := front.advances.2.1.symm ▸ small
  obtain ⟨ic,im,inon⟩ := pool_effects iron ironSmall view.bytes
  obtain ⟨ifit,isize⟩ : Rated (Zcash.Transaction.Digest.V6.ironwoodNode view) 6000137 :=
    rated_action6 view.bytes view.ironwood ic im inon
  have header : Zcash.Transaction.Digest.V6.headerMessage view = headerMessage view.common := rfl
  constructor
  · simp [Zcash.Transaction.Identity.V6.tree, Zcash.Transaction.Digest.V6.Node.parent,
      Zcash.Transaction.Digest.V6.Node.leaf, Zcash.Transaction.Digest.V6.headerNode, header,
      header_message, Zcash.Transaction.Digest.V6.transparentNode, tf, sf, ofit, ifit]
    simp [Blake2b256.Batch.maxInputBytes]
    omega
  · have scripts : Zcash.Transaction.AuthorizationCommitment.V6.transparentScriptsMessage view =
        authScripts view.common := rfl
    have sap : (Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationMessage view).size ≤ 8000096 := by
      have := auth_extra (Fields.saplingAuthorizationFields view.common)
        (if view.sapling.spends = [] then none else view.sapling.anchor.map Prod.fst)
      have joinEq : Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields view =
          Fields.saplingAuthorizationFields view.common ++
            (if view.sapling.spends = [] then none else view.sapling.anchor.map Prod.fst).toList.map
              Zcash.Types.Hash32.toWireBytes := by
        unfold Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationFields
          Fields.saplingAuthorizationFields
        cases anchor : view.sapling.anchor <;> split <;>
          simp [List.append_assoc, Zcash.Transaction.V6.View.bytes, Zcash.Transaction.V6.View.sapling,
            Zcash.Transaction.V5.View.bytes, Zcash.Transaction.V6.View.cursor]
      have h := Nat.le_trans this (Nat.add_le_add_right sa 32)
      simpa only [Zcash.Transaction.AuthorizationCommitment.V6.saplingAuthorizationMessage,
        Zcash.Transaction.AuthorizationCommitment.V6.join, joinEq] using h
    have orch := Nat.le_trans (orchardAuth_extra view.bytes view.orchard) (Nat.add_le_add_right oa 32)
    have ironRaw := action_auth iron ironSmall
    have bytesEq : middle.bytes = view.bytes := front.advances.2.1.trans
      (congrArg Cursor.bytes wire.cursor_eq).symm
    rw [bytesEq] at ironRaw
    have ir := Nat.le_trans (orchardAuth_extra view.bytes view.ironwood) (Nat.add_le_add_right ironRaw 32)
    change (Zcash.Transaction.AuthorizationCommitment.V6.orchardAuthorizationMessage view).size ≤ _ at orch
    change (Zcash.Transaction.AuthorizationCommitment.V6.ironwoodAuthorizationMessage view).size ≤ _ at ir
    simp [Zcash.Transaction.AuthorizationCommitment.V6.tree, Zcash.Transaction.Digest.V6.Node.parent,
      Zcash.Transaction.Digest.V6.Node.leaf, scripts, Blake2b256.Batch.maxInputBytes]
    omega

private theorem v5_digest_envelope {a b : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec a view b) (small : a.bytes.size ≤ 2000000) :
    DigestEnvelope (Zcash.Transaction.Identity.V5.tree view) ∧
      DigestEnvelope (Zcash.Transaction.AuthorizationCommitment.V5.tree view) := by
  obtain ⟨⟨fi,pi⟩,⟨fa,pa⟩⟩ := v5_rated wire small
  refine ⟨⟨fi,pi,?_⟩,⟨fa,pa,?_⟩⟩
  · simp only [Zcash.Transaction.Identity.V5.tree, headerNode, transparentNode, saplingNode,
      saplingSpendsNode, saplingOutputsNode, orchardNode, prevoutsNode, sequenceNode, outputsNode]
    repeat' first | split | simp only [Node.parent, Node.leaf, compile, compileChildren,
      Work.weight, Work.weightChildren] | decide
  · change 4 ≤ 32
    decide

private theorem v6_digest_envelope {a b : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec a view b) (small : a.bytes.size ≤ 2000000) :
    DigestEnvelope (Zcash.Transaction.Identity.V6.tree view) ∧
      DigestEnvelope (Zcash.Transaction.AuthorizationCommitment.V6.tree view) := by
  obtain ⟨⟨fi,pi⟩,⟨fa,pa⟩⟩ := v6_rated wire small
  refine ⟨⟨fi,pi,?_⟩,⟨fa,pa,?_⟩⟩
  · simp only [Zcash.Transaction.Identity.V6.tree, Zcash.Transaction.Digest.V6.headerNode,
      Zcash.Transaction.Digest.V6.transparentNode, Zcash.Transaction.Digest.V6.saplingNode,
      Zcash.Transaction.Digest.V6.saplingSpendsNode, Zcash.Transaction.Digest.V6.saplingOutputsNode,
      Zcash.Transaction.Digest.V6.orchardNode, Zcash.Transaction.Digest.V6.ironwoodNode,
      Zcash.Transaction.Digest.V6.actionPoolNode, transparentNode, prevoutsNode, sequenceNode, outputsNode]
    repeat' first | split | simp only [Zcash.Transaction.Digest.V6.Node.parent, Zcash.Transaction.Digest.V6.Node.leaf,
      Node.parent, Node.leaf, compile, compileChildren, Work.weight, Work.weightChildren] | decide
  · change 5 ≤ 32
    decide

/-- An occurrence's own parsed transaction supplies the extent of both modern
digest trees. Legacy inputs are accounted for by the block partition instead. -/
def OccurrenceEnvelope : PlannedTransaction → Prop
  | .preV5 .. => True
  | .v5 v _ => DigestEnvelope (Zcash.Transaction.Identity.V5.tree v) ∧
      DigestEnvelope (Zcash.Transaction.AuthorizationCommitment.V5.tree v) ∧ V5WithinLimit v
  | .v6 v _ => DigestEnvelope (Zcash.Transaction.Identity.V6.tree v) ∧
      DigestEnvelope (Zcash.Transaction.AuthorizationCommitment.V6.tree v) ∧ V6WithinLimit v

private theorem occurrence_envelope (hash : Blake2b256.Interpretation) {raw view}
    {plan : PlannedTransaction}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw,0,raw.size⟩ view ⟨raw,raw.size,raw.size⟩)
    (small : raw.size ≤ 2000000) (hit : plan.view ∈ view.transactions) :
    OccurrenceEnvelope plan := by
  obtain ⟨i,atIndex⟩ := List.getElem?_of_mem hit
  cases plan with
  | preV5 => exact True.intro
  | v5 v _ =>
    obtain ⟨framed,backing,_,_⟩ := wire.v5_transaction_at atIndex
    obtain ⟨i,a⟩ := v5_digest_envelope framed (backing.symm ▸ small)
    have ⟨tree,known,_⟩ := Zcash.Transaction.Identity.V5.digest_refines_exact_source (hash := hash) framed
    exact ⟨i,a,⟨tree,known,known.canonical.symm ▸ i.1⟩,
      ⟨_,Zcash.Transaction.AuthorizationCommitment.V5.tree_refines framed,a.1⟩⟩
  | v6 v _ =>
    obtain ⟨framed,backing,_,_⟩ := wire.v6_transaction_at atIndex
    obtain ⟨i,a⟩ := v6_digest_envelope framed (backing.symm ▸ small)
    have ⟨tree,known,_⟩ := Zcash.Transaction.Identity.V6.digest_spec (hash := hash) framed
    exact ⟨i,a,⟨tree,known,known.canonical.symm ▸ i.1⟩,
      ⟨_,Zcash.Transaction.AuthorizationCommitment.V6.tree_spec framed,a.1⟩⟩

private theorem cover_sum {first last spans} (cover : Zcash.Block.Framing.Covers first spans last) :
    first + (spans.map Span.length).sum = last := by
  induction cover with
  | nil => simp
  | cons positive rest ih =>
    simp only [List.map_cons, List.sum_cons, Span.length] at *
    omega

private theorem original_tx_size (tx : Zcash.Transaction.Supported.View)
    (eq : tx.cursor.position = tx.span.start) :
    (Zcash.Transaction.Identity.PreV5.originalBytes
      (SupportedBlockProjection.restrictedCursor tx)).size ≤ tx.span.length := by
  change (tx.cursor.bytes.extract tx.cursor.position tx.span.stop).size ≤ tx.span.length
  rw [eq]
  exact extract_width _ _

private theorem legacy_extent (rows : List PlannedTransaction) (index : Nat)
    (starts : ∀ r ∈ rows, r.view.cursor.position = r.view.span.start) :
    ((legacyInputs index rows).map (fun r => r.2.size)).sum ≤
      (rows.map (fun r => r.view.span.length)).sum := by
  induction rows generalizing index with
  | nil => simp [legacyInputs]
  | cons r rs ih =>
    have tail := ih (index + 1) (fun r h => starts r (by simp [h]))
    have first := starts r (by simp)
    cases r with
    | preV5 v d b =>
      have item := original_tx_size v first
      simp only [legacyInputs, List.map_cons, List.sum_cons]
      change _ ≤ v.span.length + (rs.map (fun r => r.view.span.length)).sum
      omega
    | v5 | v6 => simp only [legacyInputs, List.map_cons, List.sum_cons]; omega

private theorem plan_within (rows : List PlannedTransaction)
    (each : ∀ r ∈ rows, OccurrenceEnvelope r) : PlanWithinLimit rows := by
  induction rows with
  | nil => exact True.intro
  | cons r rs ih =>
    have this := each r (by simp)
    have tail := ih (fun r hit => each r (by simp [hit]))
    cases r with
    | preV5 => exact tail
    | v5 | v6 => exact ⟨this.2.2,tail⟩

/-- Original block, header, and legacy transaction slices are bounded in
source order, while modern work is accounted for using the parsed fields. -/
structure PlanEnvelope (plan : Plan) : Prop where
  resource : ResourceBound plan
  headerBytes : (MixedBlockCommitments.Staged.headerBytes plan).size ≤ 2000000
  legacyBytes : ((legacyInputs 0 plan.transactions).map (fun r => r.2.size)).sum ≤ 2000000
  length : plan.transactions.length = plan.view.transactions.length
  occurrence : ∀ r ∈ plan.transactions, OccurrenceEnvelope r

theorem plan_envelope (hash : Blake2b256.Interpretation) {raw : ByteArray} {plan : Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw,0,raw.size⟩ plan.view ⟨raw,raw.size,raw.size⟩)
    (framed : plan.Framed) (small : raw.size ≤ Zcash.Types.maxBlockBytes) : PlanEnvelope plan := by
  change raw.size ≤ 2000000 at small
  have rawEq : rawBytes plan = raw := by
    simpa [rawBytes, ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq wire
  have headerSize : (headerBytes plan).size ≤ 2000000 := by
    obtain ⟨_,header,_⟩ := wire.2.2.2
    have same := header.cursor_eq
    have extent := ScriptSigningSizes.extract_bound raw plan.view.header.span.start plan.view.header.span.stop
    have backing : plan.view.header.cursor.bytes = raw := congrArg Cursor.bytes same
    simpa [headerBytes, BlockProjection.originalHeaderBytes, Span.extract, backing] using
      Nat.le_trans extent small
  have total := cover_sum wire.coverage
  have start : plan.view.span.start = 0 := wire.2.1
  have stop : plan.view.span.stop = raw.size := wire.2.2.1
  rw [start, stop] at total
  simp only [Nat.zero_add, List.map_cons, List.sum_cons, List.map_map] at total
  have starts (r) (hit : r ∈ plan.transactions) : r.view.cursor.position = r.view.span.start := by
    have present : r.view ∈ plan.view.transactions := framed ▸ List.mem_map_of_mem hit
    obtain ⟨index,indexed⟩ := List.getElem?_of_mem present
    exact (wire.transaction_at indexed).1.start_eq.symm
  have bytes := legacy_extent plan.transactions 0 starts
  have same : (plan.transactions.map (fun r => r.view.span.length)).sum =
      (plan.view.transactions.map (fun t => t.span.length)).sum := by
    rw [← framed]
    simp [List.map_map, Function.comp_def]
  rw [same] at bytes
  have legacy : ((legacyInputs 0 plan.transactions).map (fun r => r.2.size)).sum ≤ 2000000 := by
    simp only [Function.comp_def] at total
    omega
  have each (r) (hr : r ∈ plan.transactions) : OccurrenceEnvelope r := by
    apply occurrence_envelope hash wire small
    rw [← framed]
    exact List.mem_map_of_mem hr
  have shaLegacy : LegacyWithinLimit plan := by
    intro r h
    have member := List.mem_map_of_mem (f := fun r => r.2.size) h
    have sum_mem (xs : List Nat) (k : Nat) (m : k ∈ xs) : k ≤ xs.sum := by
      induction xs with
      | nil => cases m
      | cons x xs ih =>
        rcases List.mem_cons.mp m with rfl | m
        · simp
        · have := ih m
          simp only [List.sum_cons]
          omega
    have one := sum_mem _ _ member
    exact Nat.le_trans one (Nat.le_trans legacy (by decide))
  exact ⟨⟨rawEq.symm ▸ small, Nat.le_trans headerSize (by decide),shaLegacy,
    plan_within _ each⟩, headerSize, legacy, by simpa using congrArg List.length framed, each⟩

/-- Each original supported transaction consumes at least ten distinct
octets; a protocol-sized block therefore fits the padded-tree leaf domain. -/
theorem block_occurrence_bound {raw : ByteArray} {view : Zcash.Block.Supported.View}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw,0,raw.size⟩ view ⟨raw,raw.size,raw.size⟩)
    (small : raw.size ≤ Zcash.Types.maxBlockBytes) :
    view.transactions.length ≤ MixedBlockCommitments.maxPaddedLeaves := by
  obtain ⟨_,header,counted,_⟩ := wire.2.2.2
  have fit := counted_count counted Zcash.Transaction.Supported.elementMinimum
    (header.advances.2.1.symm ▸ small)
  change 10 * view.transactions.length ≤ 2000000 at fit
  change _ ≤ 262144
  omega

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
