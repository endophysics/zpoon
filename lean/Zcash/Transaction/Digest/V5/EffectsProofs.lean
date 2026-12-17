module
import all Init.Data.String.Defs

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Orchard.WireV5.Proofs
public import Zcash.Pools.Sapling.WireV5.Proofs
public import Zcash.Transaction.Digest.V5.EffectsTransparentProofs
public import Zcash.Transaction.Digest.V5.EffectsOrchardProofs
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3

/-- `ComponentsSpec` retains the exact bounded V5 source relation rather than a
re-encoding premise. -/
theorem ComponentsSpec.exactSource {view : Zcash.Transaction.V5.View}
    {header transparent sapling orchard : Node}
    (source : ComponentsSpec view header transparent sapling orchard) :
    Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next := source.1

/-- Compose independently proved T.1--T.4 source branches over the same exact V5 view. -/
theorem componentsSpec_of_nodes {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next)
    (header : HeaderNodeSpec view (headerNode view))
    (transparent : TransparentNodeSpec view (transparentNode view))
    (sapling : SaplingNodeSpec view (saplingNode view))
    (orchard : OrchardNodeSpec view (orchardNode view)) :
    ComponentsSpec view (headerNode view) (transparentNode view) (saplingNode view) (orchardNode view) :=
  ⟨wire, header, transparent, sapling, orchard⟩


private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendPrefix : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out =
      out ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items induction =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [induction, appendPrefix, ByteArray.append_assoc]

private theorem appendHash_prefix (out : ByteArray) (hash : Zcash.Types.Hash32) :
    appendHash out hash = out ++ appendHash ByteArray.empty hash := by
  simp [appendHash, ByteArray.fastAppend_eq]

private theorem orderedJoin3 (first second third : ByteArray) :
    OrderedJoin [first, second, third] (first ++ (second ++ third)) := by
  simpa using Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr [first, second, third]

private theorem orderedJoin4 (first second third fourth : ByteArray) :
    OrderedJoin [first, second, third, fourth] (first ++ (second ++ (third ++ fourth))) := by
  simpa using
    Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr [first, second, third, fourth]

private theorem saplingSpendCompactFields_canonical (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendCompactFields spends (spends.map fun spend => spend.nullifier.toWireBytes) := by
  induction spends with
  | nil => exact .nil
  | cons spend spends induction => exact .cons rfl induction

theorem saplingSpendCompactMessage_spec (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendCompactMessage spends (saplingSpendCompactMessage spends) := by
  refine ⟨spends.map (fun spend => spend.nullifier.toWireBytes),
    saplingSpendCompactFields_canonical spends, ?_⟩
  let write : ByteArray → Sapling.WireV5.Spend.View → ByteArray :=
    fun out spend => appendHash out spend.nullifier
  have appendPrefix : ∀ out spend, write out spend = out ++ write ByteArray.empty spend :=
    fun out spend => appendHash_prefix out spend.nullifier
  have encoded := foldl_fields write appendPrefix spends ByteArray.empty
  change OrderedJoin (spends.map fun spend => spend.nullifier.toWireBytes)
    (spends.foldl write ByteArray.empty)
  rw [encoded]
  simpa [write, appendHash, ByteArray.fastAppend_eq] using orderedJoin_foldr
    (spends.map fun spend => appendHash ByteArray.empty spend.nullifier)


private def saplingOutputCompactFieldBytes (bytes : ByteArray)
    (output : Sapling.WireV5.Output.View) : ByteArray :=
  let out := appendHash (appendHash ByteArray.empty output.cmu) output.ephemeralKey
  out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))

private theorem saplingOutputCompactFields_canonical (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputCompactFields bytes outputs (outputs.map (saplingOutputCompactFieldBytes bytes)) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs induction =>
    refine .cons ?_ induction
    change SaplingOutputCompactField bytes output (saplingOutputCompactFieldBytes bytes output)
    refine ⟨output.cmu.toWireBytes, output.ephemeralKey.toWireBytes,
      bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52),
      rfl, rfl, rfl, ?_⟩
    simpa [saplingOutputCompactFieldBytes, appendHash, ByteArray.fastAppend_eq,
      ByteArray.append_assoc] using orderedJoin3 output.cmu.toWireBytes output.ephemeralKey.toWireBytes
        (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))



theorem saplingOutputCompactMessage_spec (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputCompactMessage bytes outputs (saplingOutputCompactMessage bytes outputs) := by
  refine ⟨outputs.map (saplingOutputCompactFieldBytes bytes),
    saplingOutputCompactFields_canonical bytes outputs, ?_⟩
  let write : ByteArray → Sapling.WireV5.Output.View → ByteArray := fun out output =>
    let out := appendHash (appendHash out output.cmu) output.ephemeralKey
    out.fastAppend (bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52))
  have appendPrefix : ∀ out output, write out output = out ++ write ByteArray.empty output := by
    intro out output
    simp [write, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc]
  have encoded := foldl_fields write appendPrefix outputs ByteArray.empty
  have fieldsEq : outputs.map (write ByteArray.empty) =
      outputs.map (saplingOutputCompactFieldBytes bytes) := by
    rfl
  change OrderedJoin (outputs.map (saplingOutputCompactFieldBytes bytes))
    (outputs.foldl write ByteArray.empty)
  rw [encoded, ByteArray.empty_append, fieldsEq]
  exact orderedJoin_foldr _

private def saplingOutputNoncompactFieldBytes (bytes : ByteArray)
    (output : Sapling.WireV5.Output.View) : ByteArray :=
  let out := appendHash ByteArray.empty output.cv
  let out := out.fastAppend (bytes.extract (output.encCiphertextSpan.start + 564)
    (output.encCiphertextSpan.start + 580))
  out.fastAppend (bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop)

private theorem saplingOutputNoncompactFields_canonical (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputNoncompactFields bytes outputs
      (outputs.map (saplingOutputNoncompactFieldBytes bytes)) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs induction =>
    refine .cons ?_ induction
    change SaplingOutputNoncompactField bytes output (saplingOutputNoncompactFieldBytes bytes output)
    refine ⟨output.cv.toWireBytes,
      bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580),
      bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop,
      rfl, rfl, rfl, ?_⟩
    simpa [saplingOutputNoncompactFieldBytes, appendHash, ByteArray.fastAppend_eq,
      ByteArray.append_assoc] using orderedJoin3 output.cv.toWireBytes
        (bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580))
        (bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop)

theorem saplingOutputNoncompactMessage_spec (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputNoncompactMessage bytes outputs (saplingOutputNoncompactMessage bytes outputs) := by
  refine ⟨outputs.map (saplingOutputNoncompactFieldBytes bytes),
    saplingOutputNoncompactFields_canonical bytes outputs, ?_⟩
  let write : ByteArray → Sapling.WireV5.Output.View → ByteArray := fun out output =>
    let out := appendHash out output.cv
    let out := out.fastAppend (bytes.extract (output.encCiphertextSpan.start + 564)
      (output.encCiphertextSpan.start + 580))
    out.fastAppend (bytes.extract output.outCiphertextSpan.start output.outCiphertextSpan.stop)
  have appendPrefix : ∀ out output, write out output = out ++ write ByteArray.empty output := by
    intro out output
    simp [write, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc]
  have encoded := foldl_fields write appendPrefix outputs ByteArray.empty
  have fieldsEq : outputs.map (write ByteArray.empty) =
      outputs.map (saplingOutputNoncompactFieldBytes bytes) := by
    rfl
  change OrderedJoin (outputs.map (saplingOutputNoncompactFieldBytes bytes))
    (outputs.foldl write ByteArray.empty)
  rw [encoded, ByteArray.empty_append, fieldsEq]
  exact orderedJoin_foldr _

private def saplingSpendNoncompactFieldBytes (anchor : Zcash.Types.Hash32)
    (spend : Sapling.WireV5.Spend.View) : ByteArray :=
  appendHash (appendHash (appendHash ByteArray.empty spend.cv) anchor) spend.rk

private theorem saplingSpendNoncompactFields_canonical (anchor : Zcash.Types.Hash32)
    (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendNoncompactFields anchor spends (spends.map (saplingSpendNoncompactFieldBytes anchor)) := by
  induction spends with
  | nil => exact .nil
  | cons spend spends induction =>
    refine .cons ?_ induction
    change SaplingSpendNoncompactField anchor spend (saplingSpendNoncompactFieldBytes anchor spend)
    refine ⟨spend.cv.toWireBytes, anchor.toWireBytes, spend.rk.toWireBytes, rfl, rfl, rfl, ?_⟩
    simpa [saplingSpendNoncompactFieldBytes, appendHash, ByteArray.fastAppend_eq,
      ByteArray.append_assoc] using orderedJoin3 spend.cv.toWireBytes anchor.toWireBytes spend.rk.toWireBytes

theorem saplingSpendNoncompactMessage_spec (anchor : Zcash.Types.Hash32)
    (spends : List Sapling.WireV5.Spend.View) :
    SaplingSpendNoncompactMessage anchor spends (saplingSpendNoncompactMessage anchor spends) := by
  refine ⟨spends.map (saplingSpendNoncompactFieldBytes anchor),
    saplingSpendNoncompactFields_canonical anchor spends, ?_⟩
  let write : ByteArray → Sapling.WireV5.Spend.View → ByteArray := fun out spend =>
    appendHash (appendHash (appendHash out spend.cv) anchor) spend.rk
  have appendPrefix : ∀ out spend, write out spend = out ++ write ByteArray.empty spend := by
    intro out spend
    simp [write, appendHash, ByteArray.fastAppend_eq, ByteArray.append_assoc]
  have encoded := foldl_fields write appendPrefix spends ByteArray.empty
  have fieldsEq : spends.map (write ByteArray.empty) =
      spends.map (saplingSpendNoncompactFieldBytes anchor) := by
    rfl
  change OrderedJoin (spends.map (saplingSpendNoncompactFieldBytes anchor))
    (spends.foldl write ByteArray.empty)
  rw [encoded, ByteArray.empty_append, fieldsEq]
  exact orderedJoin_foldr _

private def saplingOutputMemoSlice (bytes : ByteArray)
    (output : Sapling.WireV5.Output.View) : ByteArray :=
  bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564)

private def saplingOutputMemoFieldBytes (bytes : ByteArray)
    (output : Sapling.WireV5.Output.View) : ByteArray :=
  ByteArray.empty.fastAppend (saplingOutputMemoSlice bytes output)

private theorem saplingOutputMemoFields_canonical (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputMemoFields bytes outputs (outputs.map (saplingOutputMemoFieldBytes bytes)) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs induction =>
    refine .cons ?_ induction
    unfold SaplingOutputMemoField saplingOutputMemoFieldBytes
    rw [ByteArray.fastAppend_eq, ByteArray.empty_append]
    rfl

theorem saplingOutputMemoMessage_spec (bytes : ByteArray)
    (outputs : List Sapling.WireV5.Output.View) :
    SaplingOutputMemoMessage bytes outputs (saplingOutputMemoMessage bytes outputs) := by
  refine ⟨outputs.map (saplingOutputMemoFieldBytes bytes),
    saplingOutputMemoFields_canonical bytes outputs, ?_⟩
  let write : ByteArray → Sapling.WireV5.Output.View → ByteArray := fun out output =>
    out.fastAppend (saplingOutputMemoSlice bytes output)
  have appendPrefix : ∀ out output, write out output = out ++ write ByteArray.empty output := by
    intro out output
    simp [write, ByteArray.fastAppend_eq]
  have encoded := foldl_fields write appendPrefix outputs ByteArray.empty
  have fieldsEq : outputs.map (write ByteArray.empty) =
      outputs.map (saplingOutputMemoFieldBytes bytes) := by
    rfl
  change OrderedJoin (outputs.map (saplingOutputMemoFieldBytes bytes))
    (outputs.foldl write ByteArray.empty)
  rw [encoded, ByteArray.empty_append, fieldsEq]
  exact orderedJoin_foldr _

theorem saplingSpendsNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (source : Sapling.WireV5.ViewWireSpec cursor view.sapling next) :
    SaplingSpendsNodeSpec view (saplingSpendsNode view) := by
  cases spends : view.sapling.spends with
  | nil =>
    simp [SaplingSpendsNodeSpec, saplingSpendsNode, spends]
  | cons spend spends =>
    have nonempty : ¬ view.sapling.spends = [] := by simp [spends]
    cases anchor : view.sapling.anchor with
    | none =>
      have impossible : view.sapling.spends = [] :=
        (Sapling.WireV5.ViewWireSpec.anchor_none_iff_spends_nil source).mp anchor
      exact (nonempty impossible).elim
    | some shared =>
      unfold SaplingSpendsNodeSpec
      simp only [ite_eq_right nonempty]
      refine ⟨shared, Node.leaf .v5SaplingSpendCompact (domain "ZTxIdSSpendCHash")
          (saplingSpendCompactMessage view.sapling.spends),
        Node.leaf .v5SaplingSpendNoncompact (domain "ZTxIdSSpendNHash")
          (saplingSpendNoncompactMessage shared.1 view.sapling.spends),
        saplingSpendCompactMessage view.sapling.spends,
        saplingSpendNoncompactMessage shared.1 view.sapling.spends,
        anchor, saplingSpendCompactMessage_spec view.sapling.spends,
        saplingSpendNoncompactMessage_spec shared.1 view.sapling.spends, rfl, rfl, ?_⟩
      simp [saplingSpendsNode, spends, anchor]

theorem saplingOutputsNode_spec (view : Zcash.Transaction.V5.View) :
    SaplingOutputsNodeSpec view (saplingOutputsNode view) := by
  cases outputs : view.sapling.outputs with
  | nil =>
    simp [SaplingOutputsNodeSpec, saplingOutputsNode, outputs]
  | cons output outputs =>
    have nonempty : ¬ view.sapling.outputs = [] := by simp [outputs]
    unfold SaplingOutputsNodeSpec
    simp only [ite_eq_right nonempty]
    refine ⟨Node.leaf .v5SaplingOutputCompact (domain "ZTxIdSOutC__Hash")
        (saplingOutputCompactMessage view.bytes view.sapling.outputs),
      Node.leaf .v5SaplingOutputMemos (domain "ZTxIdSOutM__Hash")
        (saplingOutputMemoMessage view.bytes view.sapling.outputs),
      Node.leaf .v5SaplingOutputNoncompact (domain "ZTxIdSOutN__Hash")
        (saplingOutputNoncompactMessage view.bytes view.sapling.outputs),
      saplingOutputCompactMessage view.bytes view.sapling.outputs,
      saplingOutputMemoMessage view.bytes view.sapling.outputs,
      saplingOutputNoncompactMessage view.bytes view.sapling.outputs,
      saplingOutputCompactMessage_spec view.bytes view.sapling.outputs,
      saplingOutputMemoMessage_spec view.bytes view.sapling.outputs,
      saplingOutputNoncompactMessage_spec view.bytes view.sapling.outputs, rfl, rfl, rfl, ?_⟩
    simp [saplingOutputsNode, outputs]

private theorem sapling_source {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (source : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    ∃ first last, Sapling.WireV5.ViewWireSpec first view.sapling last := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, selects, body⟩
  rcases body with ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩
  exact ⟨afterOutputs, afterSapling, sapling⟩

private theorem sapling_balance_source {cursor next : Cursor} {sapling : Sapling.WireV5.View}
    (source : Sapling.WireV5.ViewWireSpec cursor sapling next)
    (active : ¬ (sapling.spends = [] ∧ sapling.outputs = [])) :
    ∃ balance, sapling.balance = some balance ∧ I64InRange balance.1 := by
  rcases source with ⟨spanStart, spanStop, afterSpends, afterOutputs, spends, outputs, tails⟩
  cases spendsEq : sapling.spends <;> cases outputsEq : sapling.outputs <;>
    simp [spendsEq, outputsEq] at tails
  · exact (active ⟨spendsEq, outputsEq⟩).elim
  all_goals
    rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceSpec, _, _, _⟩
    exact ⟨(balance, balanceSpan), balanceEq, Zcash.Encoding.Fields.I64Spec_value_range balanceSpec⟩

theorem saplingNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (source : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    SaplingNodeSpec view (saplingNode view) := by
  obtain ⟨saplingCursor, saplingNext, saplingSource⟩ := sapling_source source
  by_cases empty : view.sapling.spends = [] ∧ view.sapling.outputs = []
  · simp [SaplingNodeSpec, saplingNode, empty]
  · obtain ⟨balance, balanceEq, bounded⟩ := sapling_balance_source saplingSource empty
    cases balance with
    | mk value span =>
      unfold SaplingNodeSpec
      simp only [ite_eq_right empty]
      refine ⟨saplingSpendsNode view, saplingOutputsNode view, (value, span),
        appendI64 ByteArray.empty value, saplingSpendsNode_spec saplingSource,
        saplingOutputsNode_spec view, balanceEq,
        Zcash.Transaction.SignatureDigest.V3.i64Bytes_appendI64 value bounded, ?_⟩
      simp [saplingNode, balanceEq, empty]

/-- T.1's standalone source witness refines the linear five-word constructor. -/
theorem headerMessage_spec (view : Zcash.Transaction.V5.View) :
    HeaderMessage view (headerMessage view) := by
  refine ⟨appendUInt32 ByteArray.empty view.version.original,
    appendUInt32 ByteArray.empty view.groupId,
    appendUInt32 ByteArray.empty view.branchId,
    appendUInt32 ByteArray.empty view.lockTime,
    appendUInt32 ByteArray.empty view.expiryHeight,
    ?_, Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 view.groupId,
    Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 view.branchId,
    Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 view.lockTime,
    Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 view.expiryHeight, ?_⟩
  · exact Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 view.version.original
  · change OrderedJoin
      [appendUInt32 ByteArray.empty view.version.original,
        appendUInt32 ByteArray.empty view.groupId,
        appendUInt32 ByteArray.empty view.branchId,
        appendUInt32 ByteArray.empty view.lockTime,
        appendUInt32 ByteArray.empty view.expiryHeight]
      (appendUInt32
        (appendUInt32
          (appendUInt32
            (appendUInt32
              (appendUInt32 ByteArray.empty view.version.original)
              view.groupId)
            view.branchId)
          view.lockTime)
        view.expiryHeight)
    rw [appendUInt32_prefix
      (appendUInt32
        (appendUInt32
          (appendUInt32
            (appendUInt32 ByteArray.empty view.version.original)
            view.groupId)
          view.branchId)
        view.lockTime)
      view.expiryHeight,
      appendUInt32_prefix
        (appendUInt32
          (appendUInt32
            (appendUInt32 ByteArray.empty view.version.original)
            view.groupId)
          view.branchId)
        view.lockTime,
      appendUInt32_prefix
        (appendUInt32
          (appendUInt32 ByteArray.empty view.version.original)
          view.groupId)
        view.branchId,
      appendUInt32_prefix
        (appendUInt32 ByteArray.empty view.version.original)
        view.groupId]
    rw [ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc]
    exact .cons (.cons (.cons (.cons (.cons .nil))))

/-- The header node relation has no unspecified message or personalization choice. -/
theorem headerNode_spec (view : Zcash.Transaction.V5.View) :
    HeaderNodeSpec view (headerNode view) :=
  ⟨headerMessage view, headerMessage_spec view, rfl⟩

/-- T.1/T.2 refine directly from an exact V5 source; callers need only supply
the still-independent shielded branches. -/
theorem components_spec_of_source {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next)
    (sapling : SaplingNodeSpec view (saplingNode view))
    (orchard : OrchardNodeSpec view (orchardNode view)) :
    ComponentsSpec view (headerNode view) (transparentNode view) (saplingNode view) (orchardNode view) :=
  ⟨wire, headerNode_spec view, transparentNode_spec wire, sapling, orchard⟩

/-- Every exact V5 view determines all four independent ZIP-244 effect branches. -/
theorem components_spec_of_exact_source {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next) :
    ComponentsSpec view (headerNode view) (transparentNode view) (saplingNode view) (orchardNode view) :=
  components_spec_of_source wire (saplingNode_spec wire) (orchardNode_spec wire)


/-- The Sapling compact/memo/noncompact split has literal source endpoints. -/
theorem saplingOutput_partition_extents {cursor next : Cursor}
    {output : Sapling.WireV5.Output.View}
    (source : Sapling.WireV5.Output.ViewWireSpec cursor output next) :
    output.encCiphertextSpan.start = cursor.position + 96 ∧
      output.encCiphertextSpan.start + 52 + 512 = output.encCiphertextSpan.start + 564 ∧
      output.encCiphertextSpan.start + 564 + 16 = output.encCiphertextSpan.start + 580 ∧
      output.encCiphertextSpan.stop = output.encCiphertextSpan.start + 580 ∧
      output.outCiphertextSpan.start = output.encCiphertextSpan.stop ∧
      output.outCiphertextSpan.stop = next.position := by
  obtain ⟨start, stop, outgoingStart, outgoingStop⟩ := source.fixedOffsets
  refine ⟨start, by omega, by omega, ?_, ?_, outgoingStop⟩
  · rw [start, stop]
  · exact outgoingStart.trans stop.symm

/-- The Orchard compact/memo/noncompact split has the same exact 52/512/16 partition. -/
theorem orchardAction_partition_extents {cursor next : Cursor}
    {action : Orchard.WireV5.Action.View}
    (source : Orchard.WireV5.Action.ViewWireSpec cursor action next) :
    action.encCiphertext.start = cursor.position + 160 ∧
      action.encCiphertext.start + 52 + 512 = action.encCiphertext.start + 564 ∧
      action.encCiphertext.start + 564 + 16 = action.encCiphertext.start + 580 ∧
      action.encCiphertext.stop = action.encCiphertext.start + 580 ∧
      action.outCiphertext.start = action.encCiphertext.stop ∧
      action.outCiphertext.stop = next.position := by
  obtain ⟨start, stop, outgoingStart, outgoingStop⟩ := source.ciphertext_extents
  refine ⟨start, by omega, by omega, ?_, ?_, outgoingStop⟩
  · rw [start, stop]
  · exact outgoingStart.trans stop.symm

/-- V5's header preimage is exactly its five four-byte source words. -/
theorem headerMessage_size (view : Zcash.Transaction.V5.View) :
    (headerMessage view).size = 20 := by
  simp [headerMessage, appendUInt32, appendLE_size]

/-- Every active transparent/output-style parent has three raw child digest slots. -/
theorem three_child_parent_message_size (first second third : Digest) (suffix : ByteArray) :
    (message ByteArray.empty [first, second, third] suffix).size = 96 + suffix.size := by
  simp [message, ByteArray.size_append, first.property, second.property, third.property]

/-- The active transparent and Sapling-output parents have a 96-byte preimage. -/
theorem three_child_parent_empty_size (first second third : Digest) :
    (message ByteArray.empty [first, second, third] ByteArray.empty).size = 96 := by
  simpa using three_child_parent_message_size first second third ByteArray.empty

/-- The active Sapling-spend parent has exactly two raw child digest slots. -/
theorem two_child_parent_message_size (first second : Digest) (suffix : ByteArray) :
    (message ByteArray.empty [first, second] suffix).size = 64 + suffix.size := by
  simp [message, ByteArray.size_append, first.property, second.property]

/-- The TxID effect projection deliberately has no authorization proof or signature field. -/
theorem effectInputsAgree_refl (view : Zcash.Transaction.V5.View) :
    EffectInputsAgree view view := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- An absent transparent parent is its own empty-domain hash, never a parent of
three empty child hashes. -/
theorem transparentNodeSpec_absent {view : Zcash.Transaction.V5.View} {node : Node}
    (source : TransparentNodeSpec view node) (inputs : view.inputs = []) (outputs : view.outputs = []) :
    node = Node.leaf .v5Transparent (domain "ZTxIdTranspaHash") ByteArray.empty := by
  simpa [TransparentNodeSpec, inputs, outputs] using source

/-- An absent Sapling parent is likewise an empty-domain hash. -/
theorem saplingNodeSpec_absent {view : Zcash.Transaction.V5.View} {node : Node}
    (source : SaplingNodeSpec view node) (spends : view.sapling.spends = [])
    (outputs : view.sapling.outputs = []) :
    node = Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty := by
  simpa [SaplingNodeSpec, spends, outputs] using source

/-- Every active Sapling-spend source node identifies the one physical anchor it
repeats in each noncompact spend contribution. -/
theorem saplingSpendsNodeSpec_sharedAnchor {view : Zcash.Transaction.V5.View} {node : Node}
    (source : SaplingSpendsNodeSpec view node) (spends : view.sapling.spends ≠ []) :
    ∃ anchor, view.sapling.anchor = some anchor := by
  rw [SaplingSpendsNodeSpec, ite_eq_right spends] at source
  obtain ⟨anchor, _, _, _, _, anchorSource, _⟩ := source
  exact ⟨anchor, anchorSource⟩

/-- An absent Orchard parent is its specified personalized empty hash. -/
theorem orchardNodeSpec_absent {view : Zcash.Transaction.V5.View} {node : Node}
    (source : OrchardNodeSpec view node) (actions : view.orchard.actions = []) :
    node = Node.leaf .v5Orchard (domain "ZTxIdOrchardHash") ByteArray.empty := by
  simpa [OrchardNodeSpec, actions] using source

end Zcash.Transaction.Digest.V5
