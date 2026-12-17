module

public import Zcash.Transaction.SignatureDigest.V4.Exec
public import Zcash.Transaction.SignatureDigest.V4.SourceBytes
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView)
private def prefixFields (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits spends saplingOutputs : Digest) : List ByteArray :=
  [appendLE ByteArray.empty 4 view.version.original.toNat,
    appendUInt32 ByteArray.empty view.groupId, prevouts.val, sequences.val, outputs.val, joinSplits.val,
    spends.val, saplingOutputs.val, appendUInt32 ByteArray.empty view.lockTime,
    appendUInt32 ByteArray.empty view.expiryHeight, appendI64 ByteArray.empty view.saplingBalance,
    appendUInt32 ByteArray.empty context.rawHashType]

private theorem finalPrefix_fields (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits spends saplingOutputs : Digest) :
    finalPrefix view context prevouts sequences outputs joinSplits spends saplingOutputs =
      (prefixFields view context prevouts sequences outputs joinSplits spends saplingOutputs).foldr
        (· ++ ·) ByteArray.empty := by
  unfold finalPrefix appendRawHashType
  rw [appendUInt32_prefix _ context.rawHashType, appendI64_prefix _ view.saplingBalance,
    appendUInt32_prefix _ view.expiryHeight, appendUInt32_prefix _ view.lockTime,
    ByteArray.fastAppend_eq, ByteArray.fastAppend_eq, ByteArray.fastAppend_eq, ByteArray.fastAppend_eq,
    ByteArray.fastAppend_eq, ByteArray.fastAppend_eq,
    appendUInt32_prefix (appendLE ByteArray.empty 4 view.version.original.toNat) view.groupId]
  simp only [prefixFields, List.foldr_cons, List.foldr_nil, ByteArray.append_empty, ByteArray.append_assoc]

private def encodedSuffix (input : InputView) (scriptCode : ByteArray) (amount : Int) : List ByteArray :=
  [V3.appendOutPoint ByteArray.empty input.previousOutput,
    appendCompactSize64 ByteArray.empty scriptCode.size, scriptCode,
    appendI64 ByteArray.empty amount, appendUInt32 ByteArray.empty input.sequence]

private theorem append_suffix (out : ByteArray) (input : InputView) (scriptCode : ByteArray) (amount : Int) :
    appendUInt32 (appendI64 (appendVarBytes (V3.appendOutPoint out input.previousOutput) scriptCode)
      amount) input.sequence = out ++ (encodedSuffix input scriptCode amount).foldr (· ++ ·) ByteArray.empty := by
  rw [appendUInt32_prefix, appendI64_prefix, appendVarBytes_prefix, V3.appendOutPoint_prefix]
  simp only [encodedSuffix, appendVarBytes, ByteArray.fastAppend_eq,
    List.foldr_cons, List.foldr_nil, ByteArray.append_empty, ByteArray.append_assoc]

private theorem finalMessage_fields {view : Zcash.Transaction.V4.View} {context : Context}
    (balanceBound : I64InRange view.saplingBalance)
    (prevouts sequences outputs joinSplits spends saplingOutputs : Digest) (message : ByteArray) :
    FinalMessage view context prevouts sequences outputs joinSplits spends saplingOutputs message ↔
      ∃ suffix, (match context.target with
        | .noTransparentInput => suffix = []
        | .transparent index scriptCode amount =>
          match view.inputs[index]? with
          | none => False
          | some input =>
            ∃ outpoint scriptLength spentAmount sequence,
              OutPointBytes input.previousOutput outpoint ∧ CompactSizeBytes scriptCode.size scriptLength ∧
                I64Bytes amount spentAmount ∧ UInt32Bytes input.sequence sequence ∧
                suffix = [outpoint, scriptLength, scriptCode, spentAmount, sequence]) ∧
        OrderedJoin (prefixFields view context prevouts sequences outputs joinSplits spends saplingOutputs ++ suffix) message := by
  constructor
  · rintro ⟨header, group, previous, sequence, output, joinSplit, spend, saplingOutput,
      lock, expiry, balance, word, suffix, headerBytes, groupBytes, rfl, rfl, rfl, rfl, rfl, rfl,
      lockBytes, expiryBytes, balanceBytes, wordBytes, ends, assembled⟩
    refine ⟨suffix, ends, ?_⟩
    have headerEq := headerBytes.2.trans (V3.uint32Bytes_appendUInt32 view.version.original).2.symm
    have groupEq := groupBytes.2.trans (V3.uint32Bytes_appendUInt32 view.groupId).2.symm
    have lockEq := lockBytes.2.trans (V3.uint32Bytes_appendUInt32 view.lockTime).2.symm
    have expiryEq := expiryBytes.2.trans (V3.uint32Bytes_appendUInt32 view.expiryHeight).2.symm
    have balanceEq := balanceBytes.2.trans (V3.i64Bytes_appendI64 _ balanceBound).2.symm
    have wordEq := wordBytes.2.trans (V3.uint32Bytes_appendUInt32 context.rawHashType).2.symm
    simpa only [prefixFields, headerEq, appendUInt32, groupEq, lockEq, expiryEq, balanceEq, wordEq] using assembled
  · rintro ⟨suffix, ends, assembled⟩
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, suffix,
      V3.uint32Bytes_appendUInt32 view.version.original, V3.uint32Bytes_appendUInt32 view.groupId,
      rfl, rfl, rfl, rfl, rfl, rfl, V3.uint32Bytes_appendUInt32 view.lockTime,
      V3.uint32Bytes_appendUInt32 view.expiryHeight, V3.i64Bytes_appendI64 _ balanceBound,
      V3.uint32Bytes_appendUInt32 context.rawHashType, ends, assembled⟩

/-- The selected branch is serialized in little-endian order in exactly the
same 16-byte parameter-block personalization as in ZIP 143. -/
theorem finalPersonalization_iff (branchId : UInt32) (person : Personalization) :
    finalPersonalization branchId = person ↔ FinalPersonalization branchId person :=
  V3.finalPersonalization_iff branchId person

set_option maxHeartbeats 800000 in
/-- Exact source field order, six raw digest slots and signed balance, followed
by the full raw word and only the selected transparent suffix. The source
wire grammar proves the encoded balance is representable as signed i64. -/
theorem finalMessage_iff {view : Zcash.Transaction.V4.View} {context : Context}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context) (prevouts sequences outputs joinSplits spends saplingOutputs : Digest)
    (message : ByteArray) :
    finalMessage view context prevouts sequences outputs joinSplits spends saplingOutputs = some message ↔
      FinalMessage view context prevouts sequences outputs joinSplits spends saplingOutputs message := by
  obtain ⟨_, _, balance, _⟩ := wire.valueBalance_original
  rw [finalMessage_fields (I64Spec_value_range balance)]
  cases target : context.target with
  | noTransparentInput =>
    simp only [finalMessage, target, Option.some.injEq, finalPrefix_fields]
    constructor
    · rintro rfl
      refine ⟨[], rfl, ?_⟩
      simpa using V3.orderedJoin_foldr
        (prefixFields view context prevouts sequences outputs joinSplits spends saplingOutputs)
    · rintro ⟨_, rfl, assembled⟩
      simpa using (V3.orderedJoin_eq_foldr assembled).symm
  | transparent index scriptCode amount =>
    cases selected : view.inputs[index]? with
    | none => simp [finalMessage, target, selected]
    | some input =>
      have bounded := valid.2
      rw [target] at bounded
      simp only [finalMessage, target, selected, Option.some.injEq, appendOutPoint]
      rw [append_suffix, finalPrefix_fields, ← V3.append_foldr_fields]
      constructor
      · rintro rfl
        exact ⟨encodedSuffix input scriptCode amount,
          ⟨_, _, _, _, V3.appendOutPoint_source _, V3.compactSizeBytes_appendCompactSize64 _ bounded.2.1,
            V3.i64Bytes_appendI64 _ bounded.2.2, V3.uint32Bytes_appendUInt32 _, rfl⟩,
          V3.orderedJoin_foldr _⟩
      · rintro ⟨suffix, ⟨outpoint, scriptLen, spent, sequence, point, script, amountBytes,
          seqBytes, rfl⟩, assembled⟩
        have scriptEq := script.2.trans (V3.compactSizeBytes_appendCompactSize64 _ script.1).2.symm
        have amountEq := amountBytes.2.trans (V3.i64Bytes_appendI64 _ amountBytes.1).2.symm
        have sequenceEq := seqBytes.2.trans (V3.uint32Bytes_appendUInt32 input.sequence).2.symm
        rw [V3.outPointBytes_eq_appendOutPoint point, scriptEq, amountEq, sequenceEq] at assembled
        exact (V3.orderedJoin_eq_foldr assembled).symm

end Zcash.Transaction.SignatureDigest.V4
