module

public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Transaction.SignatureDigest.V3.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView)

private theorem sourceLE_appendLE (width value : Nat) :
    sourceLE width value = appendLE ByteArray.empty width value := by
  induction width generalizing value with
  | zero => rfl
  | succ width induction =>
    simp only [sourceLE, appendLE]
    rw [appendLE_prefix, induction, ByteArray.fastAppend_eq]

/-- The independent little-endian source bytes refine the efficient writer. -/
theorem leBytes_appendLE (width value : Nat) (bounded : LEValueInRange width value) :
    LEBytes width value (appendLE ByteArray.empty width value) :=
  ⟨bounded, (sourceLE_appendLE width value).symm⟩

private theorem sourceCompactSize_appendCompactSize64 (value : Nat) :
    sourceCompactSize value = appendCompactSize64 ByteArray.empty value := by
  by_cases short : value ≤ 252
  · simp [sourceCompactSize, appendCompactSize64, short, sourceLE_appendLE]
  by_cases medium : value ≤ 65_535
  · simp [sourceCompactSize, appendCompactSize64, short, medium, sourceLE_appendLE,
      ByteArray.fastAppend_eq, ← appendLE_prefix]
  by_cases long : value ≤ 4_294_967_295
  · simp [sourceCompactSize, appendCompactSize64, short, medium, long, sourceLE_appendLE,
      ByteArray.fastAppend_eq, ← appendLE_prefix]
  · simp [sourceCompactSize, appendCompactSize64, short, medium, long, sourceLE_appendLE,
      ByteArray.fastAppend_eq, ← appendLE_prefix]

/-- The independent CompactSize relation refines the canonical writer. -/
theorem compactSizeBytes_appendCompactSize64 (value : Nat) (bounded : value ≤ maxCompactSize64) :
    CompactSizeBytes value (appendCompactSize64 ByteArray.empty value) :=
  ⟨bounded, (sourceCompactSize_appendCompactSize64 value).symm⟩

theorem uint32Bytes_appendUInt32 (value : UInt32) :
    UInt32Bytes value (appendUInt32 ByteArray.empty value) := by
  refine leBytes_appendLE 4 value.toNat ?_
  simpa [LEValueInRange] using value.toNat_lt_size

theorem i64Bytes_appendI64 (value : Int) (bounded : I64InRange value) :
    I64Bytes value (appendI64 ByteArray.empty value) := by
  refine ⟨bounded, ?_⟩
  change appendLE ByteArray.empty 8 (i64Bits value) = sourceLE 8 (sourceI64Word value)
  simpa [i64Bits, sourceI64Word] using (sourceLE_appendLE 8 (i64Bits value)).symm

theorem orderedJoin_eq_foldr {fields : List ByteArray} {bytes : ByteArray}
    (joined : OrderedJoin fields bytes) : bytes = fields.foldr (· ++ ·) ByteArray.empty := by
  induction joined with
  | nil => rfl
  | cons _ rest => simp only [List.foldr_cons, rest]

theorem orderedJoin_foldr (fields : List ByteArray) :
    OrderedJoin fields (fields.foldr (· ++ ·) ByteArray.empty) := by
  induction fields with
  | nil => exact .nil
  | cons _ _ rest => exact .cons rest

theorem appendOutPoint_prefix (out : ByteArray) (point : Zcash.Types.OutPoint) :
    appendOutPoint out point = out ++ appendOutPoint ByteArray.empty point := by
  unfold appendOutPoint
  rw [appendUInt32_prefix (point.hash.appendWireBytes out), appendHash32_prefix out,
    appendUInt32_prefix (point.hash.appendWireBytes ByteArray.empty), ByteArray.append_assoc]

theorem appendOutPoint_fields (point : Zcash.Types.OutPoint) :
    appendOutPoint ByteArray.empty point =
      point.hash.toWireBytes ++ appendUInt32 ByteArray.empty point.index := by
  rw [appendOutPoint, appendUInt32_prefix, Zcash.Types.Hash32.appendWireBytes_eq, ByteArray.empty_append]

theorem appendOutPoint_source (point : Zcash.Types.OutPoint) :
    OutPointBytes point (appendOutPoint ByteArray.empty point) := by
  refine ⟨point.hash.toWireBytes, appendUInt32 ByteArray.empty point.index, rfl,
    uint32Bytes_appendUInt32 point.index, ?_⟩
  rw [appendOutPoint_fields]
  simpa using orderedJoin_foldr [point.hash.toWireBytes, appendUInt32 ByteArray.empty point.index]

theorem outPointBytes_eq_appendOutPoint {point : Zcash.Types.OutPoint} {bytes : ByteArray}
    (specified : OutPointBytes point bytes) : bytes = appendOutPoint ByteArray.empty point := by
  obtain ⟨hash, index, hashEq, indexBytes, joined⟩ := specified
  have indexEq := indexBytes.2.trans (uint32Bytes_appendUInt32 point.index).2.symm
  rw [orderedJoin_eq_foldr joined, appendOutPoint_fields]
  simp [Hash32Bytes] at hashEq
  simp [hashEq, indexEq]

/-- The constructed personalization commits the supplied branch in LE32 order. -/
theorem finalPersonalization_iff (branchId : UInt32) (person : Personalization) :
    finalPersonalization branchId = person ↔ FinalPersonalization branchId person := by
  let branch := appendLE ByteArray.empty 4 branchId.toNat
  have branchBytes : LEBytes 4 branchId.toNat branch := uint32Bytes_appendUInt32 branchId
  have encoded : (finalPersonalization branchId).val = sigHashPrefix ++ branch := by
    change (finalPersonalization branchId).val = sigHashPrefix ++ appendLE ByteArray.empty 4 branchId.toNat
    rw [← appendLE_prefix]
    simp [finalPersonalization, appendLE, Nat.div_div_eq_div_mul]
  constructor
  · rintro rfl
    refine ⟨branch, branchBytes, ?_⟩
    rw [encoded]
    simpa using orderedJoin_foldr [sigHashPrefix, branch]
  · rintro ⟨sourceBranch, sourceBytes, joined⟩
    have branchEq := sourceBytes.2.trans branchBytes.2.symm
    apply Subtype.ext
    rw [encoded, orderedJoin_eq_foldr joined, branchEq]
    simp

private def prefixFields (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) : List ByteArray :=
  [appendLE ByteArray.empty 4 view.version.original.toNat,
    appendUInt32 ByteArray.empty view.groupId, prevouts.val, sequences.val, outputs.val, joinSplits.val,
    appendUInt32 ByteArray.empty view.lockTime, appendUInt32 ByteArray.empty view.expiryHeight,
    appendUInt32 ByteArray.empty context.rawHashType]

private theorem finalPrefix_fields (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) :
    finalPrefix view context prevouts sequences outputs joinSplits =
      (prefixFields view context prevouts sequences outputs joinSplits).foldr (· ++ ·) ByteArray.empty := by
  unfold finalPrefix appendRawHashType
  rw [appendUInt32_prefix _ context.rawHashType, appendUInt32_prefix _ view.expiryHeight,
    appendUInt32_prefix _ view.lockTime, ByteArray.fastAppend_eq, ByteArray.fastAppend_eq,
    ByteArray.fastAppend_eq, ByteArray.fastAppend_eq,
    appendUInt32_prefix (appendLE ByteArray.empty 4 view.version.original.toNat) view.groupId]
  simp only [prefixFields, List.foldr_cons, List.foldr_nil, ByteArray.append_empty, ByteArray.append_assoc]

private def suffixFields (input : InputView) (scriptCode : ByteArray) (amount : Int) : List ByteArray :=
  [appendOutPoint ByteArray.empty input.previousOutput,
    appendCompactSize64 ByteArray.empty scriptCode.size, scriptCode,
    appendI64 ByteArray.empty amount, appendUInt32 ByteArray.empty input.sequence]

private theorem finalSuffix_fields (out : ByteArray) (input : InputView)
    (scriptCode : ByteArray) (amount : Int) :
    appendUInt32 (appendI64 (appendVarBytes (appendOutPoint out input.previousOutput) scriptCode)
      amount) input.sequence = out ++ (suffixFields input scriptCode amount).foldr (· ++ ·) ByteArray.empty := by
  rw [appendUInt32_prefix, appendI64_prefix, appendVarBytes_prefix, appendOutPoint_prefix]
  simp only [suffixFields, appendVarBytes, ByteArray.fastAppend_eq,
    List.foldr_cons, List.foldr_nil, ByteArray.append_empty, ByteArray.append_assoc]

theorem append_foldr_fields (head tail : List ByteArray) :
    (head ++ tail).foldr (· ++ ·) ByteArray.empty =
      head.foldr (· ++ ·) ByteArray.empty ++ tail.foldr (· ++ ·) ByteArray.empty := by
  induction head with
  | nil => simp
  | cons _ _ rest => simp [rest, ByteArray.append_assoc]

private def suffixRelation (view : Zcash.Transaction.V3.View) (context : Context)
    (suffix : List ByteArray) : Prop :=
  match context.target with
  | .noTransparentInput => suffix = []
  | .transparent index scriptCode amount =>
    match view.inputs[index]? with
    | none => False
    | some input =>
      ∃ outpoint scriptLength spentAmount sequence,
        OutPointBytes input.previousOutput outpoint ∧ CompactSizeBytes scriptCode.size scriptLength ∧
          I64Bytes amount spentAmount ∧ UInt32Bytes input.sequence sequence ∧
          suffix = [outpoint, scriptLength, scriptCode, spentAmount, sequence]

private theorem suffix_source (input : InputView) (scriptCode : ByteArray) (amount : Int)
    {view : Zcash.Transaction.V3.View} {context : Context} {index : Nat}
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input) (valid : ContextValid view context) :
    suffixRelation view context (suffixFields input scriptCode amount) := by
  have bounded := valid.2
  rw [target] at bounded
  simp only [suffixRelation, target, selected]
  exact ⟨_, _, _, _, appendOutPoint_source _, compactSizeBytes_appendCompactSize64 _ bounded.2.1,
    i64Bytes_appendI64 _ bounded.2.2, uint32Bytes_appendUInt32 _, rfl⟩

private theorem suffix_eq_fields {input : InputView} {scriptCode : ByteArray} {amount : Int}
    {view : Zcash.Transaction.V3.View} {context : Context} {index : Nat} {suffix : List ByteArray}
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input) (described : suffixRelation view context suffix) :
    suffix = suffixFields input scriptCode amount := by
  simp only [suffixRelation, target, selected] at described
  obtain ⟨outpoint, scriptLength, spentAmount, sequence, point, script, amountBytes, sequenceBytes, tailEq⟩ := described
  have scriptEq := script.2.trans (compactSizeBytes_appendCompactSize64 _ script.1).2.symm
  have amountEq := amountBytes.2.trans (i64Bytes_appendI64 _ amountBytes.1).2.symm
  have sequenceEq := sequenceBytes.2.trans (uint32Bytes_appendUInt32 input.sequence).2.symm
  rw [tailEq, outPointBytes_eq_appendOutPoint point, scriptEq, amountEq, sequenceEq]
  rfl

private theorem finalMessage_fields {view : Zcash.Transaction.V3.View} {context : Context}
    (prevouts sequences outputs joinSplits : Digest) (bytes : ByteArray) :
    FinalMessage view context prevouts sequences outputs joinSplits bytes ↔
      ∃ suffix, suffixRelation view context suffix ∧
        OrderedJoin (prefixFields view context prevouts sequences outputs joinSplits ++ suffix) bytes := by
  constructor
  · rintro ⟨header, group, previous, sequence, output, joinSplit, lock, expiry, word, suffix,
      headerBytes, groupBytes, previousEq, sequenceEq, outputEq, joinSplitEq, lockBytes,
      expiryBytes, wordBytes, ends, assembled⟩
    refine ⟨suffix, ends, ?_⟩
    have headerEq := headerBytes.2.trans (sourceLE_appendLE _ _)
    have groupEq := groupBytes.2.trans (uint32Bytes_appendUInt32 view.groupId).2.symm
    have lockEq := lockBytes.2.trans (uint32Bytes_appendUInt32 view.lockTime).2.symm
    have expiryEq := expiryBytes.2.trans (uint32Bytes_appendUInt32 view.expiryHeight).2.symm
    have wordEq := wordBytes.2.trans (uint32Bytes_appendUInt32 context.rawHashType).2.symm
    unfold DigestBytes at previousEq sequenceEq outputEq joinSplitEq
    simpa only [prefixFields, headerEq, groupEq, previousEq, sequenceEq, outputEq, joinSplitEq,
      lockEq, expiryEq, wordEq] using assembled
  · rintro ⟨suffix, ends, assembled⟩
    exact ⟨_, _, _, _, _, _, _, _, _, suffix, uint32Bytes_appendUInt32 view.version.original,
      uint32Bytes_appendUInt32 view.groupId, rfl, rfl, rfl, rfl, uint32Bytes_appendUInt32 view.lockTime,
      uint32Bytes_appendUInt32 view.expiryHeight, uint32Bytes_appendUInt32 context.rawHashType,
      ends, assembled⟩

/-- With checked context bounds, the executable final preimage is exactly the
independent concatenation of source fields and the selected transparent suffix. -/
theorem finalMessage_iff {view : Zcash.Transaction.V3.View} {context : Context}
    (valid : ContextValid view context) (prevouts sequences outputs joinSplits : Digest)
    (bytes : ByteArray) :
    finalMessage view context prevouts sequences outputs joinSplits = some bytes ↔
      FinalMessage view context prevouts sequences outputs joinSplits bytes := by
  rw [finalMessage_fields]
  cases target : context.target with
  | noTransparentInput =>
    simp only [finalMessage, target, Option.some.injEq, finalPrefix_fields]
    constructor
    · rintro rfl
      refine ⟨[], by simp [suffixRelation, target], ?_⟩
      simpa using orderedJoin_foldr (prefixFields view context prevouts sequences outputs joinSplits)
    · rintro ⟨suffix, ends, assembled⟩
      have empty : suffix = [] := by simpa [suffixRelation, target] using ends
      subst suffix
      simpa using (orderedJoin_eq_foldr assembled).symm
  | transparent index scriptCode amount =>
    cases selected : view.inputs[index]? with
    | none => simp [finalMessage, target, selected, suffixRelation]
    | some input =>
      simp only [finalMessage, target, selected, Option.some.injEq, finalSuffix_fields,
        finalPrefix_fields, ← append_foldr_fields]
      constructor
      · rintro rfl
        exact ⟨suffixFields input scriptCode amount, suffix_source input scriptCode amount target selected valid,
          orderedJoin_foldr _⟩
      · rintro ⟨suffix, ends, assembled⟩
        rw [suffix_eq_fields target selected ends] at assembled
        exact (orderedJoin_eq_foldr assembled).symm

end Zcash.Transaction.SignatureDigest.V3
