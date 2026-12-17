module

public import Zcash.Transaction.Transparent.Wire.Proofs

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- Writing an input extends the accumulator by that input's canonical bytes. -/
theorem appendInput_prefix (out : ByteArray) (input : Input) :
    appendInput out input = out ++ appendInput ByteArray.empty input := by
  change appendUInt32
      (appendVarBytes
        (appendUInt32 (appendLE out 32 input.previousOutput.hash.toNat)
          input.previousOutput.index)
        input.scriptSig)
      input.sequence =
    out ++ appendUInt32
      (appendVarBytes
        (appendUInt32 (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
          input.previousOutput.index)
        input.scriptSig)
      input.sequence
  have encoded :
      appendUInt32
          (appendVarBytes
            (appendUInt32
              (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
              input.previousOutput.index)
            input.scriptSig)
          input.sequence =
        ((appendLE ByteArray.empty 32 input.previousOutput.hash.toNat ++
            appendUInt32 ByteArray.empty input.previousOutput.index) ++
          appendVarBytes ByteArray.empty input.scriptSig) ++
          appendUInt32 ByteArray.empty input.sequence := by
    calc
      appendUInt32
          (appendVarBytes
            (appendUInt32
              (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
              input.previousOutput.index)
            input.scriptSig)
          input.sequence =
          appendVarBytes
            (appendUInt32
              (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
              input.previousOutput.index)
            input.scriptSig ++ appendUInt32 ByteArray.empty input.sequence :=
        appendUInt32_prefix _ _
      _ = (appendUInt32
            (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
            input.previousOutput.index ++
          appendVarBytes ByteArray.empty input.scriptSig) ++
          appendUInt32 ByteArray.empty input.sequence := by
        rw [appendVarBytes_prefix]
      _ = ((appendLE ByteArray.empty 32 input.previousOutput.hash.toNat ++
            appendUInt32 ByteArray.empty input.previousOutput.index) ++
          appendVarBytes ByteArray.empty input.scriptSig) ++
          appendUInt32 ByteArray.empty input.sequence := by
        rw [appendUInt32_prefix]
  calc
    appendUInt32
        (appendVarBytes
          (appendUInt32 (appendLE out 32 input.previousOutput.hash.toNat)
            input.previousOutput.index)
          input.scriptSig)
        input.sequence =
        ((appendLE out 32 input.previousOutput.hash.toNat ++
            appendUInt32 ByteArray.empty input.previousOutput.index) ++
          appendVarBytes ByteArray.empty input.scriptSig) ++
          appendUInt32 ByteArray.empty input.sequence := by
      rw [appendUInt32_prefix, appendVarBytes_prefix, appendUInt32_prefix]
    _ = out ++ (((appendLE ByteArray.empty 32 input.previousOutput.hash.toNat ++
            appendUInt32 ByteArray.empty input.previousOutput.index) ++
          appendVarBytes ByteArray.empty input.scriptSig) ++
          appendUInt32 ByteArray.empty input.sequence) := by
      rw [appendLE_prefix]
      simp only [ByteArray.append_assoc]
    _ = out ++ appendUInt32
        (appendVarBytes
          (appendUInt32 (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
            input.previousOutput.index)
          input.scriptSig)
        input.sequence :=
      congrArg (fun suffix => out ++ suffix) encoded.symm

/-- Writing an output extends the accumulator by that output's canonical bytes. -/
theorem appendOutput_prefix (out : ByteArray) (output : Output) :
    appendOutput out output = out ++ appendOutput ByteArray.empty output := by
  change appendVarBytes (appendI64 out output.value) output.scriptPubKey =
    out ++ appendVarBytes (appendI64 ByteArray.empty output.value) output.scriptPubKey
  calc
    appendVarBytes (appendI64 out output.value) output.scriptPubKey =
        appendI64 out output.value ++ appendVarBytes ByteArray.empty output.scriptPubKey :=
      appendVarBytes_prefix _ _
    _ = (out ++ appendI64 ByteArray.empty output.value) ++
        appendVarBytes ByteArray.empty output.scriptPubKey := by
      rw [appendI64_prefix]
    _ = out ++ (appendI64 ByteArray.empty output.value ++
        appendVarBytes ByteArray.empty output.scriptPubKey) := ByteArray.append_assoc
    _ = out ++ appendVarBytes (appendI64 ByteArray.empty output.value) output.scriptPubKey :=
      congrArg (fun suffix => out ++ suffix)
        (appendVarBytes_prefix (appendI64 ByteArray.empty output.value)
          output.scriptPubKey).symm

theorem input_append_extract {cursor : Cursor} {input : InputView} {next : Cursor}
    (specified : InputWireSpec cursor input next) :
    cursor.bytes.extract cursor.position next.position =
      appendInput ByteArray.empty (InputView.materialize cursor.bytes input) := by
  rcases specified with
    ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
  rcases hashSpec with ⟨hashRaw, hashLE, hashEq⟩
  rcases indexSpec with ⟨indexRaw, indexLE, indexEq⟩
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, canonical, compactConsumes⟩
  rcases sequenceSpec with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  have hashExtract :
      cursor.bytes.extract cursor.position afterHash.position =
        appendLE ByteArray.empty 32 input.previousOutput.hash.toNat :=
    Hash32WireSpec.source_extract_eq_appendLE ⟨hashRaw, hashLE, hashEq⟩
  have afterHashBytes : afterHash.bytes = cursor.bytes := hashLE.1.bytes_eq
  have afterIndexBytes : afterIndex.bytes = cursor.bytes :=
    indexLE.1.bytes_eq.trans afterHashBytes
  have afterScriptBytes : afterScript.bytes = cursor.bytes :=
    bytesSpec.1.bytes_eq.trans (compactConsumes.bytes_eq.trans afterIndexBytes)
  have indexExtract :
      cursor.bytes.extract afterHash.position afterIndex.position =
        appendUInt32 ByteArray.empty input.previousOutput.index := by
    simpa only [afterHashBytes] using
      (appendUInt32_extract_of_spec ⟨indexRaw, indexLE, indexEq⟩).symm
  have scriptExtract :
      cursor.bytes.extract afterIndex.position afterScript.position =
        appendVarBytes ByteArray.empty (input.scriptSig.extract cursor.bytes) := by
    simpa [afterIndexBytes] using
      (appendVarBytes_extract_of_spec ByteArray.empty
        ⟨scriptCount, afterCount, ⟨compactWidth, canonical, compactConsumes⟩, bytesSpec⟩).symm
  have sequenceExtract :
      cursor.bytes.extract afterScript.position next.position =
        appendUInt32 ByteArray.empty input.sequence := by
    simpa only [afterScriptBytes] using
      (appendUInt32_extract_of_spec ⟨sequenceRaw, sequenceLE, sequenceEq⟩).symm
  have scriptConsumes : afterIndex.Consumes afterScript (compactWidth + scriptCount) :=
    Cursor.Consumes.trans compactConsumes bytesSpec.1
  have hashOrder : cursor.position ≤ afterHash.position := by
    have position := hashLE.1.position_eq
    omega
  have indexOrder : afterHash.position ≤ afterIndex.position := by
    have position := indexLE.1.position_eq
    omega
  have scriptOrder : afterIndex.position ≤ afterScript.position := by
    have position := scriptConsumes.position_eq
    omega
  have sequenceOrder : afterScript.position ≤ next.position := by
    have position := sequenceLE.1.position_eq
    omega
  have hashToEnd : afterHash.position ≤ next.position := by omega
  have indexToEnd : afterIndex.position ≤ next.position := by omega
  have scriptToEnd : afterScript.position ≤ next.position := by omega
  have splitHash :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterHash.position ++
          cursor.bytes.extract afterHash.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterHash.position hashOrder hashToEnd
  have splitIndex :
      cursor.bytes.extract afterHash.position next.position =
        cursor.bytes.extract afterHash.position afterIndex.position ++
          cursor.bytes.extract afterIndex.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterIndex.position indexOrder indexToEnd
  have splitScript :
      cursor.bytes.extract afterIndex.position next.position =
        cursor.bytes.extract afterIndex.position afterScript.position ++
          cursor.bytes.extract afterScript.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterScript.position scriptOrder scriptToEnd
  change cursor.bytes.extract cursor.position next.position =
    appendUInt32
      (appendVarBytes
        (appendUInt32 (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
          input.previousOutput.index)
        (input.scriptSig.extract cursor.bytes))
      input.sequence
  calc
    cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterHash.position ++
          (cursor.bytes.extract afterHash.position afterIndex.position ++
            (cursor.bytes.extract afterIndex.position afterScript.position ++
              cursor.bytes.extract afterScript.position next.position)) := by
      rw [splitHash, splitIndex, splitScript]
    _ = appendLE ByteArray.empty 32 input.previousOutput.hash.toNat ++
          (appendUInt32 ByteArray.empty input.previousOutput.index ++
            (appendVarBytes ByteArray.empty (input.scriptSig.extract cursor.bytes) ++
              appendUInt32 ByteArray.empty input.sequence)) := by
      rw [hashExtract, indexExtract, scriptExtract, sequenceExtract]
    _ = ((appendLE ByteArray.empty 32 input.previousOutput.hash.toNat ++
          appendUInt32 ByteArray.empty input.previousOutput.index) ++
        appendVarBytes ByteArray.empty (input.scriptSig.extract cursor.bytes)) ++
        appendUInt32 ByteArray.empty input.sequence := by
      simp only [← ByteArray.append_assoc]
    _ = appendUInt32
        (appendVarBytes
          (appendUInt32 (appendLE ByteArray.empty 32 input.previousOutput.hash.toNat)
            input.previousOutput.index)
          (input.scriptSig.extract cursor.bytes))
        input.sequence := by
      rw [← appendUInt32_prefix, ← appendVarBytes_prefix, ← appendUInt32_prefix]

theorem output_append_extract {cursor : Cursor} {output : OutputView} {next : Cursor}
    (specified : OutputWireSpec cursor output next) :
    cursor.bytes.extract cursor.position next.position =
      appendOutput ByteArray.empty (OutputView.materialize cursor.bytes output) := by
  change RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at specified
  rcases specified with ⟨afterValue, valueSpec, scriptSpec⟩
  have valueExtract :
      cursor.bytes.extract cursor.position afterValue.position =
        appendI64 ByteArray.empty output.value :=
    appendI64_extract_of_spec valueSpec
  have afterValueBytes : afterValue.bytes = cursor.bytes := valueSpec.1.bytes_eq
  have scriptExtract :
      cursor.bytes.extract afterValue.position next.position =
        appendVarBytes ByteArray.empty (output.scriptPubKey.extract cursor.bytes) := by
    simpa [afterValueBytes] using
      (appendVarBytes_extract_of_spec ByteArray.empty scriptSpec).symm
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, canonical, compactConsumes⟩
  have scriptConsumes : afterValue.Consumes next (compactWidth + scriptCount) :=
    Cursor.Consumes.trans compactConsumes bytesSpec.1
  have valueOrder : cursor.position ≤ afterValue.position := by
    have position := valueSpec.1.position_eq
    omega
  have scriptOrder : afterValue.position ≤ next.position := by
    have position := scriptConsumes.position_eq
    omega
  have split :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterValue.position ++
          cursor.bytes.extract afterValue.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterValue.position valueOrder scriptOrder
  change cursor.bytes.extract cursor.position next.position =
    appendVarBytes (appendI64 ByteArray.empty output.value)
      (output.scriptPubKey.extract cursor.bytes)
  calc
    cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterValue.position ++
          cursor.bytes.extract afterValue.position next.position := split
    _ = appendI64 ByteArray.empty output.value ++
          appendVarBytes ByteArray.empty (output.scriptPubKey.extract cursor.bytes) := by
      rw [valueExtract, scriptExtract]
    _ = appendVarBytes (appendI64 ByteArray.empty output.value)
          (output.scriptPubKey.extract cursor.bytes) := by
      rw [← appendVarBytes_prefix]

end Zcash.Transaction.Transparent.Wire
