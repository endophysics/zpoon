module

public import Zcash.Transaction.Transparent.Wire.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- A value-level input together with the source view that materializes it. -/
def InputValueWireSpec (cursor : Cursor) (input : Input) (next : Cursor) : Prop :=
  ∃ source : InputView, InputWireSpec cursor source next ∧
    source.previousOutput = input.previousOutput ∧
    source.sequence = input.sequence ∧
    source.scriptSig.extract cursor.bytes = input.scriptSig

/-- A value-level output together with the source view that materializes it. -/
def OutputValueWireSpec (cursor : Cursor) (output : Output) (next : Cursor) : Prop :=
  ∃ source : OutputView, OutputWireSpec cursor source next ∧
    source.value = output.value ∧
    source.scriptPubKey.extract cursor.bytes = output.scriptPubKey

private theorem inputWireSpec_bytes {cursor : Cursor} {input : InputView} {next : Cursor}
    (specified : InputWireSpec cursor input next) : next.bytes = cursor.bytes := by
  rcases specified with
    ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
  rcases hashSpec with ⟨hashRaw, hashLE, hashEq⟩
  rcases indexSpec with ⟨indexRaw, indexLE, indexEq⟩
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, compactCanonical, compactConsumes⟩
  rcases sequenceSpec with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  calc
    next.bytes = afterScript.bytes := sequenceLE.1.bytes_eq
    _ = afterCount.bytes := bytesSpec.1.bytes_eq
    _ = afterIndex.bytes := compactConsumes.bytes_eq
    _ = afterHash.bytes := indexLE.1.bytes_eq
    _ = cursor.bytes := hashLE.1.bytes_eq

private theorem outputWireSpec_bytes {cursor : Cursor} {output : OutputView} {next : Cursor}
    (specified : OutputWireSpec cursor output next) : next.bytes = cursor.bytes := by
  change RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at specified
  rcases specified with ⟨afterValue, valueSpec, scriptSpec⟩
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, compactCanonical, compactConsumes⟩
  calc
    next.bytes = afterCount.bytes := bytesSpec.1.bytes_eq
    _ = afterValue.bytes := compactConsumes.bytes_eq
    _ = cursor.bytes := valueSpec.1.bytes_eq

private theorem inputValueWireMinimum : ElementMinimum 41 InputValueWireSpec := by
  intro cursor input next specified
  rcases specified with ⟨source, sourceSpec, previousOutputEq, sequenceEq, scriptEq⟩
  exact inputWireMinimum sourceSpec

private theorem outputValueWireMinimum : ElementMinimum 9 OutputValueWireSpec := by
  intro cursor output next specified
  rcases specified with ⟨source, sourceSpec, valueEq, scriptEq⟩
  exact outputWireMinimum sourceSpec

private theorem inputSteps_views {count : Nat} {cursor next : Cursor} {inputs : List Input}
    (steps : Steps InputValueWireSpec count cursor inputs next) :
    ∃ views, Steps InputWireSpec count cursor views next ∧
      views.map (InputView.materialize cursor.bytes) = inputs := by
  induction steps with
  | nil =>
      exact ⟨[], Steps.nil _, rfl⟩
  | @cons count cursor after next input inputs sourceSpec tail induction =>
      rcases sourceSpec with ⟨source, sourceWire, previousOutputEq, sequenceEq, scriptEq⟩
      have afterBytes : after.bytes = cursor.bytes := inputWireSpec_bytes sourceWire
      rcases induction with ⟨views, viewSteps, materialized⟩
      have headMaterialized : InputView.materialize cursor.bytes source = input := by
        cases source
        cases input
        simp_all [InputView.materialize]
      refine ⟨source :: views, Steps.cons sourceWire viewSteps, ?_⟩
      simp only [List.map_cons]
      rw [headMaterialized]
      simpa [afterBytes] using materialized

private theorem outputSteps_views {count : Nat} {cursor next : Cursor} {outputs : List Output}
    (steps : Steps OutputValueWireSpec count cursor outputs next) :
    ∃ views, Steps OutputWireSpec count cursor views next ∧
      views.map (OutputView.materialize cursor.bytes) = outputs := by
  induction steps with
  | nil =>
      exact ⟨[], Steps.nil _, rfl⟩
  | @cons count cursor after next output outputs sourceSpec tail induction =>
      rcases sourceSpec with ⟨source, sourceWire, valueEq, scriptEq⟩
      have afterBytes : after.bytes = cursor.bytes := outputWireSpec_bytes sourceWire
      rcases induction with ⟨views, viewSteps, materialized⟩
      have headMaterialized : OutputView.materialize cursor.bytes source = output := by
        cases source
        cases output
        simp_all [OutputView.materialize]
      refine ⟨source :: views, Steps.cons sourceWire viewSteps, ?_⟩
      simp only [List.map_cons]
      rw [headMaterialized]
      simpa [afterBytes] using materialized

theorem inputCounted_views {cursor next : Cursor} {inputs : List Input}
    (specified : CountedSpec InputValueWireSpec cursor inputs next) :
    ∃ views, CountedSpec InputWireSpec cursor views next ∧
      views.map (InputView.materialize cursor.bytes) = inputs := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterBytes : afterCount.bytes = cursor.bytes := by
    rcases compactSpec with ⟨width, canonical, consumes⟩
    exact consumes.bytes_eq
  rcases inputSteps_views steps with ⟨views, viewSteps, materialized⟩
  have materializedAtCursor : views.map (InputView.materialize cursor.bytes) = inputs := by
    simpa [afterBytes] using materialized
  refine ⟨views, ⟨count, afterCount, compactSpec, ?_, viewSteps⟩, materializedAtCursor⟩
  calc
    views.length = (views.map (InputView.materialize cursor.bytes)).length := by simp
    _ = inputs.length := congrArg List.length materializedAtCursor
    _ = count := lengthEq

theorem outputCounted_views {cursor next : Cursor} {outputs : List Output}
    (specified : CountedSpec OutputValueWireSpec cursor outputs next) :
    ∃ views, CountedSpec OutputWireSpec cursor views next ∧
      views.map (OutputView.materialize cursor.bytes) = outputs := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterBytes : afterCount.bytes = cursor.bytes := by
    rcases compactSpec with ⟨width, canonical, consumes⟩
    exact consumes.bytes_eq
  rcases outputSteps_views steps with ⟨views, viewSteps, materialized⟩
  have materializedAtCursor : views.map (OutputView.materialize cursor.bytes) = outputs := by
    simpa [afterBytes] using materialized
  refine ⟨views, ⟨count, afterCount, compactSpec, ?_, viewSteps⟩, materializedAtCursor⟩
  calc
    views.length = (views.map (OutputView.materialize cursor.bytes)).length := by simp
    _ = outputs.length := congrArg List.length materializedAtCursor
    _ = count := lengthEq

set_option maxHeartbeats 800000 in
theorem appendInput_value_spec_with_suffix (leading suffix : ByteArray) (input : Input)
    (scriptBound : input.scriptSig.size ≤ maxCompactSize64) :
    InputValueWireSpec
      { bytes := leading ++ appendInput ByteArray.empty input ++ suffix
        position := leading.size
        limit := (leading ++ appendInput ByteArray.empty input ++ suffix).size }
      input
      { bytes := leading ++ appendInput ByteArray.empty input ++ suffix
        position := leading.size + (appendInput ByteArray.empty input).size
        limit := (leading ++ appendInput ByteArray.empty input ++ suffix).size } := by
  rcases input with ⟨previousOutput, scriptSig, sequence⟩
  rcases previousOutput with ⟨hash, index⟩
  let hashBytes := appendLE ByteArray.empty 32 hash.toNat
  let indexBytes := appendUInt32 ByteArray.empty index
  let scriptBytes := appendVarBytes ByteArray.empty scriptSig
  let sequenceBytes := appendUInt32 ByteArray.empty sequence
  have hashBound : hash.toNat < 256 ^ 32 := by
    have power : 2 ^ 256 = 256 ^ 32 := by decide
    rw [← power]
    exact hash.isLt
  have indexBound : index.toNat < 256 ^ 4 := by
    simpa [UInt32.size] using index.toNat_lt_size
  have sequenceBound : sequence.toNat < 256 ^ 4 := by
    simpa [UInt32.size] using sequence.toNat_lt_size
  have inputExpanded :
      appendInput ByteArray.empty { previousOutput := { hash, index }, scriptSig, sequence } =
        ((hashBytes ++ indexBytes) ++ scriptBytes) ++ sequenceBytes := by
    change appendUInt32 (appendVarBytes (appendUInt32 hashBytes index) scriptSig) sequence =
      ((hashBytes ++ indexBytes) ++ scriptBytes) ++ sequenceBytes
    rw [appendUInt32_prefix, appendVarBytes_prefix, appendUInt32_prefix]
  have hashPrefix : appendLE leading 32 hash.toNat = leading ++ hashBytes :=
    appendLE_prefix leading 32 hash.toNat
  have indexPrefix : appendLE (leading ++ hashBytes) 4 index.toNat =
      (leading ++ hashBytes) ++ indexBytes := by
    simpa only [indexBytes, appendUInt32] using
      (appendLE_prefix (leading ++ hashBytes) 4 index.toNat)
  have scriptPrefix : appendVarBytes (leading ++ hashBytes ++ indexBytes) scriptSig =
      (leading ++ hashBytes ++ indexBytes) ++ scriptBytes :=
    appendVarBytes_prefix _ _
  have sequencePrefix :
      appendLE (leading ++ hashBytes ++ indexBytes ++ scriptBytes) 4 sequence.toNat =
        (leading ++ hashBytes ++ indexBytes ++ scriptBytes) ++ sequenceBytes := by
    simpa only [sequenceBytes, appendUInt32] using
      (appendLE_prefix (leading ++ hashBytes ++ indexBytes ++ scriptBytes) 4 sequence.toNat)
  have hashSpec := appendLE_spec_with_suffix leading 32 hash.toNat
    (indexBytes ++ scriptBytes ++ sequenceBytes ++ suffix) hashBound
  have indexSpec := appendLE_spec_with_suffix (leading ++ hashBytes) 4 index.toNat
    (scriptBytes ++ sequenceBytes ++ suffix) indexBound
  have scriptSpec := appendVarBytes_spec_with_suffix
    (leading ++ hashBytes ++ indexBytes) scriptSig (sequenceBytes ++ suffix) scriptBound
  have sequenceSpec := appendLE_spec_with_suffix
    (leading ++ hashBytes ++ indexBytes ++ scriptBytes) 4 sequence.toNat suffix sequenceBound
  let scriptSpan : Span :=
    { start := (appendCompactSize64 (leading ++ hashBytes ++ indexBytes) scriptSig.size).size
      stop := (appendVarBytes (leading ++ hashBytes ++ indexBytes) scriptSig).size }
  have scriptSpanExpanded :
      scriptSpan =
        { start := (appendCompactSize64 (leading ++ hashBytes ++ indexBytes) scriptSig.size).size
          stop := ((leading ++ hashBytes ++ indexBytes) ++ scriptBytes).size } := by
    dsimp [scriptSpan]
    rw [scriptPrefix]
  have sequenceBytes_size : sequenceBytes.size = 4 := by
    have sizes := congrArg ByteArray.size sequencePrefix
    simp only [ByteArray.size_append, appendLE_size] at sizes
    omega
  refine ⟨{ previousOutput := { hash, index }, scriptSig := scriptSpan, sequence },
    ?_, rfl, rfl, ?_⟩
  · refine ⟨
      { bytes := leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix,
        position := (leading ++ hashBytes).size,
        limit := (leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix).size },
      { bytes := leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix,
        position := (leading ++ hashBytes ++ indexBytes).size,
        limit := (leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix).size },
      { bytes := leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix,
        position := (leading ++ hashBytes ++ indexBytes ++ scriptBytes).size,
        limit := (leading ++ appendInput ByteArray.empty
          { previousOutput := { hash, index }, scriptSig, sequence } ++ suffix).size },
      ?_, ?_, ?_, ?_⟩
    · exact ⟨hash.toNat, by
        simpa only [inputExpanded, hashPrefix, hashBytes, ByteArray.append_assoc,
          ByteArray.size_append, ByteArray.size_empty, Nat.add_assoc, appendUInt32,
          appendLE_size] using hashSpec,
        by simp⟩
    · exact ⟨index.toNat, by
        simpa only [inputExpanded, indexPrefix, hashBytes, indexBytes, ByteArray.append_assoc,
          ByteArray.size_append, ByteArray.size_empty, Nat.add_assoc, appendUInt32,
          appendLE_size] using indexSpec,
        UInt32.ofNat_toNat.symm⟩
    · have scriptRaw := scriptSpec.1
      rw [scriptPrefix] at scriptRaw
      rw [scriptSpanExpanded, inputExpanded]
      simpa only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] using scriptRaw
    · exact ⟨sequence.toNat, by
        have sequenceRaw := sequenceSpec
        rw [sequencePrefix] at sequenceRaw
        rw [inputExpanded]
        simpa only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc,
          sequenceBytes_size] using
          sequenceRaw,
        UInt32.ofNat_toNat.symm⟩
  · have extractRaw := scriptSpec.2
    rw [scriptPrefix] at extractRaw
    rw [inputExpanded]
    change scriptSpan.extract _ = scriptSig
    rw [scriptSpanExpanded]
    simpa only [ByteArray.append_assoc] using extractRaw

theorem appendOutput_value_spec_with_suffix (leading suffix : ByteArray) (output : Output)
    (valueBound : I64InRange output.value)
    (scriptBound : output.scriptPubKey.size ≤ maxCompactSize64) :
    OutputValueWireSpec
      { bytes := leading ++ appendOutput ByteArray.empty output ++ suffix
        position := leading.size
        limit := (leading ++ appendOutput ByteArray.empty output ++ suffix).size }
      output
      { bytes := leading ++ appendOutput ByteArray.empty output ++ suffix
        position := leading.size + (appendOutput ByteArray.empty output).size
        limit := (leading ++ appendOutput ByteArray.empty output ++ suffix).size } := by
  rcases output with ⟨value, scriptPubKey⟩
  let output : Output := ⟨value, scriptPubKey⟩
  let frame := leading ++ appendOutput ByteArray.empty output ++ suffix
  let start : Cursor := ⟨frame, leading.size, frame.size⟩
  let stop : Cursor :=
    ⟨frame, leading.size + (appendOutput ByteArray.empty output).size, frame.size⟩
  let valueBytes := appendI64 ByteArray.empty value
  let scriptBytes := appendVarBytes ByteArray.empty scriptPubKey
  have outputExpanded : appendOutput ByteArray.empty output = valueBytes ++ scriptBytes := by
    change appendVarBytes valueBytes scriptPubKey = valueBytes ++ scriptBytes
    exact appendVarBytes_prefix _ _
  have valuePrefix : appendI64 leading value = leading ++ valueBytes :=
    appendI64_prefix leading value
  have scriptPrefix : appendVarBytes (leading ++ valueBytes) scriptPubKey =
      (leading ++ valueBytes) ++ scriptBytes :=
    appendVarBytes_prefix _ _
  have valueBytes_size : valueBytes.size = 8 := by
    dsimp [valueBytes]
    simp [appendI64_size]
  have valueSpec := appendI64_spec_with_suffix leading value (scriptBytes ++ suffix) valueBound
  have scriptSpec := appendVarBytes_spec_with_suffix
    (leading ++ valueBytes) scriptPubKey suffix scriptBound
  let scriptSpan : Span :=
    { start := (appendCompactSize64 (leading ++ valueBytes) scriptPubKey.size).size
      stop := (appendVarBytes (leading ++ valueBytes) scriptPubKey).size }
  have scriptSpanExpanded :
      scriptSpan =
        { start := (appendCompactSize64 (leading ++ valueBytes) scriptPubKey.size).size
          stop := ((leading ++ valueBytes) ++ scriptBytes).size } := by
    dsimp [scriptSpan]
    rw [scriptPrefix]
  refine ⟨({ value := value, scriptPubKey := scriptSpan } : OutputView), ?_, rfl, ?_⟩
  · change RawOutputSpec start ⟨value, scriptSpan, stop⟩
    let afterValue : Cursor := ⟨frame, (leading ++ valueBytes).size, frame.size⟩
    refine ⟨afterValue, ?_, ?_⟩
    · have valueRaw := valueSpec
      rw [valuePrefix] at valueRaw
      dsimp [afterValue, start, frame, output]
      rw [outputExpanded]
      simpa only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc,
        valueBytes_size] using valueRaw
    · have scriptRaw := scriptSpec.1
      rw [scriptPrefix] at scriptRaw
      dsimp [afterValue, stop, frame, output]
      rw [outputExpanded, scriptSpanExpanded]
      simpa only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] using scriptRaw
  · have extractRaw := scriptSpec.2
    rw [scriptPrefix] at extractRaw
    dsimp [frame, output]
    rw [outputExpanded]
    change scriptSpan.extract _ = scriptPubKey
    rw [scriptSpanExpanded]
    simpa only [ByteArray.append_assoc] using extractRaw

theorem inputCounted_materialized {cursor next : Cursor} {views : List InputView}
    (wire : CountedSpec InputWireSpec cursor views next) :
    views.length ≤ maxCompactSize64 ∧
      ∀ value ∈ views.map (InputView.materialize cursor.bytes), value.WellFormed := by
  refine ⟨wire.length_bound, ?_⟩
  intro value member
  obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨first, last, source, bytes, _, _, _⟩ := wire.member_range inputWireMinimum present
  obtain ⟨_, count, _, countSource, scriptSize⟩ := source.script_length
  have bound := (inputWireSpec_script_bounds source).1
  rw [bytes] at bound
  change (item.scriptSig.extract cursor.bytes).size ≤ maxCompactSize64
  rw [Span.extract_size bound, scriptSize]
  exact CompactSize64Spec_value_range countSource

theorem outputCounted_materialized {cursor next : Cursor} {views : List OutputView}
    (wire : CountedSpec OutputWireSpec cursor views next) :
    views.length ≤ maxCompactSize64 ∧
      ∀ value ∈ views.map (OutputView.materialize cursor.bytes), value.WellFormed := by
  refine ⟨wire.length_bound, ?_⟩
  intro value member
  obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨first, last, source, bytes, _, _, _⟩ := wire.member_range outputWireMinimum present
  obtain ⟨_, count, _, countSource, scriptSize⟩ := source.script_length
  have bound := (outputWireSpec_script_bounds source).1
  rw [bytes] at bound
  obtain ⟨_, signed, _⟩ := source
  refine ⟨I64Spec_value_range signed, ?_⟩
  change (item.scriptPubKey.extract cursor.bytes).size ≤ maxCompactSize64
  rw [Span.extract_size bound, scriptSize]
  exact CompactSize64Spec_value_range countSource

end Zcash.Transaction.Transparent.Wire
