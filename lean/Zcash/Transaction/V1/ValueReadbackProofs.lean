import Zcash.Transaction.V1.SourceBytesProofs

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- A value-level input together with the source view that materializes it. -/
private def InputValueWireSpec (cursor : Cursor) (input : Input) (next : Cursor) : Prop :=
  ∃ source : InputView, InputWireSpec cursor source next ∧
    source.previousOutput = input.previousOutput ∧
    source.sequence = input.sequence ∧
    source.scriptSig.extract cursor.bytes = input.scriptSig

/-- A value-level output together with the source view that materializes it. -/
private def OutputValueWireSpec (cursor : Cursor) (output : Output) (next : Cursor) : Prop :=
  ∃ source : OutputView, OutputWireSpec cursor source next ∧
    source.value = output.value ∧
    source.scriptPubKey.extract cursor.bytes = output.scriptPubKey

private def materializeInput (bytes : ByteArray) (input : InputView) : Input :=
  { previousOutput := input.previousOutput
    scriptSig := input.scriptSig.extract bytes
    sequence := input.sequence }

private def materializeOutput (bytes : ByteArray) (output : OutputView) : Output :=
  { value := output.value
    scriptPubKey := output.scriptPubKey.extract bytes }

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
      views.map (materializeInput cursor.bytes) = inputs := by
  induction steps with
  | nil =>
      exact ⟨[], Steps.nil _, rfl⟩
  | @cons count cursor after next input inputs sourceSpec tail induction =>
      rcases sourceSpec with ⟨source, sourceWire, previousOutputEq, sequenceEq, scriptEq⟩
      have afterBytes : after.bytes = cursor.bytes := inputWireSpec_bytes sourceWire
      rcases induction with ⟨views, viewSteps, materialized⟩
      have headMaterialized : materializeInput cursor.bytes source = input := by
        cases source
        cases input
        simp_all [materializeInput]
      refine ⟨source :: views, Steps.cons sourceWire viewSteps, ?_⟩
      simp only [List.map_cons]
      rw [headMaterialized]
      simpa [afterBytes] using materialized

private theorem outputSteps_views {count : Nat} {cursor next : Cursor} {outputs : List Output}
    (steps : Steps OutputValueWireSpec count cursor outputs next) :
    ∃ views, Steps OutputWireSpec count cursor views next ∧
      views.map (materializeOutput cursor.bytes) = outputs := by
  induction steps with
  | nil =>
      exact ⟨[], Steps.nil _, rfl⟩
  | @cons count cursor after next output outputs sourceSpec tail induction =>
      rcases sourceSpec with ⟨source, sourceWire, valueEq, scriptEq⟩
      have afterBytes : after.bytes = cursor.bytes := outputWireSpec_bytes sourceWire
      rcases induction with ⟨views, viewSteps, materialized⟩
      have headMaterialized : materializeOutput cursor.bytes source = output := by
        cases source
        cases output
        simp_all [materializeOutput]
      refine ⟨source :: views, Steps.cons sourceWire viewSteps, ?_⟩
      simp only [List.map_cons]
      rw [headMaterialized]
      simpa [afterBytes] using materialized

private theorem inputCounted_views {cursor next : Cursor} {inputs : List Input}
    (specified : CountedSpec InputValueWireSpec cursor inputs next) :
    ∃ views, CountedSpec InputWireSpec cursor views next ∧
      views.map (materializeInput cursor.bytes) = inputs := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterBytes : afterCount.bytes = cursor.bytes := by
    rcases compactSpec with ⟨width, canonical, consumes⟩
    exact consumes.bytes_eq
  rcases inputSteps_views steps with ⟨views, viewSteps, materialized⟩
  have materializedAtCursor : views.map (materializeInput cursor.bytes) = inputs := by
    simpa [afterBytes] using materialized
  refine ⟨views, ⟨count, afterCount, compactSpec, ?_, viewSteps⟩, materializedAtCursor⟩
  calc
    views.length = (views.map (materializeInput cursor.bytes)).length := by simp
    _ = inputs.length := congrArg List.length materializedAtCursor
    _ = count := lengthEq

private theorem outputCounted_views {cursor next : Cursor} {outputs : List Output}
    (specified : CountedSpec OutputValueWireSpec cursor outputs next) :
    ∃ views, CountedSpec OutputWireSpec cursor views next ∧
      views.map (materializeOutput cursor.bytes) = outputs := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  have afterBytes : afterCount.bytes = cursor.bytes := by
    rcases compactSpec with ⟨width, canonical, consumes⟩
    exact consumes.bytes_eq
  rcases outputSteps_views steps with ⟨views, viewSteps, materialized⟩
  have materializedAtCursor : views.map (materializeOutput cursor.bytes) = outputs := by
    simpa [afterBytes] using materialized
  refine ⟨views, ⟨count, afterCount, compactSpec, ?_, viewSteps⟩, materializedAtCursor⟩
  calc
    views.length = (views.map (materializeOutput cursor.bytes)).length := by simp
    _ = outputs.length := congrArg List.length materializedAtCursor
    _ = count := lengthEq

private theorem appendI64_spec_with_suffix (out : ByteArray) (value : Int)
    (suffix : ByteArray) (bounded : I64InRange value) :
    I64Spec
      { bytes := appendI64 out value ++ suffix
        position := out.size
        limit := (appendI64 out value).size + suffix.size }
      value
      { bytes := appendI64 out value ++ suffix
        position := out.size + 8
        limit := (appendI64 out value).size + suffix.size } := by
  let target : Cursor :=
    { bytes := appendI64 out value ++ suffix
      position := out.size
      limit := (appendI64 out value).size + suffix.size }
  have targetValid : target.Valid := by
    constructor
    · change out.size ≤ (appendI64 out value).size + suffix.size
      rw [appendI64_size]
      omega
    · change (appendI64 out value).size + suffix.size ≤
        (appendI64 out value ++ suffix).size
      rw [ByteArray.size_append]
      exact Nat.le_refl _
  have targetFits : target.position + 8 ≤ target.limit := by
    change out.size + 8 ≤ (appendI64 out value).size + suffix.size
    rw [appendI64_size]
    omega
  have same : ∀ index, index < 8 →
      byteAt (appendI64 out value) (out.size + index) =
        byteAt (appendI64 out value ++ suffix) (out.size + index) := by
    intro index within
    symm
    apply byteAt_append_prefix
    change out.size + index < (appendLE out 8 (i64Bits value)).size
    rw [appendLE_size]
    omega
  simpa [target, Cursor.advance, appendI64, appendLE_size] using
    (I64Spec.relink (appendI64_spec out value bounded) targetValid targetFits same)

private theorem appendVarBytes_spec_with_suffix (out payload suffix : ByteArray)
    (bounded : payload.size ≤ maxCompactSize64) :
    let header := appendCompactSize64 out payload.size
    let encoded := appendVarBytes out payload
    let bytes := encoded ++ suffix
    let span : Span := { start := header.size, stop := encoded.size }
    VarBytesSpec
      { bytes, position := out.size, limit := encoded.size + suffix.size }
      span
      { bytes, position := encoded.size, limit := encoded.size + suffix.size } ∧
      span.extract bytes = payload := by
  dsimp
  let header := appendCompactSize64 out payload.size
  have encoded_eq : appendVarBytes out payload = header ++ payload := by
    simp [header, appendVarBytes, ByteArray.fastAppend_eq]
  have header_size : header.size = out.size + compactSizeWidth payload.size := by
    simp [header, appendCompactSize64_size]
  have encoded_size : (appendVarBytes out payload).size = header.size + payload.size := by
    rw [encoded_eq, ByteArray.size_append]
  have compact : CompactSize64Spec
      { bytes := header ++ (payload ++ suffix), position := out.size,
        limit := header.size + (payload ++ suffix).size }
      payload.size
      { bytes := header ++ (payload ++ suffix),
        position := out.size + compactSizeWidth payload.size,
        limit := header.size + (payload ++ suffix).size } := by
    simpa [header, ByteArray.size_append, Nat.add_assoc] using
      (appendCompactSize64_spec_with_suffix out payload.size (payload ++ suffix) bounded)
  refine ⟨?_, ?_⟩
  · refine ⟨payload.size,
      { bytes := appendVarBytes out payload ++ suffix, position := header.size,
        limit := (appendVarBytes out payload).size + suffix.size }, ?_, ?_⟩
    · simpa [encoded_eq, header_size, ByteArray.append_assoc, ByteArray.size_append,
        Nat.add_assoc] using compact
    · refine ⟨?_, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · change header.size ≤ (appendVarBytes out payload).size + suffix.size
          rw [encoded_size]
          omega
        · change (appendVarBytes out payload).size + suffix.size ≤
            (appendVarBytes out payload ++ suffix).size
          rw [ByteArray.size_append]
          exact Nat.le_refl _
      · simp [Cursor.advance, encoded_size]
      · change (appendVarBytes out payload).size ≤
          (appendVarBytes out payload).size + suffix.size
        omega
  · change (appendVarBytes out payload ++ suffix).extract header.size
      (appendVarBytes out payload).size = payload
    rw [encoded_size, encoded_eq, ByteArray.append_assoc]
    calc
      (header ++ (payload ++ suffix)).extract header.size (header.size + payload.size) =
          (payload ++ suffix).extract 0 payload.size := by
        simpa using ByteArray.extract_append_size_add
          (a := header) (b := payload ++ suffix) (i := 0) (j := payload.size)
      _ = payload := ByteArray.extract_append_eq_left (a := payload) (b := suffix) rfl

set_option maxHeartbeats 800000 in
private theorem appendInput_value_spec_with_suffix (leading suffix : ByteArray) (input : Input)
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

private theorem appendOutput_value_spec_with_suffix (leading suffix : ByteArray) (output : Output)
    (valueBound : I64Representable output.value)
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

/-- V1 writes extend an existing accumulator without changing its prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  rcases value with ⟨version, inputs, outputs, lockTime⟩
  let ver := VersionWord.append ByteArray.empty version
  let ins := appendCounted ver appendInput inputs
  let outs := appendCounted ins appendOutput outputs
  have versionEq : VersionWord.append leading version = leading ++ ver :=
    appendLE_prefix leading 4 version.original.toNat
  have inputEq : appendCounted (leading ++ ver) appendInput inputs = leading ++ ins := by
    rw [appendCounted_prefix appendInput _ appendInput_prefix (leading ++ ver)]
    dsimp [ins]
    rw [appendCounted_prefix appendInput _ appendInput_prefix ver, ByteArray.append_assoc]
  have outputEq : appendCounted (leading ++ ins) appendOutput outputs = leading ++ outs := by
    rw [appendCounted_prefix appendOutput _ appendOutput_prefix (leading ++ ins)]
    dsimp [outs]
    rw [appendCounted_prefix appendOutput _ appendOutput_prefix ins, ByteArray.append_assoc]
  change appendUInt32 (appendCounted (appendCounted (VersionWord.append leading version)
    appendInput inputs) appendOutput outputs) lockTime = leading ++ appendUInt32 outs lockTime
  rw [versionEq, inputEq, outputEq]
  rw [appendUInt32_prefix (leading ++ outs) lockTime, appendUInt32_prefix outs lockTime,
    ByteArray.append_assoc]

/-- A representable V1 value has its independent grammar at any position where
the encoder appends it. The suffix is not part of the transaction. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (wellFormed : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨version, inputs, outputs, lockTime⟩
  rcases wellFormed with
    ⟨selected, inputsBound, outputsBound, inputScriptsBound, outputFieldsBound⟩
  let versionBytes := VersionWord.append leading version
  let inputBytes := appendCounted versionBytes appendInput inputs
  let outputBytes := appendCounted inputBytes appendOutput outputs
  let lockBytes := appendUInt32 ByteArray.empty lockTime
  let written := appendUInt32 outputBytes lockTime
  let allBytes := written ++ suffix
  have inputBytes_eq :
      inputBytes = versionBytes ++ appendCounted ByteArray.empty appendInput inputs :=
    appendCounted_prefix appendInput _ appendInput_prefix versionBytes inputs
  have outputBytes_eq :
      outputBytes = inputBytes ++ appendCounted ByteArray.empty appendOutput outputs :=
    appendCounted_prefix appendOutput _ appendOutput_prefix inputBytes outputs
  have allBytes_outputs : allBytes = outputBytes ++ (lockBytes ++ suffix) := by
    simp only [allBytes, written, appendUInt32_prefix outputBytes lockTime, lockBytes,
      ByteArray.append_assoc]
  have allBytes_inputs :
      allBytes = inputBytes ++
        (appendCounted ByteArray.empty appendOutput outputs ++ (lockBytes ++ suffix)) := by
    rw [allBytes_outputs, outputBytes_eq, ByteArray.append_assoc]
  have allBytes_version :
      allBytes = versionBytes ++
        (appendCounted ByteArray.empty appendInput inputs ++
          (appendCounted ByteArray.empty appendOutput outputs ++ (lockBytes ++ suffix))) := by
    rw [allBytes_inputs, inputBytes_eq, ByteArray.append_assoc]
  have inputSource : CountedSpec InputValueWireSpec
      ⟨allBytes, versionBytes.size, allBytes.size⟩ inputs
      ⟨allBytes, inputBytes.size, allBytes.size⟩ := by
    rw [allBytes_inputs]
    exact appendCounted_spec_with_suffix_of_mem InputValueWireSpec appendInput
      _ appendInput_prefix versionBytes inputs
      (appendCounted ByteArray.empty appendOutput outputs ++ (lockBytes ++ suffix))
      (fun before after input member =>
        appendInput_value_spec_with_suffix before after input (inputScriptsBound input member))
      inputsBound
  have outputSource : CountedSpec OutputValueWireSpec
      ⟨allBytes, inputBytes.size, allBytes.size⟩ outputs
      ⟨allBytes, outputBytes.size, allBytes.size⟩ := by
    rw [allBytes_outputs]
    exact appendCounted_spec_with_suffix_of_mem OutputValueWireSpec appendOutput
      _ appendOutput_prefix inputBytes outputs (lockBytes ++ suffix)
      (fun before after output member =>
        appendOutput_value_spec_with_suffix before after output
          (outputFieldsBound output member).1 (outputFieldsBound output member).2)
      outputsBound
  obtain ⟨inputViews, inputViewsSpec, inputMaterialized⟩ := inputCounted_views inputSource
  obtain ⟨outputViews, outputViewsSpec, outputMaterialized⟩ := outputCounted_views outputSource
  have versionBound : version.original.toNat < 256 ^ 4 := by
    simpa [LEValueInRange] using VersionWord.original_in_LE_range version
  have versionSpec : VersionWord.WireSpec
      ⟨allBytes, leading.size, allBytes.size⟩ version
      ⟨allBytes, versionBytes.size, allBytes.size⟩ := by
    refine ⟨?_, VersionWord.split_exact version⟩
    rw [allBytes_version]
    simpa [versionBytes, VersionWord.append, ByteArray.size_append, appendLE_size] using
      (appendLE_spec_with_suffix leading 4 version.original.toNat
        (appendCounted ByteArray.empty appendInput inputs ++
          (appendCounted ByteArray.empty appendOutput outputs ++ (lockBytes ++ suffix))) versionBound)
  have lockBound : lockTime.toNat < 256 ^ 4 := by
    simpa [UInt32.size] using lockTime.toNat_lt_size
  have lockSpec : UInt32WireSpec
      ⟨allBytes, outputBytes.size, allBytes.size⟩ lockTime
      ⟨allBytes, written.size, allBytes.size⟩ := by
    refine ⟨lockTime.toNat, ?_, UInt32.ofNat_toNat.symm⟩
    simpa [allBytes, written, appendUInt32, ByteArray.size_append, appendLE_size] using
      (appendLE_spec_with_suffix outputBytes 4 lockTime.toNat suffix lockBound)
  let cursor : Cursor := ⟨allBytes, leading.size, allBytes.size⟩
  let view : View := ⟨cursor, ⟨leading.size, written.size⟩, version, inputViews, outputViews, lockTime⟩
  refine ⟨view, ⟨rfl, rfl, rfl, _, _, _, versionSpec, selected, inputViewsSpec, outputViewsSpec,
    lockSpec⟩, ?_⟩
  change (⟨version, inputViews.map (materializeInput allBytes),
    outputViews.map (materializeOutput allBytes), lockTime⟩ : Value) = ⟨version, inputs, outputs, lockTime⟩
  rw [inputMaterialized, outputMaterialized]

theorem decode_encode (value : Value) (wellFormed : value.WellFormed) :
    ∃ view,
      decodeExact
        { bytes := append ByteArray.empty value, position := 0,
          limit := (append ByteArray.empty value).size } = .ok view ∧
        view.materialize = value := by
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value wellFormed
  exact ⟨view, (decodeExact_view_iff _ _).mpr (by simpa using source), same⟩

/-- Exact decoding of a successful checked encoding recovers its materialized value. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view,
      decodeExact { bytes, position := 0, limit := bytes.size } = .ok view ∧
        view.materialize = value := by
  rcases (encode_eq_some_iff value bytes).mp encoded with ⟨wellFormed, bytesEq⟩
  subst bytes
  exact decode_encode value wellFormed

end Zcash.Transaction.V1
