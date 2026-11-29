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


private theorem appendCounted_prefix {α : Type} (appendElement : ByteArray → α → ByteArray)
    (encodeElement : α → ByteArray) (appends : AppendElementSpec appendElement encodeElement)
    (out : ByteArray) (values : List α) :
    appendCounted out appendElement values =
      out ++ appendCounted ByteArray.empty appendElement values := by
  calc
    appendCounted out appendElement values =
        appendElements appendElement (appendCompactSize64 out values.length) values := rfl
    _ = appendCompactSize64 out values.length ++
        appendElements appendElement ByteArray.empty values :=
      appendElements_prefix appendElement encodeElement appends
        (appendCompactSize64 out values.length) values
    _ = (out ++ appendCompactSize64 ByteArray.empty values.length) ++
        appendElements appendElement ByteArray.empty values := by rw [appendCompactSize64_prefix]
    _ = out ++ (appendCompactSize64 ByteArray.empty values.length ++
        appendElements appendElement ByteArray.empty values) := ByteArray.append_assoc
    _ = out ++ appendCounted ByteArray.empty appendElement values := by
      congr 1
      exact (appendElements_prefix appendElement encodeElement appends
        (appendCompactSize64 ByteArray.empty values.length) values).symm


private theorem appendLE_spec_with_suffix (out : ByteArray) (width value : Nat)
    (suffix : ByteArray) (bounded : value < 256 ^ width) :
    LESpec width
      { bytes := appendLE out width value ++ suffix
        position := out.size
        limit := (appendLE out width value).size + suffix.size }
      value
      { bytes := appendLE out width value ++ suffix
        position := out.size + width
        limit := (appendLE out width value).size + suffix.size } := by
  let target : Cursor :=
    { bytes := appendLE out width value ++ suffix
      position := out.size
      limit := (appendLE out width value).size + suffix.size }
  have targetValid : target.Valid := by
    constructor
    · change out.size ≤ (appendLE out width value).size + suffix.size
      rw [appendLE_size]
      omega
    · change (appendLE out width value).size + suffix.size ≤
        (appendLE out width value ++ suffix).size
      rw [ByteArray.size_append]
      exact Nat.le_refl _
  have targetFits : target.position + width ≤ target.limit := by
    change out.size + width ≤ (appendLE out width value).size + suffix.size
    rw [appendLE_size]
    omega
  have same : ∀ index, index < width →
      byteAt (appendLE out width value) (out.size + index) =
        byteAt (appendLE out width value ++ suffix) (out.size + index) := by
    intro index within
    symm
    apply byteAt_append_prefix
    change out.size + index < (appendLE out width value).size
    rw [appendLE_size]
    omega
  simpa [target, Cursor.advance] using
    (LESpec.relink (appendLE_spec out width value bounded) targetValid targetFits same)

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


theorem decode_encode (value : Value) (wellFormed : value.WellFormed) :
    ∃ view,
      decodeExact
        { bytes := append ByteArray.empty value, position := 0,
          limit := (append ByteArray.empty value).size } = .ok view ∧
        view.materialize = value := by
  rcases value with ⟨version, inputs, outputs, lockTime⟩
  rcases wellFormed with
    ⟨selected, inputsBound, outputsBound, inputScriptsBound, outputFieldsBound⟩
  let versionBytes := VersionWord.append ByteArray.empty version
  let inputBytes := appendCounted versionBytes appendInput inputs
  let outputBytes := appendCounted inputBytes appendOutput outputs
  let lockBytes := appendUInt32 ByteArray.empty lockTime
  let allBytes := outputBytes ++ lockBytes
  have inputAppends : AppendElementSpec appendInput
      (fun input => appendInput ByteArray.empty input) := by
    intro out input
    exact appendInput_prefix out input
  have outputAppends : AppendElementSpec appendOutput
      (fun output => appendOutput ByteArray.empty output) := by
    intro out output
    exact appendOutput_prefix out output
  have inputBytes_eq :
      inputBytes = versionBytes ++ appendCounted ByteArray.empty appendInput inputs :=
    appendCounted_prefix appendInput (fun input => appendInput ByteArray.empty input)
      inputAppends versionBytes inputs
  have outputBytes_eq :
      outputBytes = inputBytes ++ appendCounted ByteArray.empty appendOutput outputs :=
    appendCounted_prefix appendOutput (fun output => appendOutput ByteArray.empty output)
      outputAppends inputBytes outputs
  have allBytes_inputs :
      allBytes = inputBytes ++
        (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes) := by
    calc
      allBytes = outputBytes ++ lockBytes := rfl
      _ = (inputBytes ++ appendCounted ByteArray.empty appendOutput outputs) ++ lockBytes := by
        rw [outputBytes_eq]
      _ = inputBytes ++
          (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes) :=
        ByteArray.append_assoc
  have allBytes_version :
      allBytes = versionBytes ++
        (appendCounted ByteArray.empty appendInput inputs ++
          (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes)) := by
    calc
      allBytes = inputBytes ++
          (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes) := allBytes_inputs
      _ = (versionBytes ++ appendCounted ByteArray.empty appendInput inputs) ++
          (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes) := by
        rw [inputBytes_eq]
      _ = versionBytes ++
          (appendCounted ByteArray.empty appendInput inputs ++
            (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes)) :=
        ByteArray.append_assoc
  have allBytes_lock : allBytes = appendUInt32 outputBytes lockTime := by
    calc
      allBytes = outputBytes ++ lockBytes := rfl
      _ = outputBytes ++ appendUInt32 ByteArray.empty lockTime := rfl
      _ = appendUInt32 outputBytes lockTime := (appendUInt32_prefix outputBytes lockTime).symm
  have allBytes_eq : allBytes = append ByteArray.empty
      { version, inputs, outputs, lockTime } := by
    change outputBytes ++ appendUInt32 ByteArray.empty lockTime =
      appendUInt32 outputBytes lockTime
    exact (appendUInt32_prefix outputBytes lockTime).symm
  have inputSource : CountedSpec InputValueWireSpec
      { bytes := allBytes, position := versionBytes.size, limit := allBytes.size }
      inputs
      { bytes := allBytes, position := inputBytes.size, limit := allBytes.size } := by
    rw [allBytes_inputs]
    exact appendCounted_spec_with_suffix_of_mem InputValueWireSpec appendInput
      (fun input => appendInput ByteArray.empty input) inputAppends versionBytes inputs
      (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes)
      (fun leading suffix input member =>
        appendInput_value_spec_with_suffix leading suffix input
          (inputScriptsBound input member))
      inputsBound
  have outputSource : CountedSpec OutputValueWireSpec
      { bytes := allBytes, position := inputBytes.size, limit := allBytes.size }
      outputs
      { bytes := allBytes, position := outputBytes.size, limit := allBytes.size } := by
    change CountedSpec OutputValueWireSpec
      { bytes := outputBytes ++ lockBytes, position := inputBytes.size,
        limit := (outputBytes ++ lockBytes).size }
      outputs
      { bytes := outputBytes ++ lockBytes, position := outputBytes.size,
        limit := (outputBytes ++ lockBytes).size }
    exact appendCounted_spec_with_suffix_of_mem OutputValueWireSpec appendOutput
      (fun output => appendOutput ByteArray.empty output) outputAppends inputBytes outputs lockBytes
      (fun leading suffix output member =>
        appendOutput_value_spec_with_suffix leading suffix output
          (outputFieldsBound output member).1 (outputFieldsBound output member).2)
      outputsBound
  rcases inputCounted_views inputSource with
    ⟨inputViews, inputViewsSpec, inputMaterialized⟩
  rcases outputCounted_views outputSource with
    ⟨outputViews, outputViewsSpec, outputMaterialized⟩
  have versionBound : version.original.toNat < 256 ^ 4 := by
    simpa [LEValueInRange] using VersionWord.original_in_LE_range version
  have versionSpec : VersionWord.WireSpec
      { bytes := allBytes, position := 0, limit := allBytes.size }
      version
      { bytes := allBytes, position := versionBytes.size, limit := allBytes.size } := by
    refine ⟨?_, VersionWord.split_exact version⟩
    rw [allBytes_version]
    simpa [versionBytes, VersionWord.append, ByteArray.size_append, appendLE_size] using
      (appendLE_spec_with_suffix ByteArray.empty 4 version.original.toNat
        (appendCounted ByteArray.empty appendInput inputs ++
          (appendCounted ByteArray.empty appendOutput outputs ++ lockBytes)) versionBound)
  have lockBound : lockTime.toNat < 256 ^ 4 := by
    simpa [UInt32.size] using lockTime.toNat_lt_size
  have lockSpec : UInt32WireSpec
      { bytes := allBytes, position := outputBytes.size, limit := allBytes.size }
      lockTime
      { bytes := allBytes, position := allBytes.size, limit := allBytes.size } := by
    refine ⟨lockTime.toNat, ?_, UInt32.ofNat_toNat.symm⟩
    rw [allBytes_lock]
    simpa [appendUInt32, ByteArray.size_append, appendLE_size] using
      (appendLE_spec_with_suffix outputBytes 4 lockTime.toNat ByteArray.empty lockBound)
  let cursor : Cursor := { bytes := allBytes, position := 0, limit := allBytes.size }
  let view : View :=
    { cursor
      span := { start := 0, stop := allBytes.size }
      version
      inputs := inputViews
      outputs := outputViews
      lockTime }
  have viewSpec : ViewWireSpec cursor view { cursor with position := cursor.limit } := by
    refine ⟨rfl, rfl, rfl,
      (show Cursor from
        { bytes := allBytes, position := versionBytes.size, limit := allBytes.size }),
      (show Cursor from
        { bytes := allBytes, position := inputBytes.size, limit := allBytes.size }),
      (show Cursor from
        { bytes := allBytes, position := outputBytes.size, limit := allBytes.size }),
      ?_, selected, ?_, ?_, ?_⟩
    · simpa [cursor, view] using versionSpec
    · simpa [cursor, view] using inputViewsSpec
    · simpa [cursor, view] using outputViewsSpec
    · simpa [cursor, view] using lockSpec
  have decoded : decodeExact cursor = .ok view :=
    (decodeExact_view_iff cursor view).mpr viewSpec
  have materialized : view.materialize =
      ({ version := version, inputs := inputs, outputs := outputs, lockTime := lockTime } : Value) := by
    change
      ({ version := version
         inputs := inputViews.map (materializeInput allBytes)
         outputs := outputViews.map (materializeOutput allBytes)
         lockTime := lockTime } : Value) =
        ({ version := version, inputs := inputs, outputs := outputs, lockTime := lockTime } : Value)
    rw [inputMaterialized, outputMaterialized]
  refine ⟨view, ?_, materialized⟩
  simpa only [cursor, ← allBytes_eq] using decoded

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
