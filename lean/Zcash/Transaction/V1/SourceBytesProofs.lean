import Zcash.Transaction.V1.Proofs

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

private def inputValue (bytes : ByteArray) (input : InputView) : Input :=
  { previousOutput := input.previousOutput
    scriptSig := input.scriptSig.extract bytes
    sequence := input.sequence }

private def outputValue (bytes : ByteArray) (output : OutputView) : Output :=
  { value := output.value
    scriptPubKey := output.scriptPubKey.extract bytes }

/-- A varbytes writer extends the accumulator by the canonical length and payload. -/
theorem appendVarBytes_prefix (out bytes : ByteArray) :
    appendVarBytes out bytes = out ++ appendVarBytes ByteArray.empty bytes := by
  change (appendCompactSize64 out bytes.size).fastAppend bytes =
    out ++ (appendCompactSize64 ByteArray.empty bytes.size).fastAppend bytes
  rw [appendCompactSize64_prefix, ByteArray.fastAppend_eq, ByteArray.fastAppend_eq]
  exact ByteArray.append_assoc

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

private theorem input_append_extract {cursor : Cursor} {input : InputView} {next : Cursor}
    (specified : InputWireSpec cursor input next) :
    cursor.bytes.extract cursor.position next.position =
      appendInput ByteArray.empty (inputValue cursor.bytes input) := by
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

private theorem output_append_extract {cursor : Cursor} {output : OutputView} {next : Cursor}
    (specified : OutputWireSpec cursor output next) :
    cursor.bytes.extract cursor.position next.position =
      appendOutput ByteArray.empty (outputValue cursor.bytes output) := by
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

private theorem steps_preserve_bytes {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum count : Nat}
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next) :
    next.bytes = cursor.bytes := by
  induction steps with
  | nil => rfl
  | cons element tail induction =>
      rcases minimumBound element with ⟨_, bytesEq, _, _, _⟩
      exact induction.trans bytesEq

private theorem countedSpec_bytes_eq {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next) :
    next.bytes = cursor.bytes := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  rcases compactSpec with ⟨width, canonical, compactConsumes⟩
  exact (steps_preserve_bytes minimumBound steps).trans compactConsumes.bytes_eq

private theorem countedSpec_position_le {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next) :
    cursor.position ≤ next.position := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  rcases compactSpec with ⟨width, canonical, compactConsumes⟩
  have countPosition := compactConsumes.position_eq
  have stepsBound := steps_minimum_bound minimumBound steps
  omega

private theorem steps_append_extract_with_base {α β : Type}
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → β → ByteArray) (materialize : ByteArray → α → β)
    (base : ByteArray)
    (appends : AppendElementSpec
      (fun out value => appendElement out (materialize base value))
      (fun value => appendElement ByteArray.empty (materialize base value)))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes = base →
      cursor.bytes.extract cursor.position next.position =
        appendElement ByteArray.empty (materialize base value))
    {count : Nat} {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (steps : Steps elementSpec count cursor values next)
    (bytesEq : cursor.bytes = base) :
    appendElements (fun out value => appendElement out (materialize base value))
      ByteArray.empty values = cursor.bytes.extract cursor.position next.position := by
  induction steps with
  | nil => simp [appendElements]
  | @cons count cursor after next value values element tail induction =>
      rcases minimumBound element with ⟨_, afterBytes, _, firstBound, _⟩
      have firstOrder : cursor.position ≤ after.position := by omega
      have tailBound := steps_minimum_bound minimumBound tail
      have tailOrder : after.position ≤ next.position := by omega
      have headExtract := elementExtract element bytesEq
      have tailExtract := induction (afterBytes.trans bytesEq)
      calc
        appendElements (fun out value => appendElement out (materialize base value))
            ByteArray.empty (value :: values) =
            appendElements (fun out value => appendElement out (materialize base value))
              (appendElement ByteArray.empty (materialize base value)) values := rfl
        _ = appendElement ByteArray.empty (materialize base value) ++
            appendElements (fun out value => appendElement out (materialize base value))
              ByteArray.empty values :=
          appendElements_prefix
            (fun out value => appendElement out (materialize base value))
            (fun value => appendElement ByteArray.empty (materialize base value))
            appends (appendElement ByteArray.empty (materialize base value)) values
        _ = cursor.bytes.extract cursor.position after.position ++
            after.bytes.extract after.position next.position := by
          rw [← headExtract, tailExtract]
        _ = cursor.bytes.extract cursor.position after.position ++
            cursor.bytes.extract after.position next.position := by rw [afterBytes]
        _ = cursor.bytes.extract cursor.position next.position :=
          (ByteArray.extract_eq_extract_append_extract after.position firstOrder tailOrder).symm

private theorem appendCounted_extract_with_base {α β : Type} (out : ByteArray)
    (elementSpec : Cursor → α → Cursor → Prop) (minimum : Nat)
    (appendElement : ByteArray → β → ByteArray) (materialize : ByteArray → α → β)
    (base : ByteArray)
    (appends : AppendElementSpec
      (fun out value => appendElement out (materialize base value))
      (fun value => appendElement ByteArray.empty (materialize base value)))
    (elementExtract : ∀ {cursor next value}, elementSpec cursor value next →
      cursor.bytes = base →
      cursor.bytes.extract cursor.position next.position =
        appendElement ByteArray.empty (materialize base value))
    {cursor next : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next)
    (bytesEq : cursor.bytes = base) :
    appendCounted out (fun destination value => appendElement destination (materialize base value))
      values = out ++ cursor.bytes.extract cursor.position next.position := by
  rcases specified with ⟨count, afterCount, compactSpec, lengthEq, steps⟩
  rcases compactSpec with ⟨width, canonical, compactConsumes⟩
  have compactExtract :
      cursor.bytes.extract cursor.position afterCount.position =
        appendCompactSize64 ByteArray.empty count :=
    appendCompactSize64_extract_of_spec ⟨width, canonical, compactConsumes⟩
  have afterBytes : afterCount.bytes = cursor.bytes := compactConsumes.bytes_eq
  have firstOrder : cursor.position ≤ afterCount.position := by
    have position := compactConsumes.position_eq
    omega
  have tailBound := steps_minimum_bound minimumBound steps
  have secondOrder : afterCount.position ≤ next.position := by omega
  have elementsExtract :
      appendElements (fun destination value => appendElement destination (materialize base value))
        ByteArray.empty values = cursor.bytes.extract afterCount.position next.position := by
    simpa only [afterBytes] using
      (steps_append_extract_with_base elementSpec minimum appendElement materialize base appends
        elementExtract minimumBound steps (afterBytes.trans bytesEq))
  have sourceSplit :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterCount.position ++
          cursor.bytes.extract afterCount.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterCount.position firstOrder secondOrder
  calc
    appendCounted out (fun destination value => appendElement destination (materialize base value))
        values =
        appendElements (fun destination value => appendElement destination (materialize base value))
          (appendCompactSize64 out count) values := by
      rw [appendCounted_eq_elements, lengthEq]
    _ = appendCompactSize64 out count ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values :=
      appendElements_prefix
        (fun destination value => appendElement destination (materialize base value))
        (fun value => appendElement ByteArray.empty (materialize base value))
        appends (appendCompactSize64 out count) values
    _ = (out ++ appendCompactSize64 ByteArray.empty count) ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values := by rw [appendCompactSize64_prefix]
    _ = out ++ (appendCompactSize64 ByteArray.empty count ++
          appendElements (fun destination value => appendElement destination (materialize base value))
            ByteArray.empty values) := ByteArray.append_assoc
    _ = out ++ (cursor.bytes.extract cursor.position afterCount.position ++
          cursor.bytes.extract afterCount.position next.position) := by
      rw [← compactExtract, elementsExtract]
    _ = out ++ cursor.bytes.extract cursor.position next.position := by rw [sourceSplit]

private theorem appendElements_map {α β : Type}
    (appendElement : ByteArray → β → ByteArray) (materialize : α → β)
    (out : ByteArray) (values : List α) :
    appendElements appendElement out (values.map materialize) =
      appendElements (fun destination value => appendElement destination (materialize value))
        out values := by
  induction values generalizing out with
  | nil => rfl
  | cons value values induction =>
      exact induction (appendElement out (materialize value))

private theorem appendCounted_map {α β : Type}
    (appendElement : ByteArray → β → ByteArray) (materialize : α → β)
    (out : ByteArray) (values : List α) :
    appendCounted out appendElement (values.map materialize) =
      appendCounted out (fun destination value => appendElement destination (materialize value))
        values := by
  change appendElements appendElement (appendCompactSize64 out (values.map materialize).length)
      (values.map materialize) =
    appendElements (fun destination value => appendElement destination (materialize value))
      (appendCompactSize64 out values.length) values
  rw [List.length_map]
  exact appendElements_map appendElement materialize _ values

/-- An independently specified V1 source view re-encodes to precisely its original
consumed byte range.  The proof follows the field grammar and ordered `Steps`, rather
than defining the grammar through the encoder. -/
theorem ViewWireSpec.encode_original {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.bytes) := by
  have wellFormed : view.materialize.WellFormed :=
    ViewWireSpec.materialize_wellFormed specified
  rcases view with ⟨viewCursor, span, version, inputs, outputs, lockTime⟩
  rcases span with ⟨start, stop⟩
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  change viewCursor = cursor at cursorEq
  change start = cursor.position at startEq
  change stop = next.position at stopEq
  subst viewCursor
  subst start
  subst stop
  apply (encode_eq_some_iff _ _).mpr
  refine ⟨wellFormed, ?_⟩
  have versionExtract :
      cursor.bytes.extract cursor.position afterVersion.position =
        VersionWord.append ByteArray.empty version :=
    VersionWord.source_extract_eq_append cursor version afterVersion versionSpec
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := versionSpec.1.1.bytes_eq
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (countedSpec_bytes_eq inputWireMinimum inputSpec).trans afterVersionBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (countedSpec_bytes_eq outputWireMinimum outputSpec).trans afterInputsBytes
  have inputAppends : AppendElementSpec
      (fun destination input => appendInput destination (inputValue cursor.bytes input))
      (fun input => appendInput ByteArray.empty (inputValue cursor.bytes input)) := by
    intro destination input
    exact appendInput_prefix destination (inputValue cursor.bytes input)
  have outputAppends : AppendElementSpec
      (fun destination output => appendOutput destination (outputValue cursor.bytes output))
      (fun output => appendOutput ByteArray.empty (outputValue cursor.bytes output)) := by
    intro destination output
    exact appendOutput_prefix destination (outputValue cursor.bytes output)
  have inputElementExtract : ∀ {source endpoint input}, InputWireSpec source input endpoint →
      source.bytes = cursor.bytes →
      source.bytes.extract source.position endpoint.position =
        appendInput ByteArray.empty (inputValue cursor.bytes input) := by
    intro source endpoint input sourceSpec sourceBytes
    simpa only [sourceBytes] using input_append_extract sourceSpec
  have outputElementExtract : ∀ {source endpoint output}, OutputWireSpec source output endpoint →
      source.bytes = cursor.bytes →
      source.bytes.extract source.position endpoint.position =
        appendOutput ByteArray.empty (outputValue cursor.bytes output) := by
    intro source endpoint output sourceSpec sourceBytes
    simpa only [sourceBytes] using output_append_extract sourceSpec
  have inputsExtract :
      appendCounted (VersionWord.append ByteArray.empty version)
        (fun destination input => appendInput destination (inputValue cursor.bytes input)) inputs =
        VersionWord.append ByteArray.empty version ++
          afterVersion.bytes.extract afterVersion.position afterInputs.position :=
    appendCounted_extract_with_base (VersionWord.append ByteArray.empty version)
      InputWireSpec 41 appendInput inputValue cursor.bytes inputAppends inputElementExtract
      inputWireMinimum inputSpec afterVersionBytes
  have inputsEncoded :
      appendCounted (VersionWord.append ByteArray.empty version) appendInput
        (inputs.map (inputValue cursor.bytes)) =
        VersionWord.append ByteArray.empty version ++
          cursor.bytes.extract afterVersion.position afterInputs.position := by
    calc
      appendCounted (VersionWord.append ByteArray.empty version) appendInput
          (inputs.map (inputValue cursor.bytes)) =
          appendCounted (VersionWord.append ByteArray.empty version)
            (fun destination input => appendInput destination (inputValue cursor.bytes input))
            inputs := appendCounted_map appendInput (inputValue cursor.bytes) _ _
      _ = VersionWord.append ByteArray.empty version ++
          afterVersion.bytes.extract afterVersion.position afterInputs.position := inputsExtract
      _ = VersionWord.append ByteArray.empty version ++
          cursor.bytes.extract afterVersion.position afterInputs.position := by
        rw [afterVersionBytes]
  let encodedInputs := appendCounted (VersionWord.append ByteArray.empty version) appendInput
    (inputs.map (inputValue cursor.bytes))
  have outputsExtract :
      appendCounted encodedInputs
        (fun destination output => appendOutput destination (outputValue cursor.bytes output)) outputs =
        encodedInputs ++ afterInputs.bytes.extract afterInputs.position afterOutputs.position :=
    appendCounted_extract_with_base encodedInputs OutputWireSpec 9 appendOutput outputValue cursor.bytes
      outputAppends outputElementExtract outputWireMinimum outputSpec afterInputsBytes
  have outputsEncoded :
      appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)) =
        encodedInputs ++ cursor.bytes.extract afterInputs.position afterOutputs.position := by
    calc
      appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)) =
          appendCounted encodedInputs
            (fun destination output => appendOutput destination (outputValue cursor.bytes output))
            outputs := appendCounted_map appendOutput (outputValue cursor.bytes) _ _
      _ = encodedInputs ++ afterInputs.bytes.extract afterInputs.position afterOutputs.position :=
        outputsExtract
      _ = encodedInputs ++ cursor.bytes.extract afterInputs.position afterOutputs.position := by
        rw [afterInputsBytes]
  have lockExtract :
      cursor.bytes.extract afterOutputs.position next.position =
        appendUInt32 ByteArray.empty lockTime := by
    simpa only [afterOutputsBytes] using
      (appendUInt32_extract_of_spec lockTimeSpec).symm
  have versionPosition := versionSpec.1.1.position_eq
  have inputsPosition := countedSpec_position_le inputWireMinimum inputSpec
  have outputsPosition := countedSpec_position_le outputWireMinimum outputSpec
  have lockPosition : afterOutputs.position ≤ next.position := by
    rcases lockTimeSpec with ⟨lockRaw, lockLE, lockEq⟩
    have position := lockLE.1.position_eq
    omega
  have versionToEnd : afterVersion.position ≤ next.position := by omega
  have inputsToEnd : afterInputs.position ≤ next.position := by omega
  have outputsToEnd : afterOutputs.position ≤ next.position := by omega
  have splitVersion :
      cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterVersion.position ++
          cursor.bytes.extract afterVersion.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterVersion.position (by omega) versionToEnd
  have splitInputs :
      cursor.bytes.extract afterVersion.position next.position =
        cursor.bytes.extract afterVersion.position afterInputs.position ++
          cursor.bytes.extract afterInputs.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterInputs.position inputsPosition inputsToEnd
  have splitOutputs :
      cursor.bytes.extract afterInputs.position next.position =
        cursor.bytes.extract afterInputs.position afterOutputs.position ++
          cursor.bytes.extract afterOutputs.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterOutputs.position outputsPosition outputsToEnd
  have assembled :
      appendUInt32
        (appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)))
        lockTime =
        ((VersionWord.append ByteArray.empty version ++
            cursor.bytes.extract afterVersion.position afterInputs.position) ++
          cursor.bytes.extract afterInputs.position afterOutputs.position) ++
          cursor.bytes.extract afterOutputs.position next.position := by
    calc
      appendUInt32
          (appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)))
          lockTime =
          appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)) ++
            appendUInt32 ByteArray.empty lockTime :=
        appendUInt32_prefix _ _
      _ = (encodedInputs ++ cursor.bytes.extract afterInputs.position afterOutputs.position) ++
            cursor.bytes.extract afterOutputs.position next.position := by
        rw [outputsEncoded, ← lockExtract]
      _ = ((VersionWord.append ByteArray.empty version ++
            cursor.bytes.extract afterVersion.position afterInputs.position) ++
          cursor.bytes.extract afterInputs.position afterOutputs.position) ++
          cursor.bytes.extract afterOutputs.position next.position := by
        rw [show encodedInputs =
          VersionWord.append ByteArray.empty version ++
            cursor.bytes.extract afterVersion.position afterInputs.position from inputsEncoded]
  change cursor.bytes.extract cursor.position next.position =
    appendUInt32
      (appendCounted
        (appendCounted (VersionWord.append ByteArray.empty version) appendInput
          (inputs.map (inputValue cursor.bytes)))
        appendOutput (outputs.map (outputValue cursor.bytes)))
      lockTime
  change cursor.bytes.extract cursor.position next.position =
    appendUInt32
      (appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)))
      lockTime
  calc
    cursor.bytes.extract cursor.position next.position =
        cursor.bytes.extract cursor.position afterVersion.position ++
          (cursor.bytes.extract afterVersion.position afterInputs.position ++
            (cursor.bytes.extract afterInputs.position afterOutputs.position ++
              cursor.bytes.extract afterOutputs.position next.position)) := by
      rw [splitVersion, splitInputs, splitOutputs]
    _ = VersionWord.append ByteArray.empty version ++
          (cursor.bytes.extract afterVersion.position afterInputs.position ++
            (cursor.bytes.extract afterInputs.position afterOutputs.position ++
              cursor.bytes.extract afterOutputs.position next.position)) := by
      rw [versionExtract]
    _ = ((VersionWord.append ByteArray.empty version ++
          cursor.bytes.extract afterVersion.position afterInputs.position) ++
        cursor.bytes.extract afterInputs.position afterOutputs.position) ++
        cursor.bytes.extract afterOutputs.position next.position := by
      simp only [← ByteArray.append_assoc]
    _ = appendUInt32
        (appendCounted encodedInputs appendOutput (outputs.map (outputValue cursor.bytes)))
        lockTime := assembled.symm

/-- Successful prefix parsing re-encodes the materialized value to its exact consumed
source range. -/
theorem encode_original_of_decodePrefix (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    encode view.materialize = some (view.span.extract view.bytes) :=
  ViewWireSpec.encode_original ((decodePrefix_view_iff cursor view next).mp decoded)

end Zcash.Transaction.V1
