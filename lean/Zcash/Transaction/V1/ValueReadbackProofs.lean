module

public import Zcash.Transaction.V1.SourceBytesProofs
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields hiding Output
open Zcash.Encoding.Words Zcash.Transaction.Transparent.Wire

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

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
  change (⟨version, inputViews.map (InputView.materialize allBytes),
    outputViews.map (OutputView.materialize allBytes), lockTime⟩ : Value) = ⟨version, inputs, outputs, lockTime⟩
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
