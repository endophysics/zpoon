module

public import Zcash.Transaction.V1.Proofs
public import Zcash.Transaction.Transparent.Wire.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields hiding Output
open Zcash.Encoding.Words Zcash.Transaction.Transparent.Wire

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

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
    (inputSpec.advances inputWireMinimum).2.1.trans afterVersionBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputSpec.advances outputWireMinimum).2.1.trans afterInputsBytes
  have inputAppends : AppendElementSpec
      (fun destination input => appendInput destination (InputView.materialize cursor.bytes input))
      (fun input => appendInput ByteArray.empty (InputView.materialize cursor.bytes input)) := by
    intro destination input
    exact appendInput_prefix destination (InputView.materialize cursor.bytes input)
  have outputAppends : AppendElementSpec
      (fun destination output => appendOutput destination (OutputView.materialize cursor.bytes output))
      (fun output => appendOutput ByteArray.empty (OutputView.materialize cursor.bytes output)) := by
    intro destination output
    exact appendOutput_prefix destination (OutputView.materialize cursor.bytes output)
  have inputElementExtract : ∀ {source endpoint input}, InputWireSpec source input endpoint →
      source.bytes = cursor.bytes →
      source.bytes.extract source.position endpoint.position =
        appendInput ByteArray.empty (InputView.materialize cursor.bytes input) := by
    intro source endpoint input sourceSpec sourceBytes
    simpa only [sourceBytes] using input_append_extract sourceSpec
  have outputElementExtract : ∀ {source endpoint output}, OutputWireSpec source output endpoint →
      source.bytes = cursor.bytes →
      source.bytes.extract source.position endpoint.position =
        appendOutput ByteArray.empty (OutputView.materialize cursor.bytes output) := by
    intro source endpoint output sourceSpec sourceBytes
    simpa only [sourceBytes] using output_append_extract sourceSpec
  have inputsExtract :
      appendCounted (VersionWord.append ByteArray.empty version)
        (fun destination input => appendInput destination (InputView.materialize cursor.bytes input)) inputs =
        VersionWord.append ByteArray.empty version ++
          afterVersion.bytes.extract afterVersion.position afterInputs.position :=
    appendCounted_extract_with_base (VersionWord.append ByteArray.empty version)
      InputWireSpec 41 appendInput InputView.materialize cursor.bytes inputAppends inputElementExtract
      inputWireMinimum inputSpec afterVersionBytes
  have inputsEncoded :
      appendCounted (VersionWord.append ByteArray.empty version) appendInput
        (inputs.map (InputView.materialize cursor.bytes)) =
        VersionWord.append ByteArray.empty version ++
          cursor.bytes.extract afterVersion.position afterInputs.position := by
    calc
      appendCounted (VersionWord.append ByteArray.empty version) appendInput
          (inputs.map (InputView.materialize cursor.bytes)) =
          appendCounted (VersionWord.append ByteArray.empty version)
            (fun destination input => appendInput destination (InputView.materialize cursor.bytes input))
            inputs := appendCounted_map appendInput (InputView.materialize cursor.bytes) _ _
      _ = VersionWord.append ByteArray.empty version ++
          afterVersion.bytes.extract afterVersion.position afterInputs.position := inputsExtract
      _ = VersionWord.append ByteArray.empty version ++
          cursor.bytes.extract afterVersion.position afterInputs.position := by
        rw [afterVersionBytes]
  let encodedInputs := appendCounted (VersionWord.append ByteArray.empty version) appendInput
    (inputs.map (InputView.materialize cursor.bytes))
  have outputsExtract :
      appendCounted encodedInputs
        (fun destination output => appendOutput destination (OutputView.materialize cursor.bytes output)) outputs =
        encodedInputs ++ afterInputs.bytes.extract afterInputs.position afterOutputs.position :=
    appendCounted_extract_with_base encodedInputs OutputWireSpec 9 appendOutput OutputView.materialize cursor.bytes
      outputAppends outputElementExtract outputWireMinimum outputSpec afterInputsBytes
  have outputsEncoded :
      appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)) =
        encodedInputs ++ cursor.bytes.extract afterInputs.position afterOutputs.position := by
    calc
      appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)) =
          appendCounted encodedInputs
            (fun destination output => appendOutput destination (OutputView.materialize cursor.bytes output))
            outputs := appendCounted_map appendOutput (OutputView.materialize cursor.bytes) _ _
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
  have inputsPosition := (inputSpec.advances inputWireMinimum).position_le
  have outputsPosition := (outputSpec.advances outputWireMinimum).position_le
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
        (appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)))
        lockTime =
        ((VersionWord.append ByteArray.empty version ++
            cursor.bytes.extract afterVersion.position afterInputs.position) ++
          cursor.bytes.extract afterInputs.position afterOutputs.position) ++
          cursor.bytes.extract afterOutputs.position next.position := by
    calc
      appendUInt32
          (appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)))
          lockTime =
          appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)) ++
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
          (inputs.map (InputView.materialize cursor.bytes)))
        appendOutput (outputs.map (OutputView.materialize cursor.bytes)))
      lockTime
  change cursor.bytes.extract cursor.position next.position =
    appendUInt32
      (appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)))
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
        (appendCounted encodedInputs appendOutput (outputs.map (OutputView.materialize cursor.bytes)))
        lockTime := assembled.symm

/-- Successful prefix parsing re-encodes the materialized value to its exact consumed
source range. -/
theorem encode_original_of_decodePrefix (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    encode view.materialize = some (view.span.extract view.bytes) :=
  ViewWireSpec.encode_original ((decodePrefix_view_iff cursor view next).mp decoded)

end Zcash.Transaction.V1
