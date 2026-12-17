module

public import Zcash.Encoding.Words.Proofs
public import Zcash.Transaction.Transparent.Wire.Exec

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The raw input reader is equivalent to the independent ordered input grammar. -/
theorem readInput_iff (cursor : Cursor) (input : InputView) (next : Cursor) :
    readInput cursor = .ok (input, next) ↔ InputWireSpec cursor input next := by
  constructor
  · intro decoded
    cases hashDecoded : readHash32 cursor with
    | error error =>
        simp [readInput, hashDecoded] at decoded
    | ok hashResult =>
        rcases hashResult with ⟨hash, afterHash⟩
        cases indexDecoded : readUInt32 afterHash with
        | error error =>
            simp [readInput, hashDecoded, indexDecoded] at decoded
        | ok indexResult =>
            rcases indexResult with ⟨index, afterIndex⟩
            cases scriptDecoded : readVarBytes afterIndex with
            | error error =>
                simp [readInput, hashDecoded, indexDecoded, scriptDecoded] at decoded
            | ok scriptResult =>
                rcases scriptResult with ⟨scriptSig, afterScript⟩
                cases sequenceDecoded : readUInt32 afterScript with
                | error error =>
                    simp [readInput, hashDecoded, indexDecoded, scriptDecoded,
                      sequenceDecoded] at decoded
                | ok sequenceResult =>
                    rcases sequenceResult with ⟨sequence, afterSequence⟩
                    have same :
                        (({ previousOutput := { hash, index }, scriptSig, sequence } : InputView),
                          afterSequence) = (input, next) := by
                      simpa [readInput, hashDecoded, indexDecoded, scriptDecoded,
                        sequenceDecoded] using decoded
                    obtain ⟨inputEq, nextEq⟩ := Prod.mk.inj same
                    subst input
                    subst next
                    exact ⟨afterHash, afterIndex, afterScript,
                      (readHash32_iff cursor hash afterHash).mp hashDecoded,
                      (readUInt32_iff afterHash index afterIndex).mp indexDecoded,
                      (readVarBytes_iff afterIndex scriptSig afterScript).mp scriptDecoded,
                      (readUInt32_iff afterScript sequence afterSequence).mp sequenceDecoded⟩
  · rintro ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
    have hashDecoded :=
      (readHash32_iff cursor input.previousOutput.hash afterHash).mpr hashSpec
    have indexDecoded :=
      (readUInt32_iff afterHash input.previousOutput.index afterIndex).mpr indexSpec
    have scriptDecoded := (readVarBytes_iff afterIndex input.scriptSig afterScript).mpr scriptSpec
    have sequenceDecoded := (readUInt32_iff afterScript input.sequence next).mpr sequenceSpec
    rcases input with ⟨previousOutput, scriptSig, sequence⟩
    rcases previousOutput with ⟨hash, index⟩
    simp [readInput, hashDecoded, indexDecoded, scriptDecoded, sequenceDecoded]

/-- The raw output reader is equivalent to the reusable raw-output grammar. -/
theorem readOutput_iff (cursor : Cursor) (output : OutputView) (next : Cursor) :
    readOutput cursor = .ok (output, next) ↔ OutputWireSpec cursor output next := by
  constructor
  · intro decoded
    cases rawDecoded : readRawOutput cursor with
    | error error =>
        simp [readOutput, rawDecoded] at decoded
    | ok raw =>
        have same :
            (({ value := raw.value, scriptPubKey := raw.script } : OutputView), raw.next) =
              (output, next) := by
          simpa [readOutput, rawDecoded] using decoded
        obtain ⟨outputEq, nextEq⟩ := Prod.mk.inj same
        subst output
        subst next
        exact (readRawOutput_iff cursor raw).mp rawDecoded
  · intro specified
    rcases output with ⟨value, scriptPubKey⟩
    have rawDecoded : readRawOutput cursor =
        .ok ({ value, script := scriptPubKey, next } : RawOutput) :=
      (readRawOutput_iff cursor { value, script := scriptPubKey, next }).mpr specified
    simp [readOutput, rawDecoded]

private theorem varBytes_consumes (cursor : Cursor) (span : Span) (next : Cursor)
    (specified : VarBytesSpec cursor span next) :
    ∃ width count afterCount,
      CanonicalCompactSize64 cursor.bytes cursor.position count width ∧
      BytesSpec count afterCount span next ∧
      cursor.Consumes next (width + count) ∧
      0 < width := by
  rcases specified with ⟨count, afterCount, compact, bytes⟩
  rcases compact with ⟨width, canonical, consumedCount⟩
  refine ⟨width, count, afterCount, canonical, bytes,
    Cursor.Consumes.trans consumedCount bytes.1, ?_⟩
  rw [canonical.1]
  exact compactSizeWidth_positive count

/-- Every raw transparent input consumes at least its fixed fields and the mandatory
one-byte CompactSize script length: 32 + 4 + 1 + 4 bytes. -/
theorem inputWireMinimum : ElementMinimum 41 InputWireSpec := by
  intro cursor input next specified
  rcases specified with
    ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
  rcases hashSpec with ⟨hashRaw, hashLE, hashEq⟩
  rcases indexSpec with ⟨indexRaw, indexLE, indexEq⟩
  rcases sequenceSpec with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  rcases varBytes_consumes afterIndex input.scriptSig afterScript scriptSpec with
    ⟨width, count, afterCount, canonical, bytes, scriptConsumes, widthPositive⟩
  have throughIndex := Cursor.Consumes.trans hashLE.1 indexLE.1
  have throughScript := Cursor.Consumes.trans throughIndex scriptConsumes
  have consumed := Cursor.Consumes.trans throughScript sequenceLE.1
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

/-- Every raw transparent output consumes its eight-byte signed amount and the mandatory
one-byte CompactSize script length, so it has a nine-byte minimum. -/
theorem outputWireMinimum : ElementMinimum 9 OutputWireSpec := by
  intro cursor output next specified
  change RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at specified
  rcases specified with ⟨afterValue, valueSpec, scriptSpec⟩
  rcases varBytes_consumes afterValue output.scriptPubKey next scriptSpec with
    ⟨width, count, afterCount, canonical, bytes, scriptConsumes, widthPositive⟩
  have consumed := Cursor.Consumes.trans valueSpec.1 scriptConsumes
  refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
  rw [consumed.position_eq]
  omega

theorem inputWireSpec_script_bounds {cursor : Cursor} {input : InputView} {next : Cursor}
    (specified : InputWireSpec cursor input next) :
    input.scriptSig.ValidFor cursor.bytes ∧
      cursor.position ≤ input.scriptSig.start ∧ input.scriptSig.stop ≤ next.position := by
  rcases specified with
    ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
  rcases hashSpec with ⟨hashRaw, hashLE, hashEq⟩
  rcases indexSpec with ⟨indexRaw, indexLE, indexEq⟩
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, compactCanonical, compactConsumes⟩
  rcases sequenceSpec with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  have hashConsumes := hashLE.1
  have indexConsumes := indexLE.1
  have bytesConsumes := bytesSpec.1
  have sequenceConsumes := sequenceLE.1
  have validSpan := bytesSpec_span_valid bytesSpec
  rw [compactConsumes.bytes_eq, indexConsumes.bytes_eq, hashConsumes.bytes_eq] at validSpan
  refine ⟨validSpan, ?_, ?_⟩
  · rw [bytesSpec.2.1, compactConsumes.position_eq, indexConsumes.position_eq,
      hashConsumes.position_eq]
    omega
  · rw [bytesSpec.2.2, sequenceConsumes.position_eq]
    omega

theorem outputWireSpec_script_bounds {cursor : Cursor} {output : OutputView} {next : Cursor}
    (specified : OutputWireSpec cursor output next) :
    output.scriptPubKey.ValidFor cursor.bytes ∧
      cursor.position ≤ output.scriptPubKey.start ∧ output.scriptPubKey.stop ≤ next.position := by
  change RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at specified
  rcases specified with ⟨afterValue, valueSpec, scriptSpec⟩
  rcases scriptSpec with ⟨scriptCount, afterCount, compactSpec, bytesSpec⟩
  rcases compactSpec with ⟨compactWidth, compactCanonical, compactConsumes⟩
  have valueConsumes := valueSpec.1
  have bytesConsumes := bytesSpec.1
  have validSpan := bytesSpec_span_valid bytesSpec
  rw [compactConsumes.bytes_eq, valueConsumes.bytes_eq] at validSpan
  refine ⟨validSpan, ?_, ?_⟩
  · rw [bytesSpec.2.1, compactConsumes.position_eq, valueConsumes.position_eq]
    omega
  · rw [bytesSpec.2.2]
    exact Nat.le_refl _

/-- The declared canonical CompactSize of an input script equals its exact span length. -/
theorem InputWireSpec.script_length {cursor : Cursor} {input : InputView} {next : Cursor}
    (specified : InputWireSpec cursor input next) :
    ∃ start count afterCount,
      CompactSize64Spec start count afterCount ∧ input.scriptSig.length = count := by
  rcases specified with
    ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec, scriptSpec, sequenceSpec⟩
  rcases scriptSpec with ⟨count, afterCount, compactSpec, bytesSpec⟩
  exact ⟨afterIndex, count, afterCount, compactSpec, bytesSpec_length bytesSpec⟩

/-- The declared canonical CompactSize of an output script equals its exact span length. -/
theorem OutputWireSpec.script_length {cursor : Cursor} {output : OutputView} {next : Cursor}
    (specified : OutputWireSpec cursor output next) :
    ∃ start count afterCount,
      CompactSize64Spec start count afterCount ∧ output.scriptPubKey.length = count := by
  change RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at specified
  rcases specified with ⟨afterValue, valueSpec, scriptSpec⟩
  rcases scriptSpec with ⟨count, afterCount, compactSpec, bytesSpec⟩
  exact ⟨afterValue, count, afterCount, compactSpec, bytesSpec_length bytesSpec⟩

theorem InputWireSpec.position_eq_wireLength {cursor next : Cursor} {input : InputView}
    (wire : InputWireSpec cursor input next) :
    next.position = cursor.position + input.wireLength := by
  obtain ⟨_, _, _, ⟨_, hash, _⟩, ⟨_, index, _⟩, script, ⟨_, sequence, _⟩⟩ := wire
  rw [sequence.1.position_eq, script.position_eq_width, index.1.position_eq, hash.1.position_eq]
  unfold InputView.wireLength
  omega

theorem OutputWireSpec.position_eq_wireLength {cursor next : Cursor} {output : OutputView}
    (wire : OutputWireSpec cursor output next) :
    next.position = cursor.position + output.wireLength := by
  change RawOutputSpec cursor ⟨output.value, output.scriptPubKey, next⟩ at wire
  obtain ⟨afterValue, value, script⟩ := wire
  have scriptEnd := VarBytesSpec.position_eq_width script
  change next.position = afterValue.position + compactSizeWidth output.scriptPubKey.length +
    output.scriptPubKey.length at scriptEnd
  have valueEnd : afterValue.position = cursor.position + 8 := value.1.position_eq
  rw [scriptEnd, valueEnd]
  unfold OutputView.wireLength
  omega

end Zcash.Transaction.Transparent.Wire
