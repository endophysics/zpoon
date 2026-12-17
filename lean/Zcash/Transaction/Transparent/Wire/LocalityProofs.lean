module

public import Zcash.Transaction.Transparent.Wire.Proofs

@[expose] public section

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- Preserve an input's fields and script coordinates in a replacement source. -/
theorem InputWireSpec.replace_source {cursor next replacement : Cursor} {input : InputView}
    (source : InputWireSpec cursor input next) (frame : cursor.Replacement next replacement) :
    InputWireSpec replacement input { replacement with position := next.position } := by
  rcases source with ⟨afterHash, afterIndex, afterScript, hash, index, script, sequence⟩
  rcases hash with ⟨hashRaw, hashLE, hashEq⟩
  rcases index with ⟨indexRaw, indexLE, indexEq⟩
  rcases sequence with ⟨sequenceRaw, sequenceLE, sequenceEq⟩
  have sequenceOrder := sequenceLE.1.advances.position_le
  have scriptOrder := Nat.le_trans script.advances.position_le sequenceOrder
  have indexOrder := Nat.le_trans indexLE.1.advances.position_le scriptOrder
  obtain ⟨hashFrame, rest⟩ := frame.split hashLE.1.advances indexOrder
  obtain ⟨indexFrame, rest⟩ := rest.split indexLE.1.advances scriptOrder
  obtain ⟨scriptFrame, sequenceFrame⟩ := rest.split script.advances sequenceOrder
  exact ⟨_, _, _, ⟨hashRaw, hashLE.replace_source hashFrame, hashEq⟩,
    ⟨indexRaw, indexLE.replace_source indexFrame, indexEq⟩, script.replace_source scriptFrame,
    ⟨sequenceRaw, sequenceLE.replace_source sequenceFrame, sequenceEq⟩⟩

/-- Preserve an output's signed value and script coordinates in a replacement source. -/
theorem OutputWireSpec.replace_source {cursor next replacement : Cursor} {output : OutputView}
    (source : OutputWireSpec cursor output next) (frame : cursor.Replacement next replacement) :
    OutputWireSpec replacement output { replacement with position := next.position } := by
  rcases source with ⟨afterValue, value, script⟩
  obtain ⟨valueFrame, scriptFrame⟩ := frame.split value.1.advances script.advances.position_le
  exact ⟨_, value.replace_source valueFrame, script.replace_source scriptFrame⟩

theorem InputWireSpec.materialize_replace_source {cursor next replacement : Cursor} {input : InputView}
    (wire : InputWireSpec cursor input next) (frame : cursor.Replacement next replacement) :
    input.materialize replacement.bytes = input.materialize cursor.bytes := by
  obtain ⟨bounds, lower, upper⟩ := inputWireSpec_script_bounds wire
  exact congrArg (fun script => (⟨input.previousOutput, script, input.sequence⟩ : Input))
    (frame.extract_eq bounds lower upper)

theorem OutputWireSpec.materialize_replace_source {cursor next replacement : Cursor} {output : OutputView}
    (wire : OutputWireSpec cursor output next) (frame : cursor.Replacement next replacement) :
    output.materialize replacement.bytes = output.materialize cursor.bytes := by
  obtain ⟨bounds, lower, upper⟩ := outputWireSpec_script_bounds wire
  exact congrArg (fun script => (⟨output.value, script⟩ : Output)) (frame.extract_eq bounds lower upper)

end Zcash.Transaction.Transparent.Wire
