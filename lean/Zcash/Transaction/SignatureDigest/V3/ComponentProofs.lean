module

public import Zcash.Transaction.SignatureDigest.V3.ContextProofs
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs
public import Zcash.Transaction.SignatureDigest.V3.SourceBytes

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView OutputView)

private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendField : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out = out ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [ih, appendField out item, ByteArray.append_assoc]

private theorem outPointFields_map {inputs : List InputView} {fields : List ByteArray}
    (source : OutPointFields inputs fields) :
    fields = inputs.map (fun input => appendOutPoint ByteArray.empty input.previousOutput) := by
  induction source with
  | nil => rfl
  | cons first _ rest => simp only [List.map_cons, outPointBytes_eq_appendOutPoint first, rest]

private theorem map_outPointFields (inputs : List InputView) :
    OutPointFields inputs (inputs.map fun input => appendOutPoint ByteArray.empty input.previousOutput) := by
  induction inputs with
  | nil => exact .nil
  | cons input _ rest => exact .cons (appendOutPoint_source input.previousOutput) rest

/-- The selected prevout preimage is exactly the ordered original outpoint fields. -/
theorem prevoutsMessage_eq_iff (view : Zcash.Transaction.V3.View) (bytes : ByteArray) :
    PrevoutsMessage view bytes ↔ bytes = prevoutsMessage view := by
  have encoded := foldl_fields (fun out (input : InputView) => appendOutPoint out input.previousOutput)
    (fun out input => appendOutPoint_prefix out input.previousOutput) view.inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change prevoutsMessage view = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, outPointFields_map source, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_outPointFields view.inputs, orderedJoin_foldr _⟩

private theorem sequenceFields_map {inputs : List InputView} {fields : List ByteArray}
    (source : SequenceFields inputs fields) :
    fields = inputs.map (fun input => appendUInt32 ByteArray.empty input.sequence) := by
  induction source with
  | nil => rfl
  | @cons input _ _ _ first _ rest =>
    have valueEq := first.2.trans (uint32Bytes_appendUInt32 input.sequence).2.symm
    simp only [List.map_cons, valueEq, rest]

private theorem map_sequenceFields (inputs : List InputView) :
    SequenceFields inputs (inputs.map fun input => appendUInt32 ByteArray.empty input.sequence) := by
  induction inputs with
  | nil => exact .nil
  | cons input _ rest => exact .cons (uint32Bytes_appendUInt32 input.sequence) rest

/-- The active aggregate sequence preimage contains one original word per input. -/
theorem sequenceMessage_eq_iff (view : Zcash.Transaction.V3.View) (bytes : ByteArray) :
    SequenceMessage view bytes ↔ bytes = sequenceMessage view := by
  have encoded := foldl_fields (fun out (input : InputView) => appendUInt32 out input.sequence)
    (fun out input => appendUInt32_prefix out input.sequence) view.inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change sequenceMessage view = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, sequenceFields_map source, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_sequenceFields view.inputs, orderedJoin_foldr _⟩

/-- The two selected input fields are precisely their original byte ranges,
separated by the uncommitted scriptSig. -/
theorem input_signature_original {cursor next : Cursor} {input : InputView}
    (wire : Zcash.Transaction.Transparent.Wire.InputWireSpec cursor input next) :
    ∃ (afterIndex afterScript : Cursor),
      OutPointBytes input.previousOutput (cursor.bytes.extract cursor.position afterIndex.position) ∧
      UInt32Bytes input.sequence (cursor.bytes.extract afterScript.position next.position) := by
  obtain ⟨_, afterIndex, afterScript, _, _, _, _, outpoint, sequence⟩ := wire.commitment_fields
  refine ⟨afterIndex, afterScript, ?_, ?_⟩
  · rw [outpoint, inputOutpointBytes, ← appendOutPoint_fields]
    exact appendOutPoint_source input.previousOutput
  · rw [sequence]
    exact uint32Bytes_appendUInt32 input.sequence

private theorem appendOutputView_fields (view : Zcash.Transaction.V3.View) (output : OutputView) :
    appendOutputView ByteArray.empty view output =
      (appendI64 ByteArray.empty output.value ++
        appendCompactSize64 ByteArray.empty (output.scriptPubKey.extract view.bytes).size) ++
        output.scriptPubKey.extract view.bytes := by
  unfold appendOutputView appendVarBytes
  rw [appendCompactSize64_prefix, ByteArray.fastAppend_eq]

private theorem output_wire_bounds {cursor next : Cursor} {view : Zcash.Transaction.V3.View}
    {output : OutputView} (wire : Zcash.Transaction.Transparent.Wire.OutputWireSpec cursor output next)
    (backing : cursor.bytes = view.bytes) :
    I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64 := by
  have amountWire := wire
  obtain ⟨_, valueSource, _⟩ := amountWire
  refine ⟨I64Spec_value_range valueSource, ?_⟩
  obtain ⟨_, count, _, countSource, scriptLength⟩ :=
    Zcash.Transaction.Transparent.Wire.OutputWireSpec.script_length wire
  have valid := (Zcash.Transaction.Transparent.Wire.outputWireSpec_script_bounds wire).1
  rw [backing] at valid
  rw [Span.extract_size valid, scriptLength]
  exact CompactSize64Spec_value_range countSource

private theorem output_source_bounds {view : Zcash.Transaction.V3.View}
    (source : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    {output : OutputView} (present : output ∈ view.outputs) :
    I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64 := by
  rcases source with ⟨_, _, _, afterVersion, afterGroup, afterInputs, _, _, _, _,
    version, group, _, inputs, outputs, _⟩
  obtain ⟨_, _, outputWire, bytesEq, _, _, _⟩ :=
    outputs.member_range Zcash.Transaction.Transparent.Wire.outputWireMinimum present
  obtain ⟨_, groupLE, _⟩ := group.raw_eq_toNat
  have afterInputsBytes : afterInputs.bytes = view.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans
      (groupLE.1.bytes_eq.trans version.1.1.bytes_eq)
  exact output_wire_bounds outputWire (bytesEq.trans afterInputsBytes)

private theorem outputBytes_eq_iff {view : Zcash.Transaction.V3.View} (output : OutputView)
    (bounds : I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) : OutputBytes view output bytes ↔ bytes = appendOutputView ByteArray.empty view output := by
  have value := i64Bytes_appendI64 output.value bounds.1
  have script := compactSizeBytes_appendCompactSize64 _ bounds.2
  constructor
  · rintro ⟨valueBytes, scriptLength, valueSource, lengthSource, joined⟩
    have valueEq := valueSource.2.trans value.2.symm
    have lengthEq := lengthSource.2.trans script.2.symm
    rw [orderedJoin_eq_foldr joined, valueEq, lengthEq, appendOutputView_fields]
    simp [ByteArray.append_assoc]
  · rintro rfl
    refine ⟨_, _, value, script, ?_⟩
    rw [appendOutputView_fields]
    simpa [ByteArray.append_assoc] using orderedJoin_foldr
      [appendI64 ByteArray.empty output.value,
        appendCompactSize64 ByteArray.empty (output.scriptPubKey.extract view.bytes).size,
        output.scriptPubKey.extract view.bytes]

/-- The selected output message is the output's entire original interval,
including the canonical script-length prefix, but not the vector count. -/
theorem outputBytes_eq_original {cursor next : Cursor} {view : Zcash.Transaction.V3.View}
    {output : OutputView} (wire : Zcash.Transaction.Transparent.Wire.OutputWireSpec cursor output next)
    (backing : cursor.bytes = view.bytes) (bytes : ByteArray) :
    OutputBytes view output bytes ↔ bytes = cursor.bytes.extract cursor.position next.position := by
  rw [outputBytes_eq_iff output (output_wire_bounds wire backing)]
  rw [wire.complete_original, backing] <;> rfl

private theorem appendOutputView_prefix (out : ByteArray) (view : Zcash.Transaction.V3.View)
    (output : OutputView) :
    appendOutputView out view output = out ++ appendOutputView ByteArray.empty view output := by
  unfold appendOutputView
  rw [appendVarBytes_prefix, appendI64_prefix, ByteArray.append_assoc,
    ← appendVarBytes_prefix (appendI64 ByteArray.empty output.value)]

private theorem outputFields_map {view : Zcash.Transaction.V3.View}
    {outputs : List OutputView} {fields : List ByteArray} (source : OutputFields view outputs fields)
    (bounds : ∀ output ∈ outputs,
      I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64) :
    fields = outputs.map (appendOutputView ByteArray.empty view) := by
  induction source with
  | nil => rfl
  | @cons output _ _ _ first _ rest =>
    simp only [List.map_cons, (outputBytes_eq_iff output (bounds output (by simp)) _).mp first,
      rest (fun other member => bounds other (List.mem_cons_of_mem _ member))]

private theorem map_outputFields (view : Zcash.Transaction.V3.View) (outputs : List OutputView)
    (bounds : ∀ output ∈ outputs,
      I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64) :
    OutputFields view outputs (outputs.map (appendOutputView ByteArray.empty view)) := by
  induction outputs with
  | nil => exact .nil
  | cons output _ rest =>
    exact .cons ((outputBytes_eq_iff output (bounds output (by simp)) _).mpr rfl)
      (rest (fun other member => bounds other (List.mem_cons_of_mem _ member)))

/-- An all-like output message contains every complete output in source order. -/
theorem outputsMessage_eq_iff {view : Zcash.Transaction.V3.View}
    (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next) (bytes : ByteArray) :
    OutputsMessage view bytes ↔ bytes = outputsMessage view := by
  have encoded := foldl_fields (fun out output => appendOutputView out view output)
    (fun out output => appendOutputView_prefix out view output) view.outputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change outputsMessage view = _ at encoded
  have bounds := fun output member => output_source_bounds wire (output := output) member
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, outputFields_map source bounds, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_outputFields view view.outputs bounds, orderedJoin_foldr _⟩

/-- NONE and missing SINGLE produce no output message; an all-like empty vector
still has the ordinary (empty) message. -/
theorem selectedOutputMessage_iff {view : Zcash.Transaction.V3.View}
    (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (context : Context) (bytes : ByteArray) :
    selectedOutputMessage view context = some bytes ↔ SelectedOutputMessage view context bytes := by
  cases noneMode : isNone context.rawHashType with
  | true => simp [selectedOutputMessage, SelectedOutputMessage, noneMode]
  | false =>
    cases singleMode : isSingle context.rawHashType with
    | false =>
      simp [selectedOutputMessage, SelectedOutputMessage, noneMode, singleMode,
        outputsMessage_eq_iff wire, eq_comm]
    | true =>
      cases target : context.target with
      | noTransparentInput =>
        simp [selectedOutputMessage, SelectedOutputMessage, noneMode, singleMode, target]
      | transparent index scriptCode amount =>
        cases selected : view.outputs[index]? with
        | none =>
          simp [selectedOutputMessage, SelectedOutputMessage, noneMode, singleMode, target, selected]
        | some output =>
          have bounds := output_source_bounds wire (List.mem_of_getElem? selected)
          simp [selectedOutputMessage, SelectedOutputMessage, noneMode, singleMode, target, selected,
            outputBytes_eq_iff output bounds, eq_comm]

private def joinSplitField (view : Zcash.Transaction.V3.View) (description : Zcash.Pools.Sprout.Wire.View) :
    ByteArray := view.bytes.extract description.span.start description.span.stop

private theorem joinSplitFields_map {view : Zcash.Transaction.V3.View}
    {descriptions : List Zcash.Pools.Sprout.Wire.View} {fields : List ByteArray}
    (source : JoinSplitFields view descriptions fields) : fields = descriptions.map (joinSplitField view) := by
  induction source with
  | nil => rfl
  | cons first _ rest => simp [joinSplitField, first, rest]

private theorem map_joinSplitFields (view : Zcash.Transaction.V3.View)
    (descriptions : List Zcash.Pools.Sprout.Wire.View) :
    JoinSplitFields view descriptions (descriptions.map (joinSplitField view)) := by
  induction descriptions with
  | nil => exact .nil
  | cons _ _ rest => exact .cons rfl rest

/-- Every selected JoinSplit description is retained, followed by the single
transaction-level public key. The adjacent signature is not copied. -/
theorem joinSplitsMessage_eq_iff {view : Zcash.Transaction.V3.View}
    {authorization : Zcash.Transaction.JoinSplitAuthorization.AuthorizationView}
    (authorized : view.authorization = some authorization) (bytes : ByteArray) :
    JoinSplitsMessage view bytes ↔ bytes = joinSplitsMessage view := by
  have encoded := foldl_fields (fun out description => out.fastAppend (joinSplitField view description))
    (fun out _ => by simp [ByteArray.fastAppend_eq]) view.joinSplits ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.fastAppend_eq] at encoded
  have joined : joinSplitsMessage view =
      (view.joinSplits.map (joinSplitField view) ++ [authorization.publicKey.extract view.bytes]).foldr
        (· ++ ·) ByteArray.empty := by
    simp only [joinSplitsMessage, authorized, ByteArray.fastAppend_eq, append_foldr_fields,
      List.foldr_cons, List.foldr_nil, ByteArray.append_empty]
    exact congrArg (fun descriptions => descriptions ++ authorization.publicKey.extract view.bytes) encoded
  constructor
  · rintro ⟨descriptions, publicKey, fields, key, ordered⟩
    simp only [authorized] at key
    rw [orderedJoin_eq_foldr ordered, joinSplitFields_map fields, key, joined]
  · rintro rfl
    rw [joined]
    refine ⟨_, authorization.publicKey.extract view.bytes, map_joinSplitFields view view.joinSplits, ?_,
      orderedJoin_foldr _⟩
    simp [authorized]

end Zcash.Transaction.SignatureDigest.V3
