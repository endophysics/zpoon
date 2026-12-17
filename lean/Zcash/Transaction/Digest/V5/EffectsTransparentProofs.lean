module
import all Zcash.Transaction.Digest.V5.EffectsExec

public import Zcash.Transaction.Digest.V5.EffectsExec
public import Zcash.Transaction.Digest.V5.Fields
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs
public import Zcash.Transaction.V5.ValueReadbackProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Primitives.Blake2b256
open Zcash.Transaction.Transparent.Wire (InputView OutputView)
open Zcash.Transaction.SignatureDigest.V3 (OrderedJoin appendOutPoint_source appendOutPoint_prefix
  outPointBytes_eq_appendOutPoint uint32Bytes_appendUInt32 orderedJoin_eq_foldr orderedJoin_foldr
  i64Bytes_appendI64 compactSizeBytes_appendCompactSize64)

/-- An accumulator encoding and its declarative, in-order field concatenation. -/
theorem foldl_effect_fields {α : Type} (write : ByteArray → α → ByteArray)
    (prefixEq : ∀ acc item, write acc item = acc ++ write ByteArray.empty item)
    (items : List α) (acc : ByteArray) :
    items.foldl write acc = acc ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing acc with
  | nil => simp
  | cons item items ih =>
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
      rw [ih, prefixEq acc item, ByteArray.append_assoc]

private theorem appendPoint_eq (out : ByteArray) (point : Zcash.Types.OutPoint) :
    appendOutPoint out point = Zcash.Transaction.SignatureDigest.V3.appendOutPoint out point := by
  rw [appendOutPoint, appendHash, Zcash.Transaction.SignatureDigest.V3.appendOutPoint,
    Zcash.Types.Hash32.appendWireBytes_eq, ByteArray.fastAppend_eq]

private theorem prevoutFields_iff (inputs : List InputView) (fields : List ByteArray) :
    PrevoutFields inputs fields ↔
      fields = inputs.map (fun input => appendOutPoint ByteArray.empty input.previousOutput) := by
  constructor
  · intro source
    induction source with
    | nil => rfl
    | cons first _ rest =>
        simp only [List.map_cons, outPointBytes_eq_appendOutPoint first, appendPoint_eq, rest]
  · rintro rfl
    induction inputs with
    | nil => exact .nil
    | cons input _ rest =>
        exact .cons (by simpa only [appendPoint_eq] using appendOutPoint_source input.previousOutput) rest

theorem prevouts_message_iff (inputs : List InputView) (message : ByteArray) :
    PrevoutsMessage inputs message ↔ message = prevoutsMessage inputs := by
  have encoded := foldl_effect_fields (fun out (input : InputView) => appendOutPoint out input.previousOutput)
    (fun out input => by
      rw [appendPoint_eq out, appendPoint_eq ByteArray.empty, appendOutPoint_prefix out])
    inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change prevoutsMessage inputs = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, (prevoutFields_iff _ _).mp source, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, (prevoutFields_iff _ _).mpr rfl, orderedJoin_foldr _⟩

private theorem sequenceFields_iff (inputs : List InputView) (fields : List ByteArray) :
    SequenceFields inputs fields ↔ fields = inputs.map (fun input => appendUInt32 ByteArray.empty input.sequence) := by
  constructor
  · intro source
    induction source with
    | nil => rfl
    | @cons input _ _ _ first _ rest =>
        have same := first.2.trans (uint32Bytes_appendUInt32 input.sequence).2.symm
        simp only [List.map_cons, same, rest]
  · rintro rfl
    induction inputs with
    | nil => exact .nil
    | cons input _ rest => exact .cons (uint32Bytes_appendUInt32 input.sequence) rest

theorem sequence_message_iff (inputs : List InputView) (message : ByteArray) :
    SequenceMessage inputs message ↔ message = sequenceMessage inputs := by
  have encoded := foldl_effect_fields (fun out (input : InputView) => appendUInt32 out input.sequence)
    (fun out input => appendUInt32_prefix out input.sequence) inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change sequenceMessage inputs = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, (sequenceFields_iff _ _).mp source, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, (sequenceFields_iff _ _).mpr rfl, orderedJoin_foldr _⟩

private abbrev writeOutput (source acc : ByteArray) (output : OutputView) : ByteArray :=
  Zcash.Transaction.Transparent.Wire.appendOutput acc (output.materialize source)

private theorem outputBytes_iff (source : ByteArray) (output : OutputView) (field : ByteArray)
    (bounds : (output.materialize source).WellFormed) :
    OutputBytes source output field ↔ field = writeOutput source ByteArray.empty output := by
  let payload := output.scriptPubKey.extract source
  have size := compactSizeBytes_appendCompactSize64 payload.size bounds.2
  have amount := i64Bytes_appendI64 output.value bounds.1
  have frame : writeOutput source ByteArray.empty output =
      (appendI64 ByteArray.empty output.value ++ appendCompactSize64 ByteArray.empty payload.size) ++ payload := by
    change (appendCompactSize64 (appendI64 ByteArray.empty output.value) payload.size).fastAppend payload = _
    rw [ByteArray.fastAppend_eq, appendCompactSize64_prefix]
  constructor
  · rintro ⟨value, len, v, n, joined⟩
    rw [orderedJoin_eq_foldr joined, v.2.trans amount.2.symm, n.2.trans size.2.symm, frame]
    simp [ByteArray.append_assoc, payload]
  · rintro rfl
    refine ⟨_, _, amount, size, ?_⟩
    rw [frame]
    simpa [ByteArray.append_assoc] using orderedJoin_foldr
      [appendI64 ByteArray.empty output.value, appendCompactSize64 ByteArray.empty payload.size, payload]

private theorem outputFields_iff (source : ByteArray) (outputs : List OutputView) (fields : List ByteArray)
    (bounds : ∀ output ∈ outputs, (output.materialize source).WellFormed) :
    OutputFields source outputs fields ↔ fields = outputs.map (writeOutput source ByteArray.empty) := by
  constructor
  · intro framed
    induction framed with
    | nil => rfl
    | @cons output _ _ _ first _ rest =>
        simp only [List.map_cons, (outputBytes_iff _ _ _ (bounds output (by simp))).mp first,
          rest (fun other member => bounds other (List.mem_cons_of_mem _ member))]
  · rintro rfl
    induction outputs with
    | nil => exact .nil
    | cons output _ rest =>
        exact .cons ((outputBytes_iff _ _ _ (bounds output (by simp))).mpr rfl)
          (rest (fun other member => bounds other (List.mem_cons_of_mem _ member)))

theorem outputs_message_iff (source : ByteArray) (outputs : List OutputView) (message : ByteArray)
    (bounds : ∀ output ∈ outputs, (output.materialize source).WellFormed) :
    OutputsMessage source outputs message ↔ message = outputsMessage source outputs := by
  have encoded := foldl_effect_fields (writeOutput source)
    (fun acc output => Zcash.Transaction.Transparent.Wire.appendOutput_prefix acc (output.materialize source))
    outputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change outputsMessage source outputs = _ at encoded
  constructor
  · rintro ⟨fields, framed, ordered⟩
    rw [orderedJoin_eq_foldr ordered, (outputFields_iff _ _ _ bounds).mp framed, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, (outputFields_iff _ _ _ bounds).mpr rfl, orderedJoin_foldr _⟩

theorem prevoutsNode_spec_iff (inputs : List InputView) (node : Node) :
    PrevoutsNodeSpec inputs node ↔ node = prevoutsNode inputs := by
  simp [PrevoutsNodeSpec, prevouts_message_iff, prevoutsNode]

theorem sequenceNode_spec_iff (inputs : List InputView) (node : Node) :
    SequenceNodeSpec inputs node ↔ node = sequenceNode inputs := by
  simp [SequenceNodeSpec, sequence_message_iff, sequenceNode]

theorem outputsNode_spec_iff (source : ByteArray) (outputs : List OutputView) (node : Node)
    (bounds : ∀ output ∈ outputs, (output.materialize source).WellFormed) :
    OutputsNodeSpec source outputs node ↔ node = outputsNode source outputs := by
  simp [OutputsNodeSpec, fun msg => outputs_message_iff source outputs msg bounds, outputsNode]

/-- Per-output signed/CompactSize framing follows from the raw original source. -/
theorem output_bounds {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    ∀ output ∈ view.outputs, (output.materialize view.bytes).WellFormed := by
  intro output present
  exact wire.materialize_wellFormed.2.2.2.2.1 _ (List.mem_map.mpr ⟨output, present, rfl⟩)

/-- The absent and active T.2 branches, including empty children, correspond
exactly to the executable transparent tree at a valid V5 source. -/
theorem transparentNode_spec_iff {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) (node : Node) :
    TransparentNodeSpec view node ↔ node = transparentNode view := by
  by_cases empty : view.inputs = [] ∧ view.outputs = []
  · simp [TransparentNodeSpec, transparentNode, empty]
  · simp [TransparentNodeSpec, transparentNode, empty, prevoutsNode_spec_iff, sequenceNode_spec_iff,
      fun outputNode => outputsNode_spec_iff view.bytes view.outputs outputNode (output_bounds wire)]

theorem transparentNode_spec {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    TransparentNodeSpec view (transparentNode view) :=
  (transparentNode_spec_iff wire _).mpr rfl

/-- Factoring a field projection out of a sequential message accumulator. -/
theorem foldl_effect_projection {α β : Type} (project : α → β) (write : ByteArray → β → ByteArray)
    (items : List α) (acc : ByteArray) :
    items.foldl (fun out item => write out (project item)) acc =
      (items.map project).foldl write acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (write acc (project item))

theorem prevouts_message_eq_of_inputs {left right : List InputView}
    (same : left.map InputView.previousOutput = right.map InputView.previousOutput) :
    prevoutsMessage left = prevoutsMessage right := by
  unfold prevoutsMessage
  rw [foldl_effect_projection InputView.previousOutput appendOutPoint left,
    foldl_effect_projection InputView.previousOutput appendOutPoint right, same]

theorem sequence_message_eq_of_inputs {left right : List InputView}
    (same : left.map InputView.sequence = right.map InputView.sequence) :
    sequenceMessage left = sequenceMessage right := by
  unfold sequenceMessage
  rw [foldl_effect_projection InputView.sequence appendUInt32 left,
    foldl_effect_projection InputView.sequence appendUInt32 right, same]

theorem outputs_message_eq_of_outputs {leftSource rightSource : ByteArray} {left right : List OutputView}
    (same : left.map (OutputView.materialize leftSource) = right.map (OutputView.materialize rightSource)) :
    outputsMessage leftSource left = outputsMessage rightSource right := by
  change left.foldl (writeOutput leftSource) ByteArray.empty = right.foldl (writeOutput rightSource) ByteArray.empty
  rw [foldl_effect_projection (OutputView.materialize leftSource) Zcash.Transaction.Transparent.Wire.appendOutput left,
    foldl_effect_projection (OutputView.materialize rightSource) Zcash.Transaction.Transparent.Wire.appendOutput right,
    same]

/-- T.2 depends on the selected effect payload alone, not on the scripts or on
the coordinates at which the wire reader found those fields. -/
theorem transparentNode_eq_of_effectPayload {left right : Zcash.Transaction.V5.View}
    (same : Fields.effectPayload left = Fields.effectPayload right) :
    transparentNode left = transparentNode right := by
  have inputSame := congrArg Fields.EffectPayload.inputs same
  have outputSame := congrArg Fields.EffectPayload.outputs same
  have points : left.inputs.map InputView.previousOutput = right.inputs.map InputView.previousOutput := by
    simpa [Fields.effectPayload, List.map_map, Function.comp_def] using
      congrArg (List.map Fields.TransparentInputEffect.previousOutput) inputSame
  have sequences : left.inputs.map InputView.sequence = right.inputs.map InputView.sequence := by
    simpa [Fields.effectPayload, List.map_map, Function.comp_def] using
      congrArg (List.map Fields.TransparentInputEffect.sequence) inputSame
  have inputEmpty : (left.inputs = []) = (right.inputs = []) := by
    simpa only [Fields.effectPayload, List.map_eq_nil_iff] using congrArg (fun values => values = []) inputSame
  have outputEmpty : (left.outputs = []) = (right.outputs = []) := by
    simpa only [Fields.effectPayload, List.map_eq_nil_iff] using congrArg (fun values => values = []) outputSame
  simp only [transparentNode, inputEmpty, outputEmpty, prevoutsNode, sequenceNode, outputsNode,
    prevouts_message_eq_of_inputs points, sequence_message_eq_of_inputs sequences,
    outputs_message_eq_of_outputs outputSame]

end Zcash.Transaction.Digest.V5
