module

public import Zcash.Transaction.SignatureDigest.V4.Exec
public import Zcash.Transaction.SignatureDigest.V4.SourceBytes
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs
public import Zcash.Transaction.SignatureDigest.V4.FinalMessageProofs
public import Zcash.Transaction.V4.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3
attribute [local simp] bind pure Except.bind Except.pure

private def canonicalPlan (view : Zcash.Transaction.V4.View) (context : Context) : Plan :=
  ⟨componentMessages view context, assembleFinalMessage view context, finalPersonalization context.branchId⟩

private theorem target_ok_iff (view : Zcash.Transaction.V4.View) (context : Context) :
    checkTarget view context = .ok () ↔
      match context.target with
      | .noTransparentInput => True
      | .transparent index scriptCode amount =>
        index < view.inputs.length ∧ scriptCode.size ≤ maxCompactSize64 ∧ I64InRange amount := by
  cases target : context.target with
  | noTransparentInput => simp [checkTarget, target]
  | transparent index scriptCode amount =>
    cases found : view.inputs[index]? with
    | none =>
      have outside := Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp found)
      simp [checkTarget, target, outside]
    | some input =>
      have inside := (List.getElem?_eq_some_iff.mp found).choose
      by_cases script : scriptCode.size ≤ maxCompactSize64 <;> by_cases value : I64InRange amount <;>
        simp [checkTarget, target, inside, script, value]

private theorem joinAuthorization_ok_iff (view : Zcash.Transaction.V4.View) :
    checkJoinSplitAuthorization view = .ok () ↔
      view.joinSplits.isEmpty = true ∨ view.authorization.isSome := by
  cases joins : view.joinSplits.isEmpty <;> cases auth : view.authorization <;>
    simp [checkJoinSplitAuthorization, joins, auth]

private theorem plan_ok_iff (view : Zcash.Transaction.V4.View) (context : Context) (planned : Plan) :
    plan view context = .ok planned ↔ ContextValid view context ∧ planned = canonicalPlan view context := by
  have checks : ContextValid view context ↔
      checkJoinSplitAuthorization view = .ok () ∧ checkTarget view context = .ok () :=
    and_congr (joinAuthorization_ok_iff view).symm (target_ok_iff view context).symm
  rw [checks]
  cases target : checkTarget view context <;> cases auth : checkJoinSplitAuthorization view <;>
    simp [plan, target, auth, canonicalPlan, eq_comm]

/-- The active V4 plan exists exactly for a representable target and, when
needed, the transaction's actual JoinSplit public key. -/
theorem plan_context_iff (view : Zcash.Transaction.V4.View) (context : Context) :
    (∃ planned, plan view context = .ok planned) ↔ ContextValid view context := by
  constructor
  · rintro ⟨planned, computed⟩
    exact ((plan_ok_iff view context planned).mp computed).1
  · intro valid
    exact ⟨_, (plan_ok_iff view context _).mpr ⟨valid, rfl⟩⟩
/-- An indexed transparent target outside the source input vector is a typed
context refusal; it is never reinterpreted as the no-input target. -/
theorem plan_refuses_inputIndex (view : Zcash.Transaction.V4.View) (context : Context)
    (index : Nat) (scriptCode : ByteArray) (amount : Int)
    (target : context.target = .transparent index scriptCode amount)
    (outOfRange : view.inputs.length ≤ index) :
    plan view context = .error .inputIndex := by
  simp [plan, bind, Except.bind, checkTarget, target,
    List.getElem?_eq_none_iff.mpr outOfRange]

private def prevoutDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) : Digest :=
  if anyoneCanPay context.rawHashType then zero else hash prevoutsPersonalization (prevoutsMessage view)

private def sequenceDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) : Digest :=
  if anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType then
    zero
  else hash sequencePersonalization (sequenceMessage view)

private def outputDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) : Digest :=
  ((selectedOutputMessage view context).map (hash outputsPersonalization)).getD zero

private def joinSplitDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View) : Digest :=
  if view.joinSplits.isEmpty then zero else hash joinSplitsPersonalization (joinSplitsMessage view)

private def saplingSpendDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View) : Digest :=
  if view.spends.isEmpty then zero else hash saplingSpendsPersonalization (saplingSpendsMessage view)

private def saplingOutputDigest (hash : Interpretation) (view : Zcash.Transaction.V4.View) : Digest :=
  if view.saplingOutputs.isEmpty then zero else
    hash saplingOutputsPersonalization (saplingOutputsMessage view)
private theorem outputsActive_eq_isSome (view : Zcash.Transaction.V4.View) (context : Context) :
    outputsActive view context = (selectedOutputMessage view context).isSome := by
  cases noneMode : isNone context.rawHashType <;> cases singleMode : isSingle context.rawHashType <;>
    cases target : context.target with
  | noTransparentInput =>
    simp [outputsActive, selectedOutputMessage, noneMode, singleMode, target]
  | transparent index scriptCode amount =>
    cases selected : view.outputs[index]? <;>
      simp [outputsActive, selectedOutputMessage, noneMode, singleMode, target, selected]


private theorem assemble_components (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) :
    assembleFinalMessage view context
      ((componentMessages view context).map fun entry => hash entry.2.1 entry.2.2) =
      finalMessage view context (prevoutDigest hash view context) (sequenceDigest hash view context)
        (outputDigest hash view context) (joinSplitDigest hash view) (saplingSpendDigest hash view)
        (saplingOutputDigest hash view) := by
  unfold assembleFinalMessage componentMessages prevoutDigest sequenceDigest outputDigest joinSplitDigest
    saplingSpendDigest saplingOutputDigest
  rw [outputsActive_eq_isSome]
  generalize anyoneCanPay context.rawHashType = acp
  generalize (acp || isNone context.rawHashType || isSingle context.rawHashType) = suppressSequence
  generalize selectedOutputMessage view context = output
  generalize view.joinSplits.isEmpty = emptyJoins
  generalize view.spends.isEmpty = emptySpends
  generalize view.saplingOutputs.isEmpty = emptyOutputs
  cases acp <;> cases suppressSequence <;> cases output <;> cases emptyJoins <;>
    cases emptySpends <;> cases emptyOutputs <;> rfl

/-- A plan assembled from a valid V4 context consumes exactly its own active
component replies; no missing or surplus slot can produce a final message. -/
theorem plan_finalMessage (hash : Interpretation) {view : Zcash.Transaction.V4.View}
    {context : Context} {planned : Plan} (plannedOk : plan view context = .ok planned) :
    ∃ message, planned.finalMessage
      (planned.componentMessages.map fun component => hash component.2.1 component.2.2) = some message := by
  obtain ⟨valid, rfl⟩ := (plan_ok_iff view context planned).mp plannedOk
  change ∃ message, assembleFinalMessage view context
    ((componentMessages view context).map fun entry => hash entry.2.1 entry.2.2) = some message
  rw [assemble_components]
  cases target : context.target with
  | noTransparentInput => simp [finalMessage, target]
  | transparent inputIndex scriptCode amount =>
    have limits := valid.2
    rw [target] at limits
    cases found : view.inputs[inputIndex]? with
    | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp found) limits.1).elim
    | some input => simp [finalMessage, target, found]

private theorem digest_planned (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) (valid : ContextValid view context) :
    digest hash view context =
      match finalMessage view context (prevoutDigest hash view context) (sequenceDigest hash view context)
          (outputDigest hash view context) (joinSplitDigest hash view) (saplingSpendDigest hash view)
          (saplingOutputDigest hash view) with
      | none => .error .missingAuthorization
      | some message => .ok (hash (finalPersonalization context.branchId) message) := by
  rw [digest, (plan_ok_iff view context _).mpr ⟨valid, rfl⟩]
  simp [canonicalPlan, assemble_components] <;> rfl

private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendField : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out = out ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [ih, appendField out item, ByteArray.append_assoc]

private theorem outPointFields_map {inputs : List Zcash.Transaction.Transparent.Wire.InputView}
    {fields : List ByteArray} (source : OutPointFields inputs fields) :
    fields = inputs.map (fun input => appendOutPoint ByteArray.empty input.previousOutput) := by
  induction source with
  | nil => rfl
  | cons first _ rest =>
    simp only [List.map_cons, Zcash.Transaction.SignatureDigest.V3.outPointBytes_eq_appendOutPoint first,
      rest]
    rfl

private theorem map_outPointFields (inputs : List Zcash.Transaction.Transparent.Wire.InputView) :
    OutPointFields inputs (inputs.map fun input => appendOutPoint ByteArray.empty input.previousOutput) := by
  induction inputs with
  | nil => exact .nil
  | cons input _ rest =>
    exact .cons (Zcash.Transaction.SignatureDigest.V3.appendOutPoint_source input.previousOutput) rest

theorem prevoutsMessage_eq_iff (view : Zcash.Transaction.V4.View) (bytes : ByteArray) :
    PrevoutsMessage view bytes ↔ bytes = prevoutsMessage view := by
  have encoded := foldl_fields (fun out (input : Zcash.Transaction.Transparent.Wire.InputView) =>
    appendOutPoint out input.previousOutput)
    (fun out input => Zcash.Transaction.SignatureDigest.V3.appendOutPoint_prefix out input.previousOutput)
    view.inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change prevoutsMessage view = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered, outPointFields_map source,
      encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_outPointFields view.inputs,
      Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _⟩

private theorem sequenceFields_map {inputs : List Zcash.Transaction.Transparent.Wire.InputView}
    {fields : List ByteArray} (source : SequenceFields inputs fields) :
    fields = inputs.map (fun input => appendUInt32 ByteArray.empty input.sequence) := by
  induction source with
  | nil => rfl
  | @cons input _ _ _ first _ rest =>
    have valueEq := first.2.trans
      (Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 input.sequence).2.symm
    simp only [List.map_cons, valueEq, rest]

private theorem map_sequenceFields (inputs : List Zcash.Transaction.Transparent.Wire.InputView) :
    SequenceFields inputs (inputs.map fun input => appendUInt32 ByteArray.empty input.sequence) := by
  induction inputs with
  | nil => exact .nil
  | cons input _ rest =>
    exact .cons (Zcash.Transaction.SignatureDigest.V3.uint32Bytes_appendUInt32 input.sequence) rest

theorem sequenceMessage_eq_iff (view : Zcash.Transaction.V4.View) (bytes : ByteArray) :
    SequenceMessage view bytes ↔ bytes = sequenceMessage view := by
  have encoded := foldl_fields (fun out (input : Zcash.Transaction.Transparent.Wire.InputView) =>
    appendUInt32 out input.sequence)
    (fun out input => by
      exact Zcash.Encoding.Words.appendUInt32_prefix out input.sequence)
    view.inputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change sequenceMessage view = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered, sequenceFields_map source,
      encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_sequenceFields view.inputs,
      Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _⟩
private theorem appendOutputView_fields (view : Zcash.Transaction.V4.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) :
    appendOutputView ByteArray.empty view output =
      (appendI64 ByteArray.empty output.value ++
        appendCompactSize64 ByteArray.empty (output.scriptPubKey.extract view.bytes).size) ++
        output.scriptPubKey.extract view.bytes := by
  unfold appendOutputView appendVarBytes
  rw [appendCompactSize64_prefix, ByteArray.fastAppend_eq]

private theorem outputBytes_eq_iff {view : Zcash.Transaction.V4.View}
    (output : Zcash.Transaction.Transparent.Wire.OutputView)
    (bounds : I64InRange output.value ∧
      (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    OutputBytes view output bytes ↔ bytes = appendOutputView ByteArray.empty view output := by
  have value := Zcash.Transaction.SignatureDigest.V3.i64Bytes_appendI64 output.value bounds.1
  have script := Zcash.Transaction.SignatureDigest.V3.compactSizeBytes_appendCompactSize64 _ bounds.2
  constructor
  · rintro ⟨valueBytes, scriptLength, valueSource, lengthSource, joined⟩
    have valueEq := valueSource.2.trans value.2.symm
    have lengthEq := lengthSource.2.trans script.2.symm
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr joined, valueEq, lengthEq,
      appendOutputView_fields]
    simp [ByteArray.append_assoc]
  · rintro rfl
    refine ⟨_, _, value, script, ?_⟩
    rw [appendOutputView_fields]
    simpa [ByteArray.append_assoc] using
      Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr
        [appendI64 ByteArray.empty output.value,
          appendCompactSize64 ByteArray.empty (output.scriptPubKey.extract view.bytes).size,
          output.scriptPubKey.extract view.bytes]

private theorem outputFields_map {view : Zcash.Transaction.V4.View}
    {outputs : List Zcash.Transaction.Transparent.Wire.OutputView} {fields : List ByteArray}
    (source : OutputFields view outputs fields)
    (bounds : ∀ output ∈ outputs,
      I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64) :
    fields = outputs.map (appendOutputView ByteArray.empty view) := by
  induction source with
  | nil => rfl
  | @cons output _ _ _ first _ rest =>
    simp only [List.map_cons, (outputBytes_eq_iff output (bounds output (by simp)) _).mp first,
      rest (fun other member => bounds other (List.mem_cons_of_mem _ member))]

private theorem map_outputFields (view : Zcash.Transaction.V4.View)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView)
    (bounds : ∀ output ∈ outputs,
      I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64) :
    OutputFields view outputs (outputs.map (appendOutputView ByteArray.empty view)) := by
  induction outputs with
  | nil => exact .nil
  | cons output _ rest =>
    exact .cons ((outputBytes_eq_iff output (bounds output (by simp)) _).mpr rfl)
      (rest (fun other member => bounds other (List.mem_cons_of_mem _ member)))

private theorem appendOutputView_prefix (out : ByteArray) (view : Zcash.Transaction.V4.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) :
    appendOutputView out view output = out ++ appendOutputView ByteArray.empty view output := by
  unfold appendOutputView
  rw [appendVarBytes_prefix, appendI64_prefix, ByteArray.append_assoc,
    ← appendVarBytes_prefix (appendI64 ByteArray.empty output.value)]

theorem outputsMessage_eq_iff_of_bounds (view : Zcash.Transaction.V4.View)
    (bounds : ∀ output ∈ view.outputs,
      I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    OutputsMessage view bytes ↔ bytes = outputsMessage view := by
  have encoded := foldl_fields (fun out output => appendOutputView out view output)
    (fun out output => appendOutputView_prefix out view output) view.outputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change outputsMessage view = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered,
      outputFields_map source bounds, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_outputFields view view.outputs bounds,
      Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _⟩
private theorem output_wire_bounds {cursor next : Cursor} {view : Zcash.Transaction.V4.View}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (wire : Zcash.Transaction.Transparent.Wire.OutputWireSpec cursor output next)
    (backing : cursor.bytes = view.bytes) :
    I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64 := by
  have scriptInfo := Zcash.Transaction.Transparent.Wire.OutputWireSpec.script_length wire
  have valid := (Zcash.Transaction.Transparent.Wire.outputWireSpec_script_bounds wire).1
  change Zcash.Encoding.Fields.RawOutputSpec cursor
    { value := output.value, script := output.scriptPubKey, next } at wire
  obtain ⟨_, valueSource, _⟩ := wire
  refine ⟨I64Spec_value_range valueSource, ?_⟩
  obtain ⟨_, count, _, countSource, scriptLength⟩ := scriptInfo
  rw [backing] at valid
  rw [Span.extract_size valid, scriptLength]
  exact CompactSize64Spec_value_range countSource

private theorem output_source_bounds {view : Zcash.Transaction.V4.View}
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    {output : Zcash.Transaction.Transparent.Wire.OutputView} (present : output ∈ view.outputs) :
    I64InRange output.value ∧ (output.scriptPubKey.extract view.bytes).size ≤ maxCompactSize64 := by
  rcases source with ⟨cursorEq, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, _, _, _, _, _, _, _, _, inputs, outputs, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, _, outputWire, bytesEq, _, _, _⟩ :=
    outputs.member_range Zcash.Transaction.Transparent.Wire.outputWireMinimum present
  have afterEnvelopeBytes : afterEnvelope.bytes = view.bytes := by
    calc
      afterEnvelope.bytes = view.cursor.bytes := by
        simpa [Zcash.Transaction.V4.View.bytes] using envelope.advances.2.1
      _ = view.bytes := rfl
  have afterInputsBytes : afterInputs.bytes = view.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  exact output_wire_bounds outputWire (bytesEq.trans afterInputsBytes)

private theorem joinSplitFields_map {view : Zcash.Transaction.V4.View}
    {descriptions : List Zcash.Pools.Sprout.Groth16Wire.View} {fields : List ByteArray}
    (source : JoinSplitFields view descriptions fields) :
    fields = descriptions.map (fun description =>
      view.bytes.extract description.span.start description.span.stop) := by
  induction source with
  | nil => rfl
  | cons first _ rest => simp only [List.map_cons, first, rest]

private theorem map_joinSplitFields (view : Zcash.Transaction.V4.View)
    (descriptions : List Zcash.Pools.Sprout.Groth16Wire.View) :
    JoinSplitFields view descriptions (descriptions.map fun description =>
      view.bytes.extract description.span.start description.span.stop) := by
  induction descriptions with
  | nil => exact .nil
  | cons description descriptions rest => exact .cons rfl rest

theorem joinSplitsMessage_eq_iff {view : Zcash.Transaction.V4.View}
    {authorization : Zcash.Transaction.JoinSplitAuthorization.AuthorizationView}
    (authorized : view.authorization = some authorization) (bytes : ByteArray) :
    JoinSplitsMessage view bytes ↔ bytes = joinSplitsMessage view := by
  have encoded := foldl_fields (fun out (description : Zcash.Pools.Sprout.Groth16Wire.View) =>
    out.fastAppend (view.bytes.extract description.span.start description.span.stop))
    (fun out description => by simp [ByteArray.fastAppend_eq])
    view.joinSplits ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.fastAppend_eq] at encoded
  have joined : joinSplitsMessage view =
      (view.joinSplits.map (fun description =>
        view.bytes.extract description.span.start description.span.stop) ++
        [authorization.publicKey.extract view.bytes]).foldr (· ++ ·) ByteArray.empty := by
    simp only [joinSplitsMessage, authorized, ByteArray.fastAppend_eq,
      Zcash.Transaction.SignatureDigest.V3.append_foldr_fields, List.foldr_cons, List.foldr_nil,
      ByteArray.append_empty]
    exact congrArg (fun descriptions => descriptions ++ authorization.publicKey.extract view.bytes) encoded
  constructor
  · rintro ⟨descriptions, publicKey, fields, key, ordered⟩
    simp only [authorized] at key
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered, joinSplitFields_map fields,
      key, joined]
  · rintro rfl
    rw [joined]
    refine ⟨_, authorization.publicKey.extract view.bytes,
      map_joinSplitFields view view.joinSplits, ?_,
      Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _⟩
    simp [authorized]
theorem selectedOutputMessage_iff {view : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (context : Context) (bytes : ByteArray) :
    selectedOutputMessage view context = some bytes ↔ SelectedOutputMessage view context bytes := by
  cases noneMode : isNone context.rawHashType with
  | true => simp [selectedOutputMessage, SelectedOutputMessage, noneMode]
  | false =>
    cases singleMode : isSingle context.rawHashType with
    | false =>
      have bounds := fun output member => output_source_bounds wire (output := output) member
      simp [selectedOutputMessage, SelectedOutputMessage, noneMode, singleMode,
        outputsMessage_eq_iff_of_bounds view bounds, eq_comm]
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

private theorem saplingSpendFields_map {view : Zcash.Transaction.V4.View}
    {spends : List Zcash.Pools.Sapling.WireV4.Spend.View} {fields : List ByteArray}
    (source : SaplingSpendFields view spends fields) :
    fields = spends.map (fun spend => view.bytes.extract spend.span.start (spend.span.stop - 64)) := by
  induction source with
  | nil => rfl
  | cons first _ rest => simp only [List.map_cons, first, rest]

private theorem map_saplingSpendFields (view : Zcash.Transaction.V4.View)
    (spends : List Zcash.Pools.Sapling.WireV4.Spend.View) :
    SaplingSpendFields view spends
      (spends.map fun spend => view.bytes.extract spend.span.start (spend.span.stop - 64)) := by
  induction spends with
  | nil => exact .nil
  | cons spend spends rest => exact .cons rfl rest

theorem saplingSpendsMessage_eq_iff (view : Zcash.Transaction.V4.View) (bytes : ByteArray) :
    SaplingSpendsMessage view bytes ↔ bytes = saplingSpendsMessage view := by
  have encoded := foldl_fields (fun out (spend : Zcash.Pools.Sapling.WireV4.Spend.View) =>
    out.fastAppend (view.bytes.extract spend.span.start (spend.span.stop - 64)))
    (fun out spend => by simp [ByteArray.fastAppend_eq]) view.spends ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.fastAppend_eq] at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered,
      saplingSpendFields_map source]
    unfold saplingSpendsMessage
    simp only [ByteArray.fastAppend_eq, Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes]
    exact encoded.symm
  · rintro rfl
    refine ⟨_, map_saplingSpendFields view view.spends, ?_⟩
    unfold saplingSpendsMessage
    simp only [ByteArray.fastAppend_eq, Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes]
    rw [encoded]
    exact Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _

private theorem saplingOutputFields_map {view : Zcash.Transaction.V4.View}
    {outputs : List Zcash.Pools.Sapling.WireV4.Output.View} {fields : List ByteArray}
    (source : SaplingOutputFields view outputs fields) :
    fields = outputs.map (fun output => view.bytes.extract output.span.start output.span.stop) := by
  induction source with
  | nil => rfl
  | cons first _ rest => simp only [List.map_cons, first, rest]

private theorem map_saplingOutputFields (view : Zcash.Transaction.V4.View)
    (outputs : List Zcash.Pools.Sapling.WireV4.Output.View) :
    SaplingOutputFields view outputs
      (outputs.map fun output => view.bytes.extract output.span.start output.span.stop) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs rest => exact .cons rfl rest

theorem saplingOutputsMessage_eq_iff (view : Zcash.Transaction.V4.View) (bytes : ByteArray) :
    SaplingOutputsMessage view bytes ↔ bytes = saplingOutputsMessage view := by
  have encoded := foldl_fields (fun out (output : Zcash.Pools.Sapling.WireV4.Output.View) =>
    out.fastAppend (view.bytes.extract output.span.start output.span.stop))
    (fun out output => by simp [ByteArray.fastAppend_eq]) view.saplingOutputs ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.fastAppend_eq] at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [Zcash.Transaction.SignatureDigest.V3.orderedJoin_eq_foldr ordered,
      saplingOutputFields_map source]
    unfold saplingOutputsMessage
    simp only [ByteArray.fastAppend_eq]
    exact encoded.symm
  · rintro rfl
    refine ⟨_, map_saplingOutputFields view view.saplingOutputs, ?_⟩
    unfold saplingOutputsMessage
    simp only [ByteArray.fastAppend_eq]
    rw [encoded]
    exact Zcash.Transaction.SignatureDigest.V3.orderedJoin_foldr _
private theorem active_component_eq_iff (digest : Digest) (hash : ByteArray → Digest)
    (source : ByteArray → Prop) (serialized : ByteArray)
    (exactBytes : ∀ bytes, source bytes ↔ bytes = serialized) :
    (∃ bytes, source bytes ∧ digest = hash bytes) ↔ digest = hash serialized := by
  constructor
  · rintro ⟨bytes, encoded, computed⟩
    rwa [(exactBytes bytes).mp encoded] at computed
  · intro computed
    exact ⟨serialized, (exactBytes _).mpr rfl, computed⟩

private theorem optional_component_eq_iff (digest : Digest) (hash : ByteArray → Digest)
    (source : ByteArray → Prop) (serialized : Option ByteArray)
    (exactBytes : ∀ bytes, serialized = some bytes ↔ source bytes) :
    ((∃ bytes, source bytes ∧ digest = hash bytes) ∨ ((¬ ∃ bytes, source bytes) ∧ digest = zero)) ↔
      digest = (serialized.map hash).getD zero := by
  cases serialized with
  | none =>
    simp [← exactBytes]
  | some message =>
    have present : source message := (exactBytes message).mp rfl
    constructor
    · rintro (⟨bytes, sourceBytes, computed⟩ | ⟨absent, _⟩)
      · rw [← Option.some.inj ((exactBytes bytes).mpr sourceBytes)] at computed
        exact computed
      · exact False.elim (absent ⟨message, present⟩)
    · intro computed
      exact Or.inl ⟨message, present, computed⟩

private theorem component_selection_eq_iff (hash : Interpretation) {view : Zcash.Transaction.V4.View}
    (context : Context) (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context)
    (prevouts sequences outputs joins spends saplingOutputs : Digest) :
    ComponentSelection hash view context prevouts sequences outputs joins spends saplingOutputs ↔
      prevouts = prevoutDigest hash view context ∧
        sequences = sequenceDigest hash view context ∧
        outputs = outputDigest hash view context ∧
        joins = joinSplitDigest hash view ∧
        spends = saplingSpendDigest hash view ∧
        saplingOutputs = saplingOutputDigest hash view := by
  unfold ComponentSelection prevoutDigest sequenceDigest outputDigest joinSplitDigest
    saplingSpendDigest saplingOutputDigest
  have p := active_component_eq_iff prevouts (hash prevoutsPersonalization) (PrevoutsMessage view)
    (prevoutsMessage view) (prevoutsMessage_eq_iff view)
  have s := active_component_eq_iff sequences (hash sequencePersonalization) (SequenceMessage view)
    (sequenceMessage view) (sequenceMessage_eq_iff view)
  have o := optional_component_eq_iff outputs (hash outputsPersonalization)
    (SelectedOutputMessage view context) (selectedOutputMessage view context)
    (fun bytes => selectedOutputMessage_iff wire context bytes)
  have j : (if view.joinSplits.isEmpty then joins = zero else
      ∃ bytes, JoinSplitsMessage view bytes ∧ joins = hash joinSplitsPersonalization bytes) ↔
      joins = (if view.joinSplits.isEmpty then zero
        else hash joinSplitsPersonalization (joinSplitsMessage view)) := by
    cases empty : view.joinSplits.isEmpty with
    | true => simp
    | false =>
      have hasAuthorization := valid.1.resolve_left (by simp [empty])
      cases authorization : view.authorization with
      | none => simp [authorization] at hasAuthorization
      | some auth =>
        exact active_component_eq_iff joins (hash joinSplitsPersonalization) (JoinSplitsMessage view)
          (joinSplitsMessage view) (joinSplitsMessage_eq_iff authorization)
  have sp : (if view.spends.isEmpty then spends = zero else
      ∃ bytes, SaplingSpendsMessage view bytes ∧ spends = hash saplingSpendsPersonalization bytes) ↔
      spends = (if view.spends.isEmpty then zero
        else hash saplingSpendsPersonalization (saplingSpendsMessage view)) := by
    cases empty : view.spends.isEmpty with
    | true => simp
    | false =>
      exact active_component_eq_iff spends (hash saplingSpendsPersonalization)
        (SaplingSpendsMessage view) (saplingSpendsMessage view) (saplingSpendsMessage_eq_iff view)
  have so : (if view.saplingOutputs.isEmpty then saplingOutputs = zero else
      ∃ bytes, SaplingOutputsMessage view bytes ∧
        saplingOutputs = hash saplingOutputsPersonalization bytes) ↔
      saplingOutputs = (if view.saplingOutputs.isEmpty then zero
        else hash saplingOutputsPersonalization (saplingOutputsMessage view)) := by
    cases empty : view.saplingOutputs.isEmpty with
    | true => simp
    | false =>
      exact active_component_eq_iff saplingOutputs (hash saplingOutputsPersonalization)
        (SaplingOutputsMessage view) (saplingOutputsMessage view)
        (saplingOutputsMessage_eq_iff view)
  rw [o, j, sp, so]
  split <;> split <;> simp [p, s]
/-- Source/executable equivalence for a valid V4 original view and full raw
context, under the same supplied personalized hash interpretation. -/
theorem digest_iff (hash : Interpretation) (view : Zcash.Transaction.V4.View) (context : Context)
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next) (result : Digest) :
    digest hash view context = .ok result ↔ DigestSpec hash view context result := by
  constructor
  · intro computed
    have valid : ContextValid view context := by
      cases planned : plan view context with
      | error error => simp [digest, planned] at computed
      | ok plan => exact (plan_context_iff view context).mp ⟨plan, planned⟩
    rw [digest_planned hash view context valid] at computed
    let prevouts := prevoutDigest hash view context
    let sequences := sequenceDigest hash view context
    let outputs := outputDigest hash view context
    let joins := joinSplitDigest hash view
    let spends := saplingSpendDigest hash view
    let saplingOutputs := saplingOutputDigest hash view
    cases encoded : finalMessage view context prevouts sequences outputs joins spends saplingOutputs with
    | none => simp [prevouts, sequences, outputs, joins, spends, saplingOutputs, encoded] at computed
    | some message =>
      dsimp only [prevouts, sequences, outputs, joins, spends, saplingOutputs] at encoded
      have resultEq : hash (finalPersonalization context.branchId) message = result := by
        simpa [encoded] using computed
      exact ⟨wire, valid, prevouts, sequences, outputs, joins, spends, saplingOutputs,
        finalPersonalization context.branchId, message,
        (component_selection_eq_iff hash context wire valid _ _ _ _ _ _).mpr
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        (finalPersonalization_iff _ _).mp rfl,
        (finalMessage_iff wire valid _ _ _ _ _ _ message).mp encoded, resultEq.symm⟩
  · rintro ⟨_, valid, prevouts, sequences, outputs, joins, spends, saplingOutputs, person, message,
      components, personalized, encoded, resultEq⟩
    obtain ⟨p, s, o, j, sp, so⟩ :=
      (component_selection_eq_iff hash context wire valid _ _ _ _ _ _).mp components
    have computed := (finalMessage_iff wire valid _ _ _ _ _ _ message).mpr encoded
    rw [p, s, o, j, sp, so] at computed
    rw [digest_planned hash view context valid, computed,
      (finalPersonalization_iff _ _).mpr personalized, resultEq]

/-- On one valid V4 wire view the same interpretation and raw context cannot
produce two different source digests. -/
theorem digestSpec_deterministic {hash : Interpretation} {view : Zcash.Transaction.V4.View}
    {context : Context} {first second : Digest} (left : DigestSpec hash view context first)
    (right : DigestSpec hash view context second) : first = second := by
  have bridge := digest_iff hash view context left.1
  exact Except.ok.inj ((bridge first).mpr left |>.symm.trans ((bridge second).mpr right))

private theorem exactWire_at_view {cursor : Cursor} {view : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next := by
  unfold Zcash.Transaction.V4.View.next
  rw [wire.1, wire.2.2.1]
  exact wire

/-- Exact execution binds both the original cursor extent and the source digest. -/
theorem decodeExact_iff (hash : Interpretation) (cursor : Cursor) (context : Context)
    (result : Digest) (view : Zcash.Transaction.V4.View) :
    decodeExact hash cursor context = .ok (result, view) ↔
      Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        DigestSpec hash view context result := by
  constructor
  · intro computed
    cases decoded : Zcash.Transaction.V4.decodeExact cursor with
    | error error => simp [decodeExact, Except.mapError, decoded] at computed
    | ok actual =>
      cases calculated : digest hash actual context with
      | error error => simp [decodeExact, Except.mapError, decoded, calculated] at computed
      | ok observed =>
        have eq : observed = result ∧ actual = view := by
          simpa [decodeExact, Except.mapError, decoded, calculated] using computed
        obtain ⟨observedEq, actualEq⟩ := eq
        subst observed
        subst actual
        have wire := (Zcash.Transaction.V4.decodeExact_view_iff cursor view).mp decoded
        exact ⟨wire, (digest_iff hash view context (exactWire_at_view wire) result).mp calculated⟩
  · rintro ⟨wire, specified⟩
    have decoded := (Zcash.Transaction.V4.decodeExact_view_iff cursor view).mpr wire
    have calculated := (digest_iff hash view context (exactWire_at_view wire) result).mpr specified
    simp [decodeExact, Except.mapError, decoded, calculated]
end Zcash.Transaction.SignatureDigest.V4
