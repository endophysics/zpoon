import Zcash.Transaction.SignatureDigest.V4.Proofs
import Zcash.Transaction.SignatureDigest.V4.SourceBytes
import Zcash.Transaction.V4.ValueReadbackProofs

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch
open Zcash.Transaction.SignatureDigest.V3

/-- NONE never selects a transparent output preimage, independently of the
number or contents of outputs. -/
theorem none_has_no_selected_output {view : Zcash.Transaction.V4.View} {context : Context}
    {bytes : ByteArray} (noneMode : isNone context.rawHashType = true) :
    ¬ SelectedOutputMessage view context bytes := by
  simp [SelectedOutputMessage, noneMode]

/-- ANYONECANPAY selects a literal zero previous-output digest. -/
theorem componentSelection_prevouts_zero_of_anyoneCanPay {hash : Interpretation}
    {view : Zcash.Transaction.V4.View} {context : Context}
    {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    (anyoneCanPayMode : anyoneCanPay context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits
      saplingSpends saplingOutputs) :
    prevouts = zero := by
  simpa [ComponentSelection, anyoneCanPayMode] using selected.1

/-- NONE and SINGLE disable the aggregate sequence component only; an indexed
transparent target retains its own sequence in the final suffix. -/
theorem componentSelection_sequences_zero_of_none_or_single {hash : Interpretation}
    {view : Zcash.Transaction.V4.View} {context : Context}
    {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    (mode : isNone context.rawHashType = true ∨ isSingle context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits
      saplingSpends saplingOutputs) :
    sequences = zero := by
  rcases mode with noneMode | singleMode
  · simpa [ComponentSelection, noneMode] using selected.2.1
  · simpa [ComponentSelection, singleMode] using selected.2.1

/-- NONE selects a literal zero output digest, even if transparent outputs are
present and nonempty. -/
theorem componentSelection_outputs_zero_of_none {hash : Interpretation}
    {view : Zcash.Transaction.V4.View} {context : Context}
    {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    (noneMode : isNone context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits
      saplingSpends saplingOutputs) :
    outputs = zero := by
  rcases selected.2.2.1 with included | omitted
  · obtain ⟨bytes, message, _⟩ := included
    exact False.elim (none_has_no_selected_output noneMode message)
  · exact omitted.2

/-- A nonempty Spend vector selects its ordered Spend request as a member,
regardless of ANYONECANPAY, NONE, or SINGLE. -/
theorem componentMessages_saplingSpends {view : Zcash.Transaction.V4.View} {context : Context}
    (nonempty : view.spends.isEmpty = false) :
    (.saplingSpends, saplingSpendsPersonalization, saplingSpendsMessage view) ∈
      componentMessages view context := by
  simp [componentMessages, nonempty]

/-- A nonempty Sapling Output vector selects its ordered Output request as a
member, independently of all transparent mode bits. -/
theorem componentMessages_saplingOutputs {view : Zcash.Transaction.V4.View} {context : Context}
    (nonempty : view.saplingOutputs.isEmpty = false) :
    (.saplingOutputs, saplingOutputsPersonalization, saplingOutputsMessage view) ∈
      componentMessages view context := by
  simp [componentMessages, nonempty]


/-- The selected message for a no-input target has no transparent suffix. This
is a type-level target distinction, so no script or amount can leak into it. -/
theorem finalMessage_noTransparentInput {view : Zcash.Transaction.V4.View}
    {context : Context} {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    (target : context.target = .noTransparentInput) :
    finalMessage view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs =
      some (finalPrefix view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs) := by
  simp [finalMessage, target]

/-- SINGLE without a no-input target can request an output only at the selected
ordinal; a missing output is disabled rather than a Bitcoin-style constant
final digest. -/
theorem outputsActive_single_iff {view : Zcash.Transaction.V4.View} {context : Context}
    {index : Nat} {scriptCode : ByteArray} {amount : Int}
    (notNone : isNone context.rawHashType = false) (single : isSingle context.rawHashType = true)
    (target : context.target = .transparent index scriptCode amount) :
    outputsActive view context = (view.outputs[index]?).isSome := by
  simp [outputsActive, notNone, single, target]

/-- JoinSplit selection, like both Sapling selections, does not depend on
transparent input, output mode, or ANYONECANPAY. -/
theorem componentMessages_joinSplits {view : Zcash.Transaction.V4.View} {context : Context}
    (nonempty : view.joinSplits.isEmpty = false) :
    (.joinSplits, joinSplitsPersonalization, joinSplitsMessage view) ∈ componentMessages view context := by
  simp [componentMessages, nonempty]

/-- In contrast to an omitted prevouts component, an enabled empty one commits
to the interpreted personalized hash of the empty preimage, not `zero`. -/
theorem enabled_empty_prevouts {hash : Interpretation} {view : Zcash.Transaction.V4.View}
    {context : Context} {prevouts sequences outputs joins spends saplingOutputs : Digest}
    (enabled : anyoneCanPay context.rawHashType = false) (empty : view.inputs = [])
    (selected : ComponentSelection hash view context prevouts sequences outputs joins spends saplingOutputs) :
    prevouts = hash prevoutsPersonalization ByteArray.empty := by
  obtain ⟨bytes, source, digestEq⟩ :
      ∃ bytes, PrevoutsMessage view bytes ∧ prevouts = hash prevoutsPersonalization bytes := by
    simpa [enabled] using selected.1
  rw [digestEq, (prevoutsMessage_eq_iff view bytes).mp source]
  simp [prevoutsMessage, empty]

/-- NONE requires no equality at all between the two transparent output
vectors, because neither source relation selects an output. -/
theorem none_outputs_irrelevant {left right : Zcash.Transaction.V4.View} {context : Context}
    (mode : isNone context.rawHashType = true) (bytes : ByteArray) :
    SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes := by
  simp [SelectedOutputMessage, mode]

/-- SINGLE requires equality only of the requested optional ordinal output,
including the case in which neither view has that output. -/
theorem single_nonselected_outputs_irrelevant {left right : Zcash.Transaction.V4.View} {context : Context}
    {index : Nat} {script : ByteArray} {amount : Int}
    (notNone : isNone context.rawHashType = false) (single : isSingle context.rawHashType = true)
    (target : context.target = .transparent index script amount)
    (bytes : ByteArray)
    (selected : (match left.outputs[index]? with
      | none => False
      | some output => OutputBytes left output bytes) ↔
      (match right.outputs[index]? with
      | none => False
      | some output => OutputBytes right output bytes)) :
    SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes := by
  rw [SelectedOutputMessage, SelectedOutputMessage]
  simp only [notNone, Bool.false_eq_true, ite_false, single, ite_true, target]
  cases l : left.outputs[index]? <;> cases r : right.outputs[index]? <;>
    simp only [l, r] at selected ⊢ <;> assumption

/-- Build the selected-field relation from concrete component preimages and
the retained final fields.  This deliberately says nothing about excluded
script, Spend authorization, JoinSplit authorization, or binding-signature
bytes; source witnesses establish only the component relations they need. -/
theorem committedFieldsAgree_of_component_bytes
    {left right : Zcash.Transaction.V4.View} {context : Context}
    (leftWire : Zcash.Transaction.V4.ViewWireSpec left.cursor left left.next)
    (rightWire : Zcash.Transaction.V4.ViewWireSpec right.cursor right right.next)
    (header : left.version.original = right.version.original)
    (group : left.groupId = right.groupId)
    (lock : left.lockTime = right.lockTime)
    (expiry : left.expiryHeight = right.expiryHeight)
    (balance : left.saplingBalance = right.saplingBalance)
    (input : SelectedInputFieldsAgree left right context)
    (prevouts : prevoutsMessage left = prevoutsMessage right)
    (sequence : sequenceMessage left = sequenceMessage right)
    (outputs : selectedOutputMessage left context = selectedOutputMessage right context)
    (joinSplitPresence : left.joinSplits.isEmpty = right.joinSplits.isEmpty)
    (joinSplits : joinSplitsMessage left = joinSplitsMessage right)
    (spendPresence : left.spends.isEmpty = right.spends.isEmpty)
    (spends : saplingSpendsMessage left = saplingSpendsMessage right)
    (saplingOutputPresence : left.saplingOutputs.isEmpty = right.saplingOutputs.isEmpty)
    (saplingOutputs : saplingOutputsMessage left = saplingOutputsMessage right) :
    CommittedFieldsAgree left right context := by
  refine ⟨header, group, lock, expiry, balance, input, ?_, ?_, ?_, joinSplitPresence, ?_,
    spendPresence, ?_, saplingOutputPresence, ?_⟩
  · intro _ bytes
    rw [prevoutsMessage_eq_iff left bytes, prevoutsMessage_eq_iff right bytes, prevouts]
  · intro _ bytes
    rw [sequenceMessage_eq_iff left bytes, sequenceMessage_eq_iff right bytes, sequence]
  · intro bytes
    rw [← selectedOutputMessage_iff leftWire context bytes,
      ← selectedOutputMessage_iff rightWire context bytes, outputs]
  · intro bytes
    cases leftEmpty : left.joinSplits with
    | nil =>
      have rightIsEmpty : right.joinSplits.isEmpty = true := by
        calc
          right.joinSplits.isEmpty = left.joinSplits.isEmpty := joinSplitPresence.symm
          _ = true := by simp [leftEmpty]
      have rightEmpty : right.joinSplits = [] := by
        cases rightJoins : right.joinSplits with
        | nil => rfl
        | cons head tail => simp [rightJoins] at rightIsEmpty
      have leftNoAuthorization : left.authorization = none := by
        cases leftAuthorization : left.authorization with
        | none => rfl
        | some authorization =>
          have present : left.authorization.isSome = true := by simp [leftAuthorization]
          have nonempty := leftWire.authorization_iff_nonempty.mp present
          exact (nonempty leftEmpty).elim
      have rightNoAuthorization : right.authorization = none := by
        cases rightAuthorization : right.authorization with
        | none => rfl
        | some authorization =>
          have present : right.authorization.isSome = true := by simp [rightAuthorization]
          have nonempty := rightWire.authorization_iff_nonempty.mp present
          exact (nonempty rightEmpty).elim
      simp [JoinSplitsMessage, leftEmpty, rightEmpty, leftNoAuthorization, rightNoAuthorization]
    | cons joinSplit tail =>
      have leftNonempty : left.joinSplits ≠ [] := by simp [leftEmpty]
      have leftIsNonempty : left.joinSplits.isEmpty = false := by simp [leftEmpty]
      have rightIsNonempty : right.joinSplits.isEmpty = false := by
        calc
          right.joinSplits.isEmpty = left.joinSplits.isEmpty := joinSplitPresence.symm
          _ = false := leftIsNonempty
      have rightNonempty : right.joinSplits ≠ [] := by
        intro rightEmpty
        have rightIsEmpty : right.joinSplits.isEmpty = true := by simp [rightEmpty]
        simp [rightIsEmpty] at rightIsNonempty
      have leftPresent : left.authorization.isSome = true :=
        leftWire.authorization_iff_nonempty.mpr leftNonempty
      have rightPresent : right.authorization.isSome = true :=
        rightWire.authorization_iff_nonempty.mpr rightNonempty
      cases leftAuthorization : left.authorization with
      | none => simp [leftAuthorization] at leftPresent
      | some leftAuthorization =>
        cases rightAuthorization : right.authorization with
        | none => simp [rightAuthorization] at rightPresent
        | some rightAuthorization =>
          rw [joinSplitsMessage_eq_iff leftAuthorization,
            joinSplitsMessage_eq_iff rightAuthorization, joinSplits]
  · intro bytes
    rw [saplingSpendsMessage_eq_iff left bytes, saplingSpendsMessage_eq_iff right bytes, spends]
  · intro bytes
    rw [saplingOutputsMessage_eq_iff left bytes, saplingOutputsMessage_eq_iff right bytes,
      saplingOutputs]

theorem CommittedFieldsAgree.componentSelection_iff {hash : Interpretation}
    {left right : Zcash.Transaction.V4.View} {context : Context}
    {prevouts sequences outputs joins spends saplingOutputs : Digest}
    (same : CommittedFieldsAgree left right context) :
    ComponentSelection hash left context prevouts sequences outputs joins spends saplingOutputs ↔
      ComponentSelection hash right context prevouts sequences outputs joins spends saplingOutputs := by
  have prev := same.prevouts
  have seq := same.sequence
  cases acp : anyoneCanPay context.rawHashType <;>
    cases blocked : (anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType) <;>
    simp_all only [ComponentSelection, Bool.false_eq_true, ite_false, ite_true,
      same.outputs, same.joinSplitPresence, same.joinSplits, same.spendPresence, same.spends,
      same.saplingOutputPresence, same.saplingOutputs]

private theorem CommittedFieldsAgree.finalMessage_eq {left right : Zcash.Transaction.V4.View}
    {context : Context} (same : CommittedFieldsAgree left right context)
    (prevouts sequences outputs joins spends saplingOutputs : Digest) :
    finalMessage left context prevouts sequences outputs joins spends saplingOutputs =
      finalMessage right context prevouts sequences outputs joins spends saplingOutputs := by
  have stable : finalPrefix left context prevouts sequences outputs joins spends saplingOutputs =
      finalPrefix right context prevouts sequences outputs joins spends saplingOutputs := by
    simp only [finalPrefix, same.header, same.group, same.lock, same.expiry, same.balance]
  cases target : context.target with
  | noTransparentInput => simp only [finalMessage, target, stable]
  | transparent index script amount =>
    have chosen := same.input
    simp only [SelectedInputFieldsAgree, target] at chosen
    cases l : left.inputs[index]? <;> cases r : right.inputs[index]? <;>
      simp_all only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
    all_goals simp_all only [finalMessage]

/-- Changing scriptSig, JoinSplit, Spend or binding signatures preserves ZIP
243 when the selected original fields stay equal. The views may have
different offsets, and the proof does not assume collision resistance. -/
theorem excluded_signatures_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V4.View} {context : Context} {digest : Digest}
    (leftWire : Zcash.Transaction.V4.ViewWireSpec left.cursor left left.next)
    (rightWire : Zcash.Transaction.V4.ViewWireSpec right.cursor right right.next)
    (leftValid : ContextValid left context) (rightValid : ContextValid right context)
    (same : CommittedFieldsAgree left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest := by
  have final (prevouts sequences outputs joins spends saplingOutputs : Digest) (message : ByteArray) :
      FinalMessage left context prevouts sequences outputs joins spends saplingOutputs message ↔
        FinalMessage right context prevouts sequences outputs joins spends saplingOutputs message := by
    rw [← finalMessage_iff leftWire leftValid, ← finalMessage_iff rightWire rightValid,
      same.finalMessage_eq]
  simp only [DigestSpec, leftWire, rightWire, leftValid, rightValid, true_and,
    same.componentSelection_iff, final]

open Zcash.Encoding.Fields (Cursor I64InRange maxCompactSize64 appendBytes)
open Zcash.Pools.Sapling.WireV4

private def bindingEditOutput : Output.Value :=
  ⟨0xb1, 0xb2, 0xb3, ⟨Array.replicate 580 0x11⟩, ⟨Array.replicate 80 0x22⟩,
    ⟨Array.replicate 192 0x33⟩⟩

private def bindingEditSignature (tag : UInt8) : ByteArray :=
  ⟨Array.replicate 64 tag⟩

private def bindingEditValue (signature : Option ByteArray) : Zcash.Transaction.V4.Value :=
  ⟨⟨0x80000004⟩, 0x892f2085, [], [], 0x1234, 0x5678, 0, [],
    [bindingEditOutput], [], none, signature⟩

private def bindingEditPrefix : ByteArray :=
  Zcash.Transaction.V4.append ByteArray.empty (bindingEditValue none)

private def bindingEditBytes (tag : UInt8) : ByteArray :=
  bindingEditPrefix ++ bindingEditSignature tag

private def bindingEditCursor (tag : UInt8) : Cursor :=
  ⟨bindingEditBytes tag, 0, (bindingEditBytes tag).size⟩

private def bindingEditContext : Context :=
  ⟨0x76b809bb, 1, .noTransparentInput⟩

private theorem bindingEditEncoding (tag : UInt8) :
    Zcash.Transaction.V4.encode (bindingEditValue (some (bindingEditSignature tag))) =
      some (bindingEditBytes tag) := by
  refine (Zcash.Transaction.V4.encode_eq_some_iff _ _).mpr ⟨?_, ?_⟩
  · have outputValid : bindingEditOutput.WellFormed := by
      change (Array.replicate 580 (0x11 : UInt8)).size = 580 ∧
        (Array.replicate 80 (0x22 : UInt8)).size = 80 ∧ (Array.replicate 192 (0x33 : UInt8)).size = 192
      simp
    have signatureWidth : (bindingEditSignature tag).size = 64 := by
      change (Array.replicate 64 tag).size = 64
      simp
    simp [Zcash.Transaction.V4.Value.WellFormed, bindingEditValue, outputValid, signatureWidth,
      I64InRange, maxCompactSize64, Zcash.Transaction.JoinSplitAuthorization.AuthorizationWellFormed,
      Zcash.Transaction.V4.BindingWellFormed] <;> decide
  · simp only [bindingEditBytes, bindingEditPrefix, bindingEditValue, Zcash.Transaction.V4.append,
      Zcash.Transaction.V4.appendBinding, appendBytes, ByteArray.fastAppend_eq]

/-- Two complete output-only wires leave every byte before the binding
signature intact, change the signature, and decode to the corresponding values. -/
theorem outputOnly_binding_edit_decodes :
    (bindingEditBytes 0xe1).extract 0 bindingEditPrefix.size =
      (bindingEditBytes 0xe2).extract 0 bindingEditPrefix.size ∧
    (bindingEditBytes 0xe1).extract bindingEditPrefix.size (bindingEditBytes 0xe1).size ≠
      (bindingEditBytes 0xe2).extract bindingEditPrefix.size (bindingEditBytes 0xe2).size ∧
    ∃ (left right : Zcash.Transaction.V4.View),
      Zcash.Transaction.V4.decodeExact (bindingEditCursor 0xe1) = .ok left ∧
      Zcash.Transaction.V4.decodeExact (bindingEditCursor 0xe2) = .ok right ∧
      left.materialize = bindingEditValue (some (bindingEditSignature 0xe1)) ∧
      right.materialize = bindingEditValue (some (bindingEditSignature 0xe2)) := by
  have keptPrefix (tag : UInt8) : (bindingEditBytes tag).extract 0 bindingEditPrefix.size =
      bindingEditPrefix := ByteArray.extract_append_eq_left rfl
  have tail (tag : UInt8) : (bindingEditBytes tag).extract bindingEditPrefix.size
      (bindingEditBytes tag).size = bindingEditSignature tag := by
    simp only [bindingEditBytes, ByteArray.size_append]
    exact ByteArray.extract_append_eq_right rfl rfl
  refine ⟨(keptPrefix _).trans (keptPrefix _).symm, ?_, ?_⟩
  · rw [tail, tail]
    decide
  · obtain ⟨left, decodedLeft, materializedLeft⟩ :=
      Zcash.Transaction.V4.decodeExact_of_encode _ _ (bindingEditEncoding 0xe1)
    obtain ⟨right, decodedRight, materializedRight⟩ :=
      Zcash.Transaction.V4.decodeExact_of_encode _ _ (bindingEditEncoding 0xe2)
    exact ⟨left, right, decodedLeft, decodedRight, materializedLeft, materializedRight⟩

private theorem bindingEditWire {tag : UInt8} {view : Zcash.Transaction.V4.View}
    (decoded : Zcash.Transaction.V4.decodeExact (bindingEditCursor tag) = .ok view) :
    Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next := by
  have source := (Zcash.Transaction.V4.decodeExact_view_iff _ _).mp decoded
  rw [source.1, source.next_eq]
  exact source

private theorem bindingEditOutputMessage {view : Zcash.Transaction.V4.View}
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (mapped : view.saplingOutputs.map (Output.View.materialize view.bytes) = [bindingEditOutput]) :
    view.saplingOutputs.isEmpty = false ∧
      saplingOutputsMessage view = Output.append ByteArray.empty bindingEditOutput := by
  cases outputs : view.saplingOutputs with
  | nil => simp [outputs] at mapped
  | cons output rest =>
    have shape : Output.View.materialize view.bytes output = bindingEditOutput ∧ rest = [] := by
      simpa only [outputs, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] using mapped
    obtain ⟨materialized, rfl⟩ := shape
    have selected : view.saplingOutputs[0]? = some output := by simp [outputs]
    obtain ⟨_, _, _, _, _, _, _, _, entry, _, _, _, _, _, _, _, _, _, original⟩ :=
      source.saplingOutput_original_at selected
    change view.cursor.bytes.extract _ _ =
      Output.append ByteArray.empty (Output.View.materialize view.bytes output) at original
    rw [materialized] at original
    have bytes : view.bytes.extract output.span.start output.span.stop =
        Output.append ByteArray.empty bindingEditOutput := by
      simpa only [Zcash.Transaction.V4.View.bytes, entry.1, entry.2.1] using original
    simp [saplingOutputsMessage, outputs, ByteArray.fastAppend_eq, bytes]

/-- Both exact decodes of the output-only binding-signature edit compute the
same successful ZIP 243 result for any shared primitive interpretation. -/
theorem outputOnly_binding_edit_digest_eq (hash : Interpretation) :
    ∃ (left right : Zcash.Transaction.V4.View) (result : Digest),
      Zcash.Transaction.V4.decodeExact (bindingEditCursor 0xe1) = .ok left ∧
      Zcash.Transaction.V4.decodeExact (bindingEditCursor 0xe2) = .ok right ∧
      digest hash left bindingEditContext = .ok result ∧ digest hash right bindingEditContext = .ok result := by
  obtain ⟨_, _, left, right, leftDecoded, rightDecoded, leftValue, rightValue⟩ :=
    outputOnly_binding_edit_decodes
  have leftWire := bindingEditWire leftDecoded
  have rightWire := bindingEditWire rightDecoded
  simp only [Zcash.Transaction.V4.View.materialize, bindingEditValue, Zcash.Transaction.V4.Value.mk.injEq,
    List.map_eq_nil_iff, Option.map_eq_none_iff] at leftValue rightValue
  obtain ⟨lv, lg, li, lo, ll, le, lb, ls, lso, lj, la, _⟩ := leftValue
  obtain ⟨rv, rg, ri, ro, rl, re, rb, rs, rso, rj, ra, _⟩ := rightValue
  obtain ⟨leftPresent, leftOutputMessage⟩ := bindingEditOutputMessage leftWire lso
  obtain ⟨rightPresent, rightOutputMessage⟩ := bindingEditOutputMessage rightWire rso
  have same := committedFieldsAgree_of_component_bytes (context := bindingEditContext) leftWire rightWire
    (congrArg (·.original) (lv.trans rv.symm)) (lg.trans rg.symm)
    (ll.trans rl.symm) (le.trans re.symm) (lb.trans rb.symm)
    (by simp [SelectedInputFieldsAgree, bindingEditContext])
    (by simp [prevoutsMessage, li, ri]) (by simp [sequenceMessage, li, ri])
    (by simp [selectedOutputMessage, outputsMessage, bindingEditContext, isNone, isSingle, lo, ro])
    (by simp [lj, rj]) (by simp [joinSplitsMessage, lj, rj, la, ra])
    (by simp [ls, rs]) (by simp [saplingSpendsMessage, ls, rs])
    (leftPresent.trans rightPresent.symm) (leftOutputMessage.trans rightOutputMessage.symm)
  have valid (view : Zcash.Transaction.V4.View) (noJoins : view.joinSplits = []) :
      ContextValid view bindingEditContext := by simp [ContextValid, bindingEditContext, noJoins]
  obtain ⟨planned, plannedOk⟩ := (plan_context_iff _ _).mpr (valid left lj)
  obtain ⟨message, finalMessage⟩ := plan_finalMessage hash plannedOk
  let result := hash planned.finalPerson message
  have leftResult : digest hash left bindingEditContext = .ok result := by
    unfold digest
    rw [plannedOk]
    change (match planned.finalMessage
        (planned.componentMessages.map fun component => hash component.2.1 component.2.2) with
      | none => Except.error Zcash.Transaction.SignatureDigest.V4.Error.missingAuthorization
      | some computed => Except.ok (hash planned.finalPerson computed)) = Except.ok result
    rw [finalMessage]
  have rightResult : digest hash right bindingEditContext = .ok result :=
    (digest_iff hash _ _ rightWire result).mpr
      ((excluded_signatures_irrelevant leftWire rightWire (valid left lj) (valid right rj) same).mp
        ((digest_iff hash _ _ leftWire result).mp leftResult))
  exact ⟨left, right, result, leftDecoded, rightDecoded, leftResult, rightResult⟩

end Zcash.Transaction.SignatureDigest.V4
