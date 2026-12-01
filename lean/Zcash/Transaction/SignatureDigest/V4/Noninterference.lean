import Zcash.Transaction.SignatureDigest.V4.Proofs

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

/-- A nonempty Spend vector selects exactly its sole ordered Spend request,
regardless of ANYONECANPAY, NONE, or SINGLE. -/
theorem componentMessages_saplingSpends {view : Zcash.Transaction.V4.View} {context : Context}
    (nonempty : view.spends.isEmpty = false) :
    (.saplingSpends, saplingSpendsPersonalization, saplingSpendsMessage view) ∈
      componentMessages view context := by
  simp [componentMessages, nonempty]

/-- A nonempty Sapling Output vector selects exactly its sole ordered Output
request, independently of all transparent mode bits. -/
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

/-- Only the retained outpoint and sequence of the selected transparent input.
An omitted target has no such fields. -/
def SelectedInputFieldsAgree (left right : Zcash.Transaction.V4.View) (context : Context) : Prop :=
  match context.target with
  | .noTransparentInput => True
  | .transparent index _ _ =>
    (left.inputs[index]?.map fun input => (input.previousOutput, input.sequence)) =
      (right.inputs[index]?.map fun input => (input.previousOutput, input.sequence))

/-- Equality of exactly the selected source fields; not equality of views,
their backing storage, or any result of cryptography. Each shielded relation
compares its committed payload only, not its associated signature. -/
structure CommittedFieldsAgree (left right : Zcash.Transaction.V4.View) (context : Context) : Prop where
  header : left.version.original = right.version.original
  group : left.groupId = right.groupId
  lock : left.lockTime = right.lockTime
  expiry : left.expiryHeight = right.expiryHeight
  balance : left.saplingBalance = right.saplingBalance
  input : SelectedInputFieldsAgree left right context
  prevouts : anyoneCanPay context.rawHashType = false →
    ∀ bytes, PrevoutsMessage left bytes ↔ PrevoutsMessage right bytes
  sequence : (anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType) = false →
    ∀ bytes, SequenceMessage left bytes ↔ SequenceMessage right bytes
  outputs : ∀ bytes, SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes
  joinSplitPresence : left.joinSplits.isEmpty = right.joinSplits.isEmpty
  joinSplits : ∀ bytes, JoinSplitsMessage left bytes ↔ JoinSplitsMessage right bytes
  spendPresence : left.spends.isEmpty = right.spends.isEmpty
  spends : ∀ bytes, SaplingSpendsMessage left bytes ↔ SaplingSpendsMessage right bytes
  saplingOutputPresence : left.saplingOutputs.isEmpty = right.saplingOutputs.isEmpty
  saplingOutputs : ∀ bytes, SaplingOutputsMessage left bytes ↔ SaplingOutputsMessage right bytes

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

end Zcash.Transaction.SignatureDigest.V4
