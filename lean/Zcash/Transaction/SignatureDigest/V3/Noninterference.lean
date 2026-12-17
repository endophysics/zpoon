module

public import Zcash.Transaction.SignatureDigest.V3.SourceBytes
public import Zcash.Transaction.SignatureDigest.V3.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256

/-- The four final-message transaction scalars, before any policy
interpretation. -/
def ScalarFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  left.version.original = right.version.original ∧
  left.groupId = right.groupId ∧
  left.lockTime = right.lockTime ∧
  left.expiryHeight = right.expiryHeight

/-- Equality of ordered source-field witnesses for all transparent outpoints. -/
def OutPointFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  ∀ fields, OutPointFields left.inputs fields ↔ OutPointFields right.inputs fields

/-- Equality of ordered source-field witnesses for all transparent sequences. -/
def SequenceFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  ∀ fields, SequenceFields left.inputs fields ↔ SequenceFields right.inputs fields

/-- Equality of complete output source fields in their original order. -/
def OutputFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  ∀ fields, OutputFields left left.outputs fields ↔ OutputFields right right.outputs fields

/-- Equality of complete BCTV14 description source fields in their original
order.  The transaction-level JoinSplit signature is absent. -/
def JoinSplitFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  ∀ fields, JoinSplitFields left left.joinSplits fields ↔
    JoinSplitFields right right.joinSplits fields

/-- The only JoinSplit authorization field selected by ZIP 143. -/
def joinSplitPublicKey (view : Zcash.Transaction.V3.View) : Option ByteArray :=
  view.authorization.map fun authorization => authorization.publicKey.extract view.bytes

/-- Stable fields selected in every hash mode.  The `JoinSplitFields` relation
includes every BCTV14 proof/body byte; `joinSplitPublicKey` excludes the
adjacent 64-byte JoinSplit signature. -/
def StableFieldsEqual (left right : Zcash.Transaction.V3.View) : Prop :=
  ScalarFieldsEqual left right ∧
  JoinSplitFieldsEqual left right ∧
  joinSplitPublicKey left = joinSplitPublicKey right ∧
  left.joinSplits.isEmpty = right.joinSplits.isEmpty

/-- Equality of the selected transparent input at one ordinal occurrence.  It
mentions only the outpoint and sequence, never the input script or its span. -/
def SelectedInputEqual (left right : Zcash.Transaction.V3.View) (index : Nat) : Prop :=
  left.inputs[index]?.map (fun input => (input.previousOutput, input.sequence)) =
    right.inputs[index]?.map (fun input => (input.previousOutput, input.sequence))

/-- A context chooses no input fields for the raw no-transparent-input target. -/
def ContextSelectedInputEqual (left right : Zcash.Transaction.V3.View)
    (context : Context) : Prop :=
  match context.target with
  | .noTransparentInput => True
  | .transparent index _ _ => SelectedInputEqual left right index

/-- Direct declarative bytes of the output at an ordinal occurrence, preserving
both a missing SINGLE output and a present complete output. -/
def OptionalOutputBytes (view : Zcash.Transaction.V3.View) (index : Nat)
    (bytes : ByteArray) : Prop :=
  match view.outputs[index]? with
  | none => False
  | some output => OutputBytes view output bytes

/-- Equality of precisely the ordinal output that SINGLE can select. -/
def OptionalOutputBytesEqual (left right : Zcash.Transaction.V3.View)
    (index : Nat) : Prop :=
  ∀ bytes, OptionalOutputBytes left index bytes ↔ OptionalOutputBytes right index bytes

/-- Output equality required by the current raw context.  NONE requests no
output equality, SINGLE requests only its optional ordinal output, and ALL-like
requires the complete ordered output field relation. -/
def ContextOutputsEqual (left right : Zcash.Transaction.V3.View)
    (context : Context) : Prop :=
  if isNone context.rawHashType then True
  else if isSingle context.rawHashType then
    match context.target with
    | .noTransparentInput => True
    | .transparent index _ _ => OptionalOutputBytesEqual left right index
  else OutputFieldsEqual left right

/-- Exactly the source fields relevant in the current mode.  ANYONECANPAY
requires neither aggregate input relation; NONE/SINGLE require no aggregate
sequence relation; and NONE requires no output relation. -/
def RelevantFieldsEqual (left right : Zcash.Transaction.V3.View)
    (context : Context) : Prop :=
  StableFieldsEqual left right ∧
  (if anyoneCanPay context.rawHashType then True else OutPointFieldsEqual left right) ∧
  (if anyoneCanPay context.rawHashType || isNone context.rawHashType ||
      isSingle context.rawHashType then True else SequenceFieldsEqual left right) ∧
  ContextOutputsEqual left right context ∧
  ContextSelectedInputEqual left right context

/-- Context representability is separate from original-byte representation. -/
def ContextValidityEqual (left right : Zcash.Transaction.V3.View)
    (context : Context) : Prop :=
  ContextValid left context ↔ ContextValid right context

private theorem prevoutsMessage_iff {left right : Zcash.Transaction.V3.View}
    (same : OutPointFieldsEqual left right) (bytes : ByteArray) :
    PrevoutsMessage left bytes ↔ PrevoutsMessage right bytes := by
  constructor
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mp source, joined⟩
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mpr source, joined⟩

private theorem sequenceMessage_iff {left right : Zcash.Transaction.V3.View}
    (same : SequenceFieldsEqual left right) (bytes : ByteArray) :
    SequenceMessage left bytes ↔ SequenceMessage right bytes := by
  constructor
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mp source, joined⟩
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mpr source, joined⟩

private theorem outputsMessage_iff {left right : Zcash.Transaction.V3.View}
    (same : OutputFieldsEqual left right) (bytes : ByteArray) :
    OutputsMessage left bytes ↔ OutputsMessage right bytes := by
  constructor
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mp source, joined⟩
  · rintro ⟨fields, source, joined⟩
    exact ⟨fields, (same fields).mpr source, joined⟩

private theorem joinSplitsMessage_forward {left right : Zcash.Transaction.V3.View}
    (fieldsEqual : JoinSplitFieldsEqual left right)
    (keyEqual : joinSplitPublicKey left = joinSplitPublicKey right)
    {bytes : ByteArray} : JoinSplitsMessage left bytes → JoinSplitsMessage right bytes := by
  rintro ⟨descriptions, publicKey, descriptionsSource, authorization, joined⟩
  refine ⟨descriptions, publicKey, (fieldsEqual descriptions).mp descriptionsSource, ?_, joined⟩
  cases leftAuthorization : left.authorization with
  | none => simp [leftAuthorization] at authorization
  | some leftAuthorization =>
      cases rightAuthorization : right.authorization with
      | none => simp [joinSplitPublicKey, leftAuthorization, rightAuthorization] at keyEqual
      | some rightAuthorization =>
          simp [leftAuthorization] at authorization
          simp [joinSplitPublicKey, leftAuthorization, rightAuthorization] at keyEqual
          simpa [rightAuthorization] using authorization.trans keyEqual

private theorem joinSplitsMessage_iff {left right : Zcash.Transaction.V3.View}
    (fieldsEqual : JoinSplitFieldsEqual left right)
    (keyEqual : joinSplitPublicKey left = joinSplitPublicKey right)
    (bytes : ByteArray) : JoinSplitsMessage left bytes ↔ JoinSplitsMessage right bytes := by
  constructor
  · exact joinSplitsMessage_forward fieldsEqual keyEqual
  · exact joinSplitsMessage_forward (fun fields => (fieldsEqual fields).symm) keyEqual.symm

private theorem optionalOutputBytes_iff {left right : Zcash.Transaction.V3.View}
    {context : Context} (same : ContextOutputsEqual left right context)
    (notNone : isNone context.rawHashType = false)
    (single : isSingle context.rawHashType = true) (bytes : ByteArray) :
    SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes := by
  have notNoneTrue : ¬ isNone context.rawHashType = true := by
    intro isTrue
    rw [notNone] at isTrue
    contradiction
  cases target : context.target with
  | noTransparentInput =>
      simp [SelectedOutputMessage, notNoneTrue, single, target]
  | transparent index scriptCode amount =>
      have optional : OptionalOutputBytesEqual left right index := by
        simpa [ContextOutputsEqual, notNoneTrue, single, target] using same
      rw [SelectedOutputMessage, SelectedOutputMessage]
      simp only [notNoneTrue, ↓reduceIte, single, ↓reduceIte, target]
      exact optional bytes

private theorem selectedOutputMessage_iff {left right : Zcash.Transaction.V3.View}
    {context : Context} (same : ContextOutputsEqual left right context) (bytes : ByteArray) :
    SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes := by
  cases noneMode : isNone context.rawHashType with
  | true => simp [SelectedOutputMessage, noneMode]
  | false =>
      cases singleMode : isSingle context.rawHashType with
      | true => exact optionalOutputBytes_iff same noneMode singleMode bytes
      | false =>
          have allOutputs : OutputFieldsEqual left right := by
            simpa [ContextOutputsEqual, noneMode, singleMode] using same
          simpa [SelectedOutputMessage, noneMode, singleMode] using
            outputsMessage_iff allOutputs bytes

/-- NONE has no selected output message, regardless of the vector's complete
source fields. -/
theorem none_has_no_selected_output {view : Zcash.Transaction.V3.View} {context : Context}
    {bytes : ByteArray} (noneMode : isNone context.rawHashType = true) :
    ¬ SelectedOutputMessage view context bytes := by
  simp [SelectedOutputMessage, noneMode]

/-- ANYONECANPAY selects a literal zero previous-output digest. -/
theorem componentSelection_prevouts_zero_of_anyoneCanPay {hash : Interpretation}
    {view : Zcash.Transaction.V3.View} {context : Context}
    {prevouts sequences outputs joinSplits : Digest}
    (anyoneCanPayMode : anyoneCanPay context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits) :
    prevouts = zero := by
  simpa [ComponentSelection, anyoneCanPayMode] using selected.1

/-- NONE and SINGLE select a literal zero aggregate-sequence digest; a selected
transparent input's sequence remains a separate final-message field. -/
theorem componentSelection_sequences_zero_of_none_or_single {hash : Interpretation}
    {view : Zcash.Transaction.V3.View} {context : Context}
    {prevouts sequences outputs joinSplits : Digest}
    (mode : isNone context.rawHashType = true ∨ isSingle context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits) :
    sequences = zero := by
  rcases mode with noneMode | singleMode
  · simpa [ComponentSelection, noneMode] using selected.2.1
  · simpa [ComponentSelection, singleMode] using selected.2.1

/-- NONE selects a literal zero output digest, even for a nonempty output vector. -/
theorem componentSelection_outputs_zero_of_none {hash : Interpretation}
    {view : Zcash.Transaction.V3.View} {context : Context}
    {prevouts sequences outputs joinSplits : Digest}
    (noneMode : isNone context.rawHashType = true)
    (selected : ComponentSelection hash view context prevouts sequences outputs joinSplits) :
    outputs = zero := by
  rcases selected.2.2.1 with included | omitted
  · obtain ⟨bytes, message, value⟩ := included
    exact False.elim (none_has_no_selected_output noneMode message)
  · exact omitted.2

/-- Relevant field equality transports every component relation, selecting only
the aggregate fields enabled by the raw mode. -/
theorem componentSelection_iff {hash : Interpretation} {left right : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Digest}
    (same : RelevantFieldsEqual left right context) :
    ComponentSelection hash left context prevouts sequences outputs joinSplits ↔
      ComponentSelection hash right context prevouts sequences outputs joinSplits := by
  rcases same with ⟨stable, outpoints, sequences, outputs, selectedInput⟩
  rcases stable with ⟨scalars, joinFields, joinKey, emptyJoins⟩
  unfold ComponentSelection
  have joins : ∀ bytes, JoinSplitsMessage left bytes ↔ JoinSplitsMessage right bytes :=
    joinSplitsMessage_iff joinFields joinKey
  cases anyoneCanPayMode : anyoneCanPay context.rawHashType with
  | true =>
      simp [selectedOutputMessage_iff outputs, joins, emptyJoins]
  | false =>
      have allOutpoints : OutPointFieldsEqual left right := by
        simpa [RelevantFieldsEqual, anyoneCanPayMode] using outpoints
      cases noneMode : isNone context.rawHashType with
      | true =>
          simp [prevoutsMessage_iff allOutpoints,
            selectedOutputMessage_iff outputs, joins, emptyJoins]
      | false =>
          cases singleMode : isSingle context.rawHashType with
          | true =>
              simp [prevoutsMessage_iff allOutpoints,
                selectedOutputMessage_iff outputs, joins, emptyJoins]
          | false =>
              have allSequences : SequenceFieldsEqual left right := by
                simpa [anyoneCanPayMode, noneMode, singleMode] using sequences
              simp [prevoutsMessage_iff allOutpoints,
                sequenceMessage_iff allSequences, selectedOutputMessage_iff outputs, joins, emptyJoins]

/-- Field-level final-preimage correspondence.  This is stated separately from
component selection so a transparent target can preserve only its ordinal
outpoint/sequence pair, not every input script or sequence. -/
def FinalFieldsEqual (left right : Zcash.Transaction.V3.View) (context : Context) : Prop :=
  ScalarFieldsEqual left right ∧ ContextSelectedInputEqual left right context

/-- The final-message fields are already included in the mode-selected field
relation: stable scalars plus the optional selected input pair. -/
theorem RelevantFieldsEqual.finalFields {left right : Zcash.Transaction.V3.View}
    {context : Context} (same : RelevantFieldsEqual left right context) :
    FinalFieldsEqual left right context :=
  ⟨same.1.1, same.2.2.2.2⟩

private theorem finalMessage_forward {left right : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Digest} {bytes : ByteArray}
    (same : FinalFieldsEqual left right context) :
    FinalMessage left context prevouts sequences outputs joinSplits bytes →
      FinalMessage right context prevouts sequences outputs joinSplits bytes := by
  rcases same.1 with ⟨versionEqual, groupEqual, lockEqual, expiryEqual⟩
  cases target : context.target with
  | noTransparentInput =>
      rintro ⟨header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, lock, expiry,
        rawHashType, suffix, headerSource, groupSource, previousSource, sequencesSource,
        outputsSource, joinSplitsSource, lockSource, expirySource, rawHashTypeSource,
        suffixSource, joined⟩
      refine ⟨header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, lock, expiry,
        rawHashType, suffix, ?_, ?_, previousSource, sequencesSource, outputsSource,
        joinSplitsSource, ?_, ?_, rawHashTypeSource, ?_, joined⟩
      · simpa [versionEqual] using headerSource
      · simpa [groupEqual] using groupSource
      · simpa [lockEqual] using lockSource
      · simpa [expiryEqual] using expirySource
      · simpa [target] using suffixSource
  | transparent index scriptCode amount =>
      rintro ⟨header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, lock, expiry,
        rawHashType, suffix, headerSource, groupSource, previousSource, sequencesSource,
        outputsSource, joinSplitsSource, lockSource, expirySource, rawHashTypeSource,
        suffixSource, joined⟩
      have selected : SelectedInputEqual left right index := by
        simpa [ContextSelectedInputEqual, target] using same.2
      cases leftAt : left.inputs[index]? with
      | none => simp [target, leftAt] at suffixSource
      | some input =>
          cases rightAt : right.inputs[index]? with
          | none => simp [SelectedInputEqual, leftAt, rightAt] at selected
          | some rightInput =>
              have inputFields :
                  (input.previousOutput, input.sequence) =
                    (rightInput.previousOutput, rightInput.sequence) := by
                simpa [SelectedInputEqual, leftAt, rightAt] using selected
              have outpointEqual : input.previousOutput = rightInput.previousOutput :=
                congrArg Prod.fst inputFields
              have sequenceEqual : input.sequence = rightInput.sequence :=
                congrArg Prod.snd inputFields
              rw [target] at suffixSource
              dsimp at suffixSource
              rw [leftAt] at suffixSource
              rcases suffixSource with ⟨outpoint, scriptLength, spentAmount, sequence,
                outpointSource, scriptLengthSource, spentAmountSource, sequenceSource,
                suffixEqual⟩
              refine ⟨header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, lock,
                expiry, rawHashType, suffix, ?_, ?_, previousSource, sequencesSource,
                outputsSource, joinSplitsSource, ?_, ?_, rawHashTypeSource, ?_, joined⟩
              · simpa [versionEqual] using headerSource
              · simpa [groupEqual] using groupSource
              · simpa [lockEqual] using lockSource
              · simpa [expiryEqual] using expirySource
              rw [target]
              dsimp
              rw [rightAt]
              have outpointRight : OutPointBytes rightInput.previousOutput outpoint := by
                simpa [outpointEqual] using outpointSource
              have sequenceRight : UInt32Bytes rightInput.sequence sequence := by
                simpa [sequenceEqual] using sequenceSource
              exact ⟨outpoint, scriptLength, spentAmount, sequence, outpointRight,
                scriptLengthSource, spentAmountSource, sequenceRight, suffixEqual⟩

private theorem finalMessage_iff {left right : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Digest} {bytes : ByteArray}
    (same : FinalFieldsEqual left right context) :
    FinalMessage left context prevouts sequences outputs joinSplits bytes ↔
      FinalMessage right context prevouts sequences outputs joinSplits bytes := by
  constructor
  · exact finalMessage_forward same
  · apply finalMessage_forward
    refine ⟨?_, ?_⟩
    · rcases same.1 with ⟨version, group, lock, expiry⟩
      exact ⟨version.symm, group.symm, lock.symm, expiry.symm⟩
    · cases target : context.target with
      | noTransparentInput => simp [ContextSelectedInputEqual, target]
      | transparent index scriptCode amount =>
          have input : SelectedInputEqual left right index := by
            simpa [ContextSelectedInputEqual, target] using same.2
          unfold ContextSelectedInputEqual
          rw [target]
          exact input.symm

/-- Exact final preimages follow from raw scalar equality and selected ordinal
input equality; scripts of that input never enter the relation. -/
theorem finalPreimages_of_fields {left right : Zcash.Transaction.V3.View}
    {context : Context} (same : FinalFieldsEqual left right context) :
    ∀ prevouts sequences outputs joinSplits bytes,
      FinalMessage left context prevouts sequences outputs joinSplits bytes ↔
        FinalMessage right context prevouts sequences outputs joinSplits bytes :=
  fun _ _ _ _ _ => finalMessage_iff same

/-- Equality of exact mode-selected source fields transports the digest
relation without a collision assumption. -/
theorem digestSpec_fields_congr {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (components : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest := by
  have finals := finalPreimages_of_fields components.finalFields
  constructor
  · rintro ⟨_, leftValid, prevouts, sequences, outputs, joinSplits, finalPerson, message,
      selected, person, final, digestEq⟩
    exact ⟨rightSource, valid.mp leftValid, prevouts, sequences, outputs, joinSplits, finalPerson,
      message, (componentSelection_iff components).mp selected, person,
      (finals prevouts sequences outputs joinSplits message).mp final, digestEq⟩
  · rintro ⟨_, rightValid, prevouts, sequences, outputs, joinSplits, finalPerson, message,
      selected, person, final, digestEq⟩
    exact ⟨leftSource, valid.mpr rightValid, prevouts, sequences, outputs, joinSplits, finalPerson,
      message, (componentSelection_iff components).mpr selected, person,
      (finals prevouts sequences outputs joinSplits message).mpr final, digestEq⟩

/-- Input scriptSigs and the JoinSplit signature are excluded even when their
source coordinates differ: `RelevantFieldsEqual` compares only outpoints,
sequences, complete BCTV14 descriptions, and the JoinSplit public key. -/
theorem scriptSig_joinSplitSig_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

/-- NONE requests no output equality through `RelevantFieldsEqual`; output
selection is proved absent by `none_has_no_selected_output`. -/
theorem none_outputs_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (noneMode : isNone context.rawHashType = true)
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest := by
  have _ : ∀ bytes, ¬ SelectedOutputMessage left context bytes :=
    fun _ => none_has_no_selected_output noneMode
  exact digestSpec_fields_congr leftSource rightSource valid fields

/-- ANYONECANPAY requests no aggregate input-field equality; its selected input
outpoint/sequence is retained only through `ContextSelectedInputEqual`. -/
theorem anyoneCanPay_nonselected_inputs_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (_anyoneCanPayMode : anyoneCanPay context.rawHashType = true)
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

/-- NONE/SINGLE request no aggregate sequence-field equality; a transparent
target's own ordinal sequence remains selected by `ContextSelectedInputEqual`. -/
theorem disabled_sequence_nonselected_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (_mode : isNone context.rawHashType = true ∨ isSingle context.rawHashType = true)
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

/-- SINGLE preserves exactly its optional ordinal output relation and does not
request equality for nonselected outputs. -/
theorem single_nonselected_outputs_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (_notNone : isNone context.rawHashType = false)
    (_singleMode : isSingle context.rawHashType = true)
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

/-- No-input calculation imports neither script nor amount. -/
theorem noTransparentInput_context_irrelevant {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (_target : context.target = .noTransparentInput)
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

/-- Equality of all mode-selected source fields and the signing context implies
relation-level digest equality under the same interpretation. -/
theorem selected_fields_context_imply_digest {hash : Interpretation}
    {left right : Zcash.Transaction.V3.View} {context : Context} {digest : Digest}
    (leftSource : Zcash.Transaction.V3.ViewWireSpec left.cursor left left.next)
    (rightSource : Zcash.Transaction.V3.ViewWireSpec right.cursor right right.next)
    (valid : ContextValidityEqual left right context)
    (fields : RelevantFieldsEqual left right context) :
    DigestSpec hash left context digest ↔ DigestSpec hash right context digest :=
  digestSpec_fields_congr leftSource rightSource valid fields

end Zcash.Transaction.SignatureDigest.V3
