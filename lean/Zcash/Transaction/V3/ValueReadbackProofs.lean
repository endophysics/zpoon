module

public import Zcash.Pools.Sprout.Wire.ValueReadbackProofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
public import Zcash.Transaction.V3.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- Materializing all V3 source fields yields a representation-domain-valid
value, including the retained group and expiry scalars. -/
theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := version.1.1.bytes_eq
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
  have afterGroupBytes : afterGroup.bytes = cursor.bytes := groupLE.1.bytes_eq.trans afterVersionBytes
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans afterGroupBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨lockRaw, lockLE, lockEq⟩ := lock
  obtain ⟨expiryRaw, expiryLE, expiryEq⟩ := expiry
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterJoinsBytes : afterJoins.bytes = cursor.bytes :=
    (joins.advances Zcash.Pools.Sprout.Wire.elementMinimum).2.1.trans afterExpiryBytes
  have inputsMaterialized := Transparent.Wire.inputCounted_materialized inputs
  rw [afterGroupBytes] at inputsMaterialized
  have outputsMaterialized := Transparent.Wire.outputCounted_materialized outputs
  rw [afterInputsBytes] at outputsMaterialized
  have joinSplitsMaterialized :
      ∀ joinSplit,
        joinSplit ∈ view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes) →
          joinSplit.WellFormed := by
    intro joinSplit member
    rcases List.mem_map.mp member with ⟨sourceJoinSplit, sourceMember, materializedEq⟩
    rcases joins.member_range Zcash.Pools.Sprout.Wire.elementMinimum sourceMember with
      ⟨source, endpoint, sourceSpec, sourceBytes, sourceLimit, sourcePosition, endpointPosition⟩
    have sourceWellFormed := sourceSpec.materialize_wellFormed
    rw [sourceBytes, afterExpiryBytes] at sourceWellFormed
    simpa [materializedEq] using sourceWellFormed
  have tailWellFormed :
      match view.joinSplits, view.authorization with
      | [], none => True
      | _ :: _, some authorization =>
          (AuthorizationView.materialize cursor.bytes authorization).WellFormed
      | _, _ => False := by
    cases joinsEq : view.joinSplits with
    | nil =>
      cases authorizationEq : view.authorization with
      | none => simp
      | some tail =>
        simp [AuthorizationOptionWireSpec, joinsEq, authorizationEq] at authorization
    | cons joinSplit joinSplits =>
      cases authorizationEq : view.authorization with
      | none => simp [AuthorizationOptionWireSpec, joinsEq, authorizationEq] at authorization
      | some tail =>
        simp [AuthorizationOptionWireSpec, joinsEq, authorizationEq] at authorization
        have sizes := authorization.materialize_sizes
        rw [afterJoinsBytes] at sizes
        exact sizes
  have inputsLength :
      (view.inputs.map (Transparent.Wire.InputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using inputs.length_bound
  have outputsLength :
      (view.outputs.map (Transparent.Wire.OutputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using outputs.length_bound
  have joinSplitsLength :
      (view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using joins.length_bound
  have materializedTail : AuthorizationWellFormed
      (view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes))
      (view.authorization.map (AuthorizationView.materialize cursor.bytes)) := by
    cases joinsEq : view.joinSplits <;> cases authorizationEq : view.authorization <;>
      simp [AuthorizationWellFormed, joinsEq, authorizationEq] at tailWellFormed ⊢
    exact tailWellFormed
  rw [View.materialize, View.bytes, cursorEq]
  exact ⟨selected, inputsLength, outputsLength, joinSplitsLength, inputsMaterialized.2,
    outputsMaterialized.2, joinSplitsMaterialized, materializedTail⟩

/-- Checked encoding succeeds exactly on well-formed V3 values and returns the
canonical ordered writer output. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed]

/-- Checked encoding of a source view reconstructs precisely its transaction
interval, never surrounding source bytes. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.bytes) := by
  refine (encode_eq_some_iff _ _).mpr ⟨specified.materialize_wellFormed, ?_⟩
  simpa only [Span.extract, View.bytes, specified.1, specified.2.1, specified.2.2.1] using
    specified.append_reconstruct

open Transparent.Wire in
/-- Every well-formed V3 value has an independent whole transaction grammar at
its appended coordinates, with arbitrary bytes outside the frame. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, joinSplits,
    authorization⟩
  rcases valid with ⟨selected, inputCount, outputCount, joinSplitCount, inputDomain, outputDomain,
    joinSplitDomain, authorizationDomain⟩
  let afterVersion := VersionWord.append leading version
  let afterEnvelope := Words.appendUInt32 afterVersion groupId
  let afterInputs := appendCounted afterEnvelope appendInput inputs
  let afterOutputs := appendCounted afterInputs appendOutput outputs
  let afterLock := Words.appendUInt32 afterOutputs lockTime
  let afterExpiry := Words.appendUInt32 afterLock expiryHeight
  let afterJoins := appendCounted afterExpiry Pools.Sprout.Wire.append joinSplits
  let written := appendAuthorizationOption afterJoins authorization
  let bytes := written ++ suffix
  let tailSuffix := appendAuthorizationOption ByteArray.empty authorization ++ suffix
  let joinSuffix := appendCounted ByteArray.empty Pools.Sprout.Wire.append joinSplits ++ tailSuffix
  let expirySuffix := Words.appendUInt32 ByteArray.empty expiryHeight ++ joinSuffix
  let lockSuffix := Words.appendUInt32 ByteArray.empty lockTime ++ expirySuffix
  let outputSuffix := appendCounted ByteArray.empty appendOutput outputs ++ lockSuffix
  let inputSuffix := appendCounted ByteArray.empty appendInput inputs ++ outputSuffix
  let groupSuffix := Words.appendUInt32 ByteArray.empty groupId ++ inputSuffix
  have atAuth : bytes = afterJoins ++ tailSuffix := by
    exact (congrArg (· ++ suffix) (appendAuthorizationOption_prefix afterJoins authorization)).trans
      ByteArray.append_assoc
  have atJoins : bytes = afterExpiry ++ joinSuffix := by
    rw [atAuth]
    dsimp only [afterJoins, joinSuffix]
    rw [appendCounted_prefix _ _ Pools.Sprout.Wire.append_prefix afterExpiry, ByteArray.append_assoc]
  have atExpiry : bytes = afterLock ++ expirySuffix := by
    rw [atJoins]
    dsimp only [afterExpiry, expirySuffix]
    rw [Words.appendUInt32_prefix afterLock expiryHeight, ByteArray.append_assoc]
  have atLock : bytes = afterOutputs ++ lockSuffix := by
    rw [atExpiry]
    dsimp only [afterLock, lockSuffix]
    rw [Words.appendUInt32_prefix afterOutputs lockTime, ByteArray.append_assoc]
  have atOutputs : bytes = afterInputs ++ outputSuffix := by
    rw [atLock]
    dsimp only [afterOutputs, outputSuffix]
    rw [appendCounted_prefix _ _ appendOutput_prefix afterInputs, ByteArray.append_assoc]
  have atInputs : bytes = afterEnvelope ++ inputSuffix := by
    rw [atOutputs]
    dsimp only [afterInputs, inputSuffix]
    rw [appendCounted_prefix _ _ appendInput_prefix afterEnvelope, ByteArray.append_assoc]
  have atGroup : bytes = afterVersion ++ groupSuffix := by
    rw [atInputs]
    dsimp only [afterEnvelope, groupSuffix]
    rw [Words.appendUInt32_prefix afterVersion groupId, ByteArray.append_assoc]
  have versionSource : VersionWord.WireSpec
      ⟨bytes, leading.size, bytes.size⟩ version ⟨bytes, afterVersion.size, bytes.size⟩ := by
    refine ⟨?_, VersionWord.split_exact version⟩
    rw [atGroup]
    have bound : LEValueInRange 4 version.original.toNat := VersionWord.original_in_LE_range version
    simpa only [afterVersion, VersionWord.append, ByteArray.size_append, appendLE_size] using
      appendLE_spec_with_suffix leading 4 version.original.toNat groupSuffix bound
  have groupSource : Words.UInt32WireSpec
      ⟨bytes, afterVersion.size, bytes.size⟩ groupId ⟨bytes, afterEnvelope.size, bytes.size⟩ := by
    rw [atInputs]
    simpa only [afterEnvelope, ByteArray.size_append] using
      Words.appendUInt32_spec_with_suffix afterVersion groupId inputSuffix
  have inputSource : CountedSpec InputValueWireSpec
      ⟨bytes, afterEnvelope.size, bytes.size⟩ inputs ⟨bytes, afterInputs.size, bytes.size⟩ := by
    rw [atOutputs]
    exact appendCounted_spec_with_suffix_of_mem InputValueWireSpec appendInput _ appendInput_prefix
      afterEnvelope inputs outputSuffix (fun before after input member =>
        appendInput_value_spec_with_suffix before after input (inputDomain input member)) inputCount
  have outputSource : CountedSpec OutputValueWireSpec
      ⟨bytes, afterInputs.size, bytes.size⟩ outputs ⟨bytes, afterOutputs.size, bytes.size⟩ := by
    rw [atLock]
    exact appendCounted_spec_with_suffix_of_mem OutputValueWireSpec appendOutput _ appendOutput_prefix
      afterInputs outputs lockSuffix (fun before after output member =>
        appendOutput_value_spec_with_suffix before after output
          (outputDomain output member).1 (outputDomain output member).2) outputCount
  have lockSource : Words.UInt32WireSpec
      ⟨bytes, afterOutputs.size, bytes.size⟩ lockTime ⟨bytes, afterLock.size, bytes.size⟩ := by
    rw [atExpiry]
    exact Words.appendUInt32_spec_with_suffix afterOutputs lockTime expirySuffix
  have expirySource : Words.UInt32WireSpec
      ⟨bytes, afterLock.size, bytes.size⟩ expiryHeight ⟨bytes, afterExpiry.size, bytes.size⟩ := by
    rw [atJoins]
    exact Words.appendUInt32_spec_with_suffix afterLock expiryHeight joinSuffix
  have joinSource : CountedSpec Pools.Sprout.Wire.WireSpec
      ⟨bytes, afterExpiry.size, bytes.size⟩ joinSplits ⟨bytes, afterJoins.size, bytes.size⟩ := by
    rw [atAuth]
    exact appendCounted_spec_with_suffix_of_mem Pools.Sprout.Wire.WireSpec
      Pools.Sprout.Wire.append _ Pools.Sprout.Wire.append_prefix afterExpiry joinSplits tailSuffix
      (fun before after joinSplit member =>
        Pools.Sprout.Wire.wireSpec_append_with_suffix before after joinSplit (joinSplitDomain joinSplit member))
      joinSplitCount
  obtain ⟨inputViews, inputsWire, sameInputs⟩ := inputCounted_views inputSource
  obtain ⟨outputViews, outputsWire, sameOutputs⟩ := outputCounted_views outputSource
  obtain ⟨joinViews, joinsWire, sameJoins⟩ := Pools.Sprout.Wire.counted_views joinSource
  have tailDomain : AuthorizationWellFormed joinViews authorization := by
    change AuthorizationWellFormed joinSplits authorization at authorizationDomain
    rw [← sameJoins] at authorizationDomain
    cases joinViews <;> cases authorization <;> exact authorizationDomain
  obtain ⟨authView, tailWire, sameTail⟩ :=
    appendAuthorizationOption_views afterJoins suffix joinViews authorization tailDomain
  let cursor := (⟨bytes, leading.size, bytes.size⟩ : Cursor)
  let view : View := ⟨cursor, ⟨leading.size, written.size⟩, version, groupId, inputViews, outputViews,
    lockTime, afterLock.size, expiryHeight, joinViews, authView⟩
  refine ⟨view, ⟨rfl, rfl, rfl,
    ⟨bytes, afterVersion.size, bytes.size⟩, ⟨bytes, afterEnvelope.size, bytes.size⟩,
    ⟨bytes, afterInputs.size, bytes.size⟩, ⟨bytes, afterOutputs.size, bytes.size⟩,
    ⟨bytes, afterLock.size, bytes.size⟩, ⟨bytes, afterExpiry.size, bytes.size⟩,
    ⟨bytes, afterJoins.size, bytes.size⟩, versionSource, groupSource, selected, inputsWire,
    outputsWire, lockSource, rfl, expirySource, joinsWire, tailWire⟩, ?_⟩
  change (⟨version, groupId, inputViews.map (InputView.materialize bytes),
    outputViews.map (OutputView.materialize bytes), lockTime, expiryHeight,
    joinViews.map (Pools.Sprout.Wire.View.materialize bytes),
    authView.map (AuthorizationView.materialize bytes)⟩ : Value) =
      ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, joinSplits, authorization⟩
  rw [sameInputs, sameOutputs, sameJoins, sameTail]

/-- Every successfully checked V3 encoding reads back exactly as the supplied
value under whole-cursor framing. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, rfl⟩ := (encode_eq_some_iff value bytes).1 encoded
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa only [ByteArray.append_empty, ByteArray.size_empty] using source

end Zcash.Transaction.V3
