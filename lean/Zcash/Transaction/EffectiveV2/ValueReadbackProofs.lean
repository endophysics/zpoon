import Zcash.Transaction.EffectiveV2.SourceBytesProofs
import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
import Zcash.Pools.Sprout.Wire.ValueReadbackProofs

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding
open Zcash.Encoding.Fields

/-- A materialized authorization together with the exact source view that
materializes it. -/
def AuthorizationValueWireSpec (cursor : Cursor) (authorization : AuthorizationValue)
    (next : Cursor) : Prop :=
  ∃ source : AuthorizationView, AuthorizationWireSpec cursor source next ∧
    source.materialize cursor.bytes = authorization

/-- Materializing every source range in a complete grammar instance produces a
value accepted by the checked effective-V2 encoder. -/
theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := versionSpec.1.1.bytes_eq
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputSpec.advances Transparent.Wire.inputWireMinimum).2.1.trans afterVersionBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputSpec.advances Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have afterLockTimeBytes : afterLockTime.bytes = cursor.bytes :=
    lockTimeLE.1.bytes_eq.trans afterOutputsBytes
  have afterJoinSplitsBytes : afterJoinSplits.bytes = cursor.bytes :=
    (joinSplitsSpec.advances Zcash.Pools.Sprout.Wire.elementMinimum).2.1.trans afterLockTimeBytes
  have inputsMaterialized := Transparent.Wire.inputCounted_materialized inputSpec
  rw [afterVersionBytes] at inputsMaterialized
  have outputsMaterialized := Transparent.Wire.outputCounted_materialized outputSpec
  rw [afterInputsBytes] at outputsMaterialized
  have joinSplitsMaterialized :
      ∀ joinSplit,
        joinSplit ∈ view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes) →
          joinSplit.WellFormed := by
    intro joinSplit member
    rcases List.mem_map.mp member with ⟨sourceJoinSplit, sourceMember, materializedEq⟩
    rcases joinSplitsSpec.member_range Zcash.Pools.Sprout.Wire.elementMinimum sourceMember with
      ⟨source, endpoint, sourceSpec, sourceBytes, sourceLimit, sourcePosition, endpointPosition⟩
    have sourceWellFormed := sourceSpec.materialize_wellFormed
    rw [sourceBytes, afterLockTimeBytes] at sourceWellFormed
    simpa [materializedEq] using sourceWellFormed
  have tailWellFormed :
      match view.joinSplits, view.authorization with
      | [], none => True
      | _ :: _, some authorization =>
          (AuthorizationView.materialize cursor.bytes authorization).WellFormed
      | _, _ => False := by
    cases joins : view.joinSplits with
    | nil =>
      cases authorization : view.authorization with
      | none => simp
      | some tail =>
        simp [AuthorizationOptionWireSpec, joins, authorization] at authorizationSpec
    | cons joinSplit joinSplits =>
      cases authorization : view.authorization with
      | none => simp [AuthorizationOptionWireSpec, joins, authorization] at authorizationSpec
      | some tail =>
        simp [AuthorizationOptionWireSpec, joins, authorization] at authorizationSpec
        have sizes := authorizationSpec.materialize_sizes
        rw [afterJoinSplitsBytes] at sizes
        exact sizes
  have inputsLength :
      (view.inputs.map (Transparent.Wire.InputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by
    simpa using inputSpec.length_bound
  have outputsLength :
      (view.outputs.map (Transparent.Wire.OutputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by
    simpa using outputSpec.length_bound
  have joinSplitsLength :
      (view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by
    simpa using joinSplitsSpec.length_bound
  have materializedTail : AuthorizationWellFormed
      (view.joinSplits.map (Pools.Sprout.Wire.View.materialize cursor.bytes))
      (view.authorization.map (AuthorizationView.materialize cursor.bytes)) := by
    cases joins : view.joinSplits <;> cases authorization : view.authorization <;>
      simp [AuthorizationWellFormed, joins, authorization] at tailWellFormed ⊢
    exact tailWellFormed
  rw [View.materialize, View.bytes, cursorEq]
  exact ⟨selectedSpec, inputsLength, outputsLength, joinSplitsLength,
    inputsMaterialized.2, outputsMaterialized.2, joinSplitsMaterialized, materializedTail⟩

/-- The checked encoder succeeds exactly for representation-domain-valid values
and returns the bytes emitted by the canonical field-order writer. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed]

/-- Checked encoding of a materialized source view reproduces its original
transaction span, not any surrounding cursor bytes. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.bytes) := by
  refine (encode_eq_some_iff _ _).mpr ⟨specified.materialize_wellFormed, ?_⟩
  simpa only [Span.extract, View.bytes, specified.1, specified.2.1, specified.2.2.1] using
    specified.append_reconstruct

/-- A representation-domain-valid authorization writer has its independent
source grammar in arbitrary leading and trailing bytes. -/
theorem appendAuthorization_value_spec_with_suffix (leading suffix : ByteArray)
    (authorization : AuthorizationValue) (wellFormed : authorization.WellFormed) :
    AuthorizationValueWireSpec
      { bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
        position := leading.size
        limit := (leading ++ appendAuthorization ByteArray.empty authorization ++ suffix).size }
      authorization
      { bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
        position := leading.size + (appendAuthorization ByteArray.empty authorization).size
        limit := (leading ++ appendAuthorization ByteArray.empty authorization ++ suffix).size } := by
  rcases wellFormed with ⟨publicKeySize, signatureSize⟩
  let bytes := leading ++ appendAuthorization ByteArray.empty authorization ++ suffix
  let start : Cursor := { bytes, position := leading.size, limit := bytes.size }
  let afterPublicKey : Cursor :=
    { bytes, position := (appendBytes leading authorization.publicKey).size, limit := bytes.size }
  let next : Cursor :=
    { bytes, position := leading.size + (appendAuthorization ByteArray.empty authorization).size,
      limit := bytes.size }
  let source : AuthorizationView :=
    { publicKey := { start := leading.size, stop := afterPublicKey.position }
      signature := { start := afterPublicKey.position, stop := next.position } }
  have publicKeySpecRaw :=
    appendBytes_spec_with_suffix leading authorization.publicKey (authorization.signature ++ suffix)
  have signatureSpecRaw :=
    appendBytes_spec_with_suffix (appendBytes leading authorization.publicKey) authorization.signature suffix
  have publicKeySpec : BytesSpec 32 start source.publicKey afterPublicKey := by
    simpa [bytes, start, afterPublicKey, source, appendAuthorization, appendBytes,
      ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc, publicKeySize] using publicKeySpecRaw
  have signatureSpec : BytesSpec 64 afterPublicKey source.signature next := by
    simpa [bytes, afterPublicKey, next, source, appendAuthorization, appendBytes,
      ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc, signatureSize] using signatureSpecRaw
  have publicKeyExtract : source.publicKey.extract bytes = authorization.publicKey := by
    have split := ByteArray.extract_append_size_add
      (a := leading) (b := authorization.publicKey ++ authorization.signature ++ suffix)
      (i := 0) (j := authorization.publicKey.size)
    calc
      source.publicKey.extract bytes =
          (authorization.publicKey ++ authorization.signature ++ suffix).extract 0
            authorization.publicKey.size := by
        simpa [Span.extract, bytes, source, afterPublicKey, appendAuthorization, appendBytes,
          ByteArray.fastAppend_eq, ByteArray.append_assoc] using split
      _ = authorization.publicKey := by
        simpa [ByteArray.append_assoc] using
          ByteArray.extract_append_eq_left (a := authorization.publicKey)
            (b := authorization.signature ++ suffix) rfl
  have signatureExtract : source.signature.extract bytes = authorization.signature := by
    have split := ByteArray.extract_append_size_add
      (a := leading ++ authorization.publicKey) (b := authorization.signature ++ suffix)
      (i := 0) (j := authorization.signature.size)
    calc
      source.signature.extract bytes =
          (authorization.signature ++ suffix).extract 0 authorization.signature.size := by
        simpa [Span.extract, bytes, source, afterPublicKey, next, appendAuthorization, appendBytes,
          ByteArray.fastAppend_eq, ByteArray.append_assoc, Nat.add_assoc] using split
      _ = authorization.signature :=
        ByteArray.extract_append_eq_left (a := authorization.signature) (b := suffix) rfl
  change AuthorizationValueWireSpec start authorization next
  refine ⟨source, ⟨afterPublicKey, publicKeySpec, signatureSpec⟩, ?_⟩
  change AuthorizationValue.mk (source.publicKey.extract bytes)
    (source.signature.extract bytes) = authorization
  cases authorization
  simp_all

private theorem appendAuthorizationOption_views (leading suffix : ByteArray)
    (joinSplits : List Pools.Sprout.Wire.View) (authorization : Option AuthorizationValue)
    (valid : AuthorizationWellFormed joinSplits authorization) :
    let written := appendAuthorizationOption leading authorization
    let bytes := written ++ suffix
    ∃ tail, AuthorizationOptionWireSpec ⟨bytes, leading.size, bytes.size⟩ joinSplits tail
        ⟨bytes, written.size, bytes.size⟩ ∧
      tail.map (AuthorizationView.materialize bytes) = authorization := by
  cases joinSplits with
  | nil =>
    cases authorization with
    | none => exact ⟨none, rfl, rfl⟩
    | some _ => exact False.elim valid
  | cons _ _ =>
    cases authorization with
    | none => exact False.elim valid
    | some tail =>
      obtain ⟨view, wire, same⟩ := appendAuthorization_value_spec_with_suffix leading suffix tail valid
      refine ⟨some view, ?_, ?_⟩
      · simpa only [AuthorizationOptionWireSpec, appendAuthorizationOption,
          appendAuthorization_prefix leading tail, ByteArray.size_append] using wire
      · simpa only [Option.map, appendAuthorizationOption, appendAuthorization_prefix leading tail] using
          congrArg some same

private theorem appendAuthorizationOption_prefix (leading : ByteArray) (authorization : Option AuthorizationValue) :
    appendAuthorizationOption leading authorization =
      leading ++ appendAuthorizationOption ByteArray.empty authorization := by
  cases authorization with
  | none => exact ByteArray.append_empty.symm
  | some tail => exact appendAuthorization_prefix leading tail

open Transparent.Wire in
/-- A checked value has its independent wire grammar at its exact appended
coordinates, with arbitrary leading and trailing bytes outside that frame. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨version, inputs, outputs, lockTime, joinSplits, authorization⟩
  rcases valid with ⟨selected, inputCount, outputCount, joinSplitCount, inputDomain,
    outputDomain, joinSplitDomain, authorizationDomain⟩
  let afterVersion := VersionWord.append leading version
  let afterInputs := appendCounted afterVersion appendInput inputs
  let afterOutputs := appendCounted afterInputs appendOutput outputs
  let afterLock := Words.appendUInt32 afterOutputs lockTime
  let afterJoins := appendCounted afterLock Pools.Sprout.Wire.append joinSplits
  let written := appendAuthorizationOption afterJoins authorization
  let bytes := written ++ suffix
  let tailSuffix := appendAuthorizationOption ByteArray.empty authorization ++ suffix
  let joinSuffix := appendCounted ByteArray.empty Pools.Sprout.Wire.append joinSplits ++ tailSuffix
  let lockSuffix := Words.appendUInt32 ByteArray.empty lockTime ++ joinSuffix
  let outputSuffix := appendCounted ByteArray.empty appendOutput outputs ++ lockSuffix
  let inputSuffix := appendCounted ByteArray.empty appendInput inputs ++ outputSuffix
  have atAuth : bytes = afterJoins ++ tailSuffix := by
    exact (congrArg (· ++ suffix) (appendAuthorizationOption_prefix afterJoins authorization)).trans
      ByteArray.append_assoc
  have atJoins : bytes = afterLock ++ joinSuffix := by
    rw [atAuth]
    dsimp only [afterJoins, joinSuffix]
    rw [appendCounted_prefix _ _ Pools.Sprout.Wire.append_prefix afterLock, ByteArray.append_assoc]
  have atLock : bytes = afterOutputs ++ lockSuffix := by
    rw [atJoins]
    dsimp only [afterLock, lockSuffix]
    rw [Words.appendUInt32_prefix afterOutputs lockTime, ByteArray.append_assoc]
  have atOutputs : bytes = afterInputs ++ outputSuffix := by
    rw [atLock]
    dsimp only [afterOutputs, outputSuffix]
    rw [appendCounted_prefix _ _ appendOutput_prefix afterInputs, ByteArray.append_assoc]
  have atInputs : bytes = afterVersion ++ inputSuffix := by
    rw [atOutputs]
    dsimp only [afterInputs, inputSuffix]
    rw [appendCounted_prefix _ _ appendInput_prefix afterVersion, ByteArray.append_assoc]
  have versionSource : VersionWord.WireSpec
      ⟨bytes, leading.size, bytes.size⟩ version ⟨bytes, afterVersion.size, bytes.size⟩ := by
    refine ⟨?_, VersionWord.split_exact version⟩
    rw [atInputs]
    have bound : LEValueInRange 4 version.original.toNat := VersionWord.original_in_LE_range version
    simpa only [afterVersion, VersionWord.append, ByteArray.size_append, appendLE_size] using
      appendLE_spec_with_suffix leading 4 version.original.toNat inputSuffix bound
  have inputSource : CountedSpec InputValueWireSpec
      ⟨bytes, afterVersion.size, bytes.size⟩ inputs ⟨bytes, afterInputs.size, bytes.size⟩ := by
    rw [atOutputs]
    exact appendCounted_spec_with_suffix_of_mem InputValueWireSpec appendInput _ appendInput_prefix
      afterVersion inputs outputSuffix (fun before after input member =>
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
    rw [atJoins]
    exact Words.appendUInt32_spec_with_suffix afterOutputs lockTime joinSuffix
  have joinSource : CountedSpec Pools.Sprout.Wire.WireSpec
      ⟨bytes, afterLock.size, bytes.size⟩ joinSplits ⟨bytes, afterJoins.size, bytes.size⟩ := by
    rw [atAuth]
    exact appendCounted_spec_with_suffix_of_mem Pools.Sprout.Wire.WireSpec
      Pools.Sprout.Wire.append _ Pools.Sprout.Wire.append_prefix afterLock joinSplits tailSuffix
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
  let view : View := ⟨cursor, ⟨leading.size, written.size⟩, version, inputViews, outputViews,
    lockTime, joinViews, authView⟩
  refine ⟨view, ⟨rfl, rfl, rfl, _, _, _, _, _, versionSource, selected,
    inputsWire, outputsWire, lockSource, joinsWire, tailWire⟩, ?_⟩
  change (⟨version, inputViews.map (InputView.materialize bytes),
    outputViews.map (OutputView.materialize bytes), lockTime,
    joinViews.map (Pools.Sprout.Wire.View.materialize bytes),
    authView.map (AuthorizationView.materialize bytes)⟩ : Value) =
      ⟨version, inputs, outputs, lockTime, joinSplits, authorization⟩
  rw [sameInputs, sameOutputs, sameJoins, sameTail]

/-- A successful checked encoding reads back as exactly the original value. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, rfl⟩ := (encode_eq_some_iff value bytes).1 encoded
  obtain ⟨view, source, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa only [ByteArray.append_empty, ByteArray.size_empty] using source

end Zcash.Transaction.EffectiveV2
