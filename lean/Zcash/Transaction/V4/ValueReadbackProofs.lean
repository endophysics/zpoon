module

public import Zcash.Pools.Sapling.WireV4.Proofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
public import Zcash.Transaction.V4.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- Materializing all V4 source fields yields a representation-domain-valid
value, including the retained group, expiry, and signed balance scalars. -/
theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterEnvelope, envelope, selected, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, afterAuthorization, inputs, outputs, lock, expiryStart,
    expiry, balanceStart, balance, spends, saplingOutputs, joinSplits, authorization, binding⟩
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨lockRaw, lockLE, lockEq⟩ := lock
  obtain ⟨expiryRaw, expiryLE, expiryEq⟩ := expiry
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes := balance.1.bytes_eq.trans afterExpiryBytes
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans afterBalanceBytes
  have afterSaplingOutputsBytes : afterSaplingOutputs.bytes = cursor.bytes :=
    (saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans afterSpendsBytes
  have afterJoinSplitsBytes : afterJoinSplits.bytes = cursor.bytes :=
    (joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum).2.1.trans afterSaplingOutputsBytes
  have joinSplitsAdvance := joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum
  have afterAuthorizationBytes : afterAuthorization.bytes = cursor.bytes :=
    (authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorization).2.1.trans
      afterJoinSplitsBytes
  have inputsMaterialized := Transparent.Wire.inputCounted_materialized inputs
  rw [afterEnvelopeBytes] at inputsMaterialized
  have outputsMaterialized := Transparent.Wire.outputCounted_materialized outputs
  rw [afterInputsBytes] at outputsMaterialized
  have spendsMaterialized :
      ∀ spend,
        spend ∈ view.spends.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize cursor.bytes) →
          spend.WellFormed := by
    intro spend member
    rcases List.mem_map.mp member with ⟨sourceSpend, sourceMember, materializedEq⟩
    rcases spends.member_range Zcash.Pools.Sapling.WireV4.Spend.elementMinimum sourceMember with
      ⟨source, endpoint, sourceSpec, sourceBytes, sourceLimit, sourcePosition, endpointPosition⟩
    have sourceWellFormed := sourceSpec.materialize_wellFormed
    rw [sourceBytes, afterBalanceBytes] at sourceWellFormed
    simpa [materializedEq] using sourceWellFormed
  have saplingOutputsMaterialized :
      ∀ output,
        output ∈ view.saplingOutputs.map (Zcash.Pools.Sapling.WireV4.Output.View.materialize cursor.bytes) →
          output.WellFormed := by
    intro output member
    rcases List.mem_map.mp member with ⟨sourceOutput, sourceMember, materializedEq⟩
    rcases saplingOutputs.member_range Zcash.Pools.Sapling.WireV4.Output.elementMinimum sourceMember with
      ⟨source, endpoint, sourceSpec, sourceBytes, sourceLimit, sourcePosition, endpointPosition⟩
    have sourceWellFormed := sourceSpec.materialize_wellFormed
    rw [sourceBytes, afterSpendsBytes] at sourceWellFormed
    simpa [materializedEq] using sourceWellFormed
  have joinSplitsMaterialized :
      ∀ joinSplit,
        joinSplit ∈ view.joinSplits.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize cursor.bytes) →
          joinSplit.WellFormed := by
    intro joinSplit member
    rcases List.mem_map.mp member with ⟨sourceJoinSplit, sourceMember, materializedEq⟩
    rcases joinSplits.member_range Zcash.Pools.Sprout.Groth16Wire.elementMinimum sourceMember with
      ⟨source, endpoint, sourceSpec, sourceBytes, sourceLimit, sourcePosition, endpointPosition⟩
    have sourceWellFormed := sourceSpec.materialize_wellFormed
    rw [sourceBytes, afterSaplingOutputsBytes] at sourceWellFormed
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
        rw [afterJoinSplitsBytes] at sizes
        exact sizes
  have bindingWellFormed : BindingWellFormed
      (decide (view.spends.length + view.saplingOutputs.length ≠ 0))
      (view.bindingSig.map (·.extract cursor.bytes)) := by
    have materialized := binding.materialize_wellFormed
    rw [afterAuthorizationBytes] at materialized
    exact materialized
  have inputsLength :
      (view.inputs.map (Transparent.Wire.InputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using inputs.length_bound
  have outputsLength :
      (view.outputs.map (Transparent.Wire.OutputView.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using outputs.length_bound
  have spendsLength :
      (view.spends.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using spends.length_bound
  have saplingOutputsLength :
      (view.saplingOutputs.map (Zcash.Pools.Sapling.WireV4.Output.View.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using saplingOutputs.length_bound
  have joinSplitsLength :
      (view.joinSplits.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize cursor.bytes)).length ≤
        maxCompactSize64 := by simpa using joinSplits.length_bound
  have materializedTail : AuthorizationWellFormed
      (view.joinSplits.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize cursor.bytes))
      (view.authorization.map (AuthorizationView.materialize cursor.bytes)) := by
    cases joinsEq : view.joinSplits <;> cases authorizationEq : view.authorization <;>
      simp [AuthorizationWellFormed, joinsEq, authorizationEq] at tailWellFormed ⊢
    exact tailWellFormed
  have materializedBindingWellFormed : BindingWellFormed
      (decide ((view.spends.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize cursor.bytes)).length +
        (view.saplingOutputs.map
          (Zcash.Pools.Sapling.WireV4.Output.View.materialize cursor.bytes)).length ≠ 0))
      (view.bindingSig.map (·.extract cursor.bytes)) := by
    simpa only [List.length_map] using bindingWellFormed
  rw [View.materialize, View.bytes, cursorEq]
  exact ⟨selected, I64Spec_value_range balance, inputsLength, outputsLength, spendsLength,
    saplingOutputsLength, joinSplitsLength, inputsMaterialized.2, outputsMaterialized.2,
    spendsMaterialized, saplingOutputsMaterialized, joinSplitsMaterialized, materializedTail,
    materializedBindingWellFormed⟩

/-- Checked encoding succeeds exactly on well-formed V4 values and returns the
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

/-- Every well-formed V4 value has an independent whole transaction grammar
at its appended coordinates, with arbitrary bytes outside the frame. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  rcases value with ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, saplingBalance,
    spends, saplingOutputs, joinSplits, authorization, bindingSig⟩
  rcases valid with ⟨selected, balanceBound, inputCount, outputCount, spendCount, saplingOutputCount,
    joinSplitCount, inputDomain, outputDomain, spendDomain, saplingOutputDomain, joinSplitDomain,
    authorizationDomain, bindingDomain⟩
  let afterVersion := VersionWord.append leading version
  let afterEnvelope := Zcash.Encoding.Words.appendUInt32 afterVersion groupId
  let afterInputs := appendCounted afterEnvelope Transparent.Wire.appendInput inputs
  let afterOutputs := appendCounted afterInputs Transparent.Wire.appendOutput outputs
  let afterLock := Zcash.Encoding.Words.appendUInt32 afterOutputs lockTime
  let afterExpiry := Zcash.Encoding.Words.appendUInt32 afterLock expiryHeight
  let afterBalance := appendI64 afterExpiry saplingBalance
  let afterSpends := appendCounted afterBalance Zcash.Pools.Sapling.WireV4.Spend.append spends
  let afterSaplingOutputs := appendCounted afterSpends Zcash.Pools.Sapling.WireV4.Output.append saplingOutputs
  let afterJoinSplits := appendCounted afterSaplingOutputs Zcash.Pools.Sprout.Groth16Wire.append joinSplits
  let afterAuthorization := appendAuthorizationOption afterJoinSplits authorization
  let written := appendBinding afterAuthorization bindingSig
  let bytes := written ++ suffix
  let bindingSuffix := appendBinding ByteArray.empty bindingSig ++ suffix
  let authorizationSuffix := appendAuthorizationOption ByteArray.empty authorization ++ bindingSuffix
  let joinSplitSuffix := appendCounted ByteArray.empty Zcash.Pools.Sprout.Groth16Wire.append joinSplits ++
    authorizationSuffix
  let saplingOutputSuffix :=
    appendCounted ByteArray.empty Zcash.Pools.Sapling.WireV4.Output.append saplingOutputs ++ joinSplitSuffix
  let spendSuffix := appendCounted ByteArray.empty Zcash.Pools.Sapling.WireV4.Spend.append spends ++
    saplingOutputSuffix
  let balanceSuffix := appendI64 ByteArray.empty saplingBalance ++ spendSuffix
  let expirySuffix := Zcash.Encoding.Words.appendUInt32 ByteArray.empty expiryHeight ++ balanceSuffix
  let lockSuffix := Zcash.Encoding.Words.appendUInt32 ByteArray.empty lockTime ++ expirySuffix
  let outputSuffix := appendCounted ByteArray.empty Transparent.Wire.appendOutput outputs ++ lockSuffix
  let inputSuffix := appendCounted ByteArray.empty Transparent.Wire.appendInput inputs ++ outputSuffix
  let groupSuffix := Zcash.Encoding.Words.appendUInt32 ByteArray.empty groupId ++ inputSuffix
  have atBinding : bytes = afterAuthorization ++ bindingSuffix := by
    exact (congrArg (· ++ suffix) (appendBinding_prefix afterAuthorization bindingSig)).trans
      ByteArray.append_assoc
  have atAuthorization : bytes = afterJoinSplits ++ authorizationSuffix := by
    rw [atBinding]
    dsimp only [afterAuthorization, authorizationSuffix, bindingSuffix]
    rw [appendAuthorizationOption_prefix afterJoinSplits authorization, ByteArray.append_assoc]
  have atJoinSplits : bytes = afterSaplingOutputs ++ joinSplitSuffix := by
    rw [atAuthorization]
    dsimp only [afterJoinSplits, joinSplitSuffix]
    rw [appendCounted_prefix _ _ Zcash.Pools.Sprout.Groth16Wire.append_prefix afterSaplingOutputs,
      ByteArray.append_assoc]
  have atSaplingOutputs : bytes = afterSpends ++ saplingOutputSuffix := by
    rw [atJoinSplits]
    dsimp only [afterSaplingOutputs, saplingOutputSuffix]
    rw [appendCounted_prefix _ _ Zcash.Pools.Sapling.WireV4.Output.append_prefix afterSpends,
      ByteArray.append_assoc]
  have atSpends : bytes = afterBalance ++ spendSuffix := by
    rw [atSaplingOutputs]
    dsimp only [afterSpends, spendSuffix]
    rw [appendCounted_prefix _ _ Zcash.Pools.Sapling.WireV4.Spend.append_prefix afterBalance,
      ByteArray.append_assoc]
  have atBalance : bytes = afterExpiry ++ balanceSuffix := by
    rw [atSpends]
    dsimp only [afterBalance, balanceSuffix]
    rw [appendI64_prefix afterExpiry saplingBalance, ByteArray.append_assoc]
  have atExpiry : bytes = afterLock ++ expirySuffix := by
    rw [atBalance]
    dsimp only [afterExpiry, expirySuffix]
    rw [Zcash.Encoding.Words.appendUInt32_prefix afterLock expiryHeight, ByteArray.append_assoc]
  have atLock : bytes = afterOutputs ++ lockSuffix := by
    rw [atExpiry]
    dsimp only [afterLock, lockSuffix]
    rw [Zcash.Encoding.Words.appendUInt32_prefix afterOutputs lockTime, ByteArray.append_assoc]
  have atOutputs : bytes = afterInputs ++ outputSuffix := by
    rw [atLock]
    dsimp only [afterOutputs, outputSuffix]
    rw [appendCounted_prefix _ _ Transparent.Wire.appendOutput_prefix afterInputs,
      ByteArray.append_assoc]
  have atInputs : bytes = afterEnvelope ++ inputSuffix := by
    rw [atOutputs]
    dsimp only [afterInputs, inputSuffix]
    rw [appendCounted_prefix _ _ Transparent.Wire.appendInput_prefix afterEnvelope,
      ByteArray.append_assoc]
  have atEnvelope : bytes = afterVersion ++ groupSuffix := by
    rw [atInputs]
    dsimp only [afterEnvelope, groupSuffix]
    rw [Zcash.Encoding.Words.appendUInt32_prefix afterVersion groupId, ByteArray.append_assoc]
  have versionSource : VersionWord.WireSpec
      ⟨bytes, leading.size, bytes.size⟩ version ⟨bytes, afterVersion.size, bytes.size⟩ := by
    refine ⟨?_, VersionWord.split_exact version⟩
    rw [atEnvelope]
    have bound : LEValueInRange 4 version.original.toNat := VersionWord.original_in_LE_range version
    simpa only [afterVersion, VersionWord.append, ByteArray.size_append, appendLE_size] using
      appendLE_spec_with_suffix leading 4 version.original.toNat groupSuffix bound
  have groupSource : Zcash.Encoding.Words.UInt32WireSpec
      ⟨bytes, afterVersion.size, bytes.size⟩ groupId ⟨bytes, afterEnvelope.size, bytes.size⟩ := by
    rw [atInputs]
    simpa only [afterEnvelope, ByteArray.size_append] using
      Zcash.Encoding.Words.appendUInt32_spec_with_suffix afterVersion groupId inputSuffix
  have inputSource : CountedSpec Transparent.Wire.InputValueWireSpec
      ⟨bytes, afterEnvelope.size, bytes.size⟩ inputs ⟨bytes, afterInputs.size, bytes.size⟩ := by
    rw [atOutputs]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.InputValueWireSpec
      Transparent.Wire.appendInput _ Transparent.Wire.appendInput_prefix afterEnvelope inputs outputSuffix
      (fun before after input member =>
        Transparent.Wire.appendInput_value_spec_with_suffix before after input
          (inputDomain input member)) inputCount
  have outputSource : CountedSpec Transparent.Wire.OutputValueWireSpec
      ⟨bytes, afterInputs.size, bytes.size⟩ outputs ⟨bytes, afterOutputs.size, bytes.size⟩ := by
    rw [atLock]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.OutputValueWireSpec
      Transparent.Wire.appendOutput _ Transparent.Wire.appendOutput_prefix afterInputs outputs lockSuffix
      (fun before after output member =>
        Transparent.Wire.appendOutput_value_spec_with_suffix before after output
          (outputDomain output member).1 (outputDomain output member).2) outputCount
  have lockSource : Zcash.Encoding.Words.UInt32WireSpec
      ⟨bytes, afterOutputs.size, bytes.size⟩ lockTime ⟨bytes, afterLock.size, bytes.size⟩ := by
    rw [atExpiry]
    exact Zcash.Encoding.Words.appendUInt32_spec_with_suffix afterOutputs lockTime expirySuffix
  have expirySource : Zcash.Encoding.Words.UInt32WireSpec
      ⟨bytes, afterLock.size, bytes.size⟩ expiryHeight ⟨bytes, afterExpiry.size, bytes.size⟩ := by
    rw [atBalance]
    exact Zcash.Encoding.Words.appendUInt32_spec_with_suffix afterLock expiryHeight balanceSuffix
  have balanceSource : I64Spec
      ⟨bytes, afterExpiry.size, bytes.size⟩ saplingBalance ⟨bytes, afterBalance.size, bytes.size⟩ := by
    rw [atSpends]
    dsimp only [afterBalance]
    simpa only [ByteArray.size_append, appendI64_size] using
      appendI64_spec_with_suffix afterExpiry saplingBalance spendSuffix balanceBound
  have spendSource : CountedSpec Zcash.Pools.Sapling.WireV4.Spend.WireSpec
      ⟨bytes, afterBalance.size, bytes.size⟩ spends ⟨bytes, afterSpends.size, bytes.size⟩ := by
    rw [atSaplingOutputs]
    exact appendCounted_spec_with_suffix_of_mem Zcash.Pools.Sapling.WireV4.Spend.WireSpec
      Zcash.Pools.Sapling.WireV4.Spend.append _ Zcash.Pools.Sapling.WireV4.Spend.append_prefix afterBalance spends
      saplingOutputSuffix (fun before after spend member =>
        Zcash.Pools.Sapling.WireV4.Spend.append_value_spec_with_suffix before after spend
          (spendDomain spend member)) spendCount
  have saplingOutputSource : CountedSpec Zcash.Pools.Sapling.WireV4.Output.WireSpec
      ⟨bytes, afterSpends.size, bytes.size⟩ saplingOutputs
        ⟨bytes, afterSaplingOutputs.size, bytes.size⟩ := by
    rw [atJoinSplits]
    exact appendCounted_spec_with_suffix_of_mem Zcash.Pools.Sapling.WireV4.Output.WireSpec
      Zcash.Pools.Sapling.WireV4.Output.append _ Zcash.Pools.Sapling.WireV4.Output.append_prefix afterSpends saplingOutputs
      joinSplitSuffix (fun before after output member =>
        Zcash.Pools.Sapling.WireV4.Output.append_value_spec_with_suffix before after output
          (saplingOutputDomain output member)) saplingOutputCount
  have joinSplitSource : CountedSpec Zcash.Pools.Sprout.Groth16Wire.WireSpec
      ⟨bytes, afterSaplingOutputs.size, bytes.size⟩ joinSplits
        ⟨bytes, afterJoinSplits.size, bytes.size⟩ := by
    rw [atAuthorization]
    exact appendCounted_spec_with_suffix_of_mem Zcash.Pools.Sprout.Groth16Wire.WireSpec
      Zcash.Pools.Sprout.Groth16Wire.append _ Zcash.Pools.Sprout.Groth16Wire.append_prefix afterSaplingOutputs joinSplits
      authorizationSuffix (fun before after joinSplit member =>
        Zcash.Pools.Sprout.Groth16Wire.append_value_spec_with_suffix before after joinSplit
          (joinSplitDomain joinSplit member)) joinSplitCount
  obtain ⟨inputViews, inputsWire, sameInputs⟩ := Transparent.Wire.inputCounted_views inputSource
  obtain ⟨outputViews, outputsWire, sameOutputs⟩ := Transparent.Wire.outputCounted_views outputSource
  obtain ⟨spendViews, spendsWire, sameSpends⟩ := Zcash.Pools.Sapling.WireV4.Spend.counted_views spendSource
  obtain ⟨saplingOutputViews, saplingOutputsWire, sameSaplingOutputs⟩ :=
    Zcash.Pools.Sapling.WireV4.Output.counted_views saplingOutputSource
  obtain ⟨joinSplitViews, joinSplitsWire, sameJoinSplits⟩ :=
    Zcash.Pools.Sprout.Groth16Wire.counted_views joinSplitSource
  have authorizationDomain' : AuthorizationWellFormed joinSplitViews authorization := by
    change AuthorizationWellFormed joinSplits authorization at authorizationDomain
    rw [← sameJoinSplits] at authorizationDomain
    cases joinSplitViews <;> cases authorization <;> exact authorizationDomain
  obtain ⟨authorizationView, authorizationWire, sameAuthorization⟩ :=
    appendAuthorizationOption_views afterJoinSplits bindingSuffix joinSplitViews authorization
      authorizationDomain'
  have authorizationFrame :
      afterJoinSplits ++ authorizationSuffix =
        appendAuthorizationOption afterJoinSplits authorization ++ bindingSuffix := by
    simpa only [authorizationSuffix, ByteArray.empty_append] using
      ((congrArg (· ++ bindingSuffix)
        (appendAuthorizationOption_prefix afterJoinSplits authorization)).trans
        ByteArray.append_assoc).symm
  have authorizationWire' : AuthorizationOptionWireSpec
      ⟨bytes, afterJoinSplits.size, bytes.size⟩ joinSplitViews authorizationView
      ⟨bytes, afterAuthorization.size, bytes.size⟩ := by
    rw [atAuthorization, authorizationFrame]
    exact authorizationWire
  have sameAuthorization' :
      authorizationView.map (AuthorizationView.materialize bytes) = authorization := by
    rw [atAuthorization, authorizationFrame]
    exact sameAuthorization
  obtain ⟨bindingView, bindingWire, sameBinding⟩ :=
    appendBinding_spec_with_suffix afterAuthorization suffix
      (decide (spends.length + saplingOutputs.length ≠ 0)) bindingSig bindingDomain
  have spendLength : spendViews.length = spends.length := by
    simpa only [List.length_map] using congrArg List.length sameSpends
  have saplingOutputLength : saplingOutputViews.length = saplingOutputs.length := by
    simpa only [List.length_map] using congrArg List.length sameSaplingOutputs
  have bindingWire' : BindingWireSpec
      (decide (spendViews.length + saplingOutputViews.length ≠ 0))
      ⟨bytes, afterAuthorization.size, bytes.size⟩ bindingView
      ⟨bytes, written.size, bytes.size⟩ := by
    simpa only [spendLength, saplingOutputLength] using bindingWire
  let cursor := (⟨bytes, leading.size, bytes.size⟩ : Cursor)
  let view : View := ⟨cursor, ⟨leading.size, written.size⟩, version, groupId, inputViews, outputViews,
    lockTime, afterLock.size, expiryHeight, afterExpiry.size, saplingBalance, spendViews,
    saplingOutputViews, joinSplitViews, authorizationView, bindingView⟩
  refine ⟨view, ⟨rfl, rfl, rfl, ⟨bytes, afterEnvelope.size, bytes.size⟩, ?_, selected,
    ⟨⟨bytes, afterInputs.size, bytes.size⟩, ⟨bytes, afterOutputs.size, bytes.size⟩,
      ⟨bytes, afterLock.size, bytes.size⟩, ⟨bytes, afterExpiry.size, bytes.size⟩,
      ⟨bytes, afterBalance.size, bytes.size⟩, ⟨bytes, afterSpends.size, bytes.size⟩,
      ⟨bytes, afterSaplingOutputs.size, bytes.size⟩, ⟨bytes, afterJoinSplits.size, bytes.size⟩,
      ⟨bytes, afterAuthorization.size, bytes.size⟩, inputsWire, outputsWire, lockSource, rfl,
      expirySource, rfl, balanceSource, spendsWire, saplingOutputsWire, joinSplitsWire,
      authorizationWire', bindingWire'⟩⟩, ?_⟩
  · refine ⟨rfl, rfl, ⟨bytes, afterVersion.size, bytes.size⟩, versionSource, ?_⟩
    dsimp only [view]
    have overwintered : version.overwintered = true := selected.1
    simpa only [Envelope.GroupWireSpec, overwintered] using groupSource
  · change (⟨version, groupId, inputViews.map (Transparent.Wire.InputView.materialize bytes),
      outputViews.map (Transparent.Wire.OutputView.materialize bytes), lockTime, expiryHeight,
      saplingBalance, spendViews.map (Zcash.Pools.Sapling.WireV4.Spend.View.materialize bytes),
      saplingOutputViews.map (Zcash.Pools.Sapling.WireV4.Output.View.materialize bytes),
      joinSplitViews.map (Zcash.Pools.Sprout.Groth16Wire.View.materialize bytes),
      authorizationView.map (AuthorizationView.materialize bytes),
      bindingView.map (·.extract bytes)⟩ : Value) =
        ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, saplingBalance, spends,
          saplingOutputs, joinSplits, authorization, bindingSig⟩
    rw [sameInputs, sameOutputs, sameSpends, sameSaplingOutputs, sameJoinSplits,
      sameAuthorization', sameBinding]

/-- Every successfully checked V4 encoding reads back exactly as the supplied
value under whole-cursor framing. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, rfl⟩ := (encode_eq_some_iff value bytes).1 encoded
  obtain ⟨view, source, same⟩ :=
    wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  refine ⟨view, (decodeExact_view_iff _ _).2 ?_, same⟩
  simpa only [ByteArray.append_empty, ByteArray.size_empty] using source

end Zcash.Transaction.V4
