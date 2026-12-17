module

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.SignatureDigest.V3.SourceBytes
public import Zcash.Transaction.V4.LayoutProofs
public import Zcash.Transaction.V4.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Transaction.JoinSplitAuthorization

/-- The V4 input vector has an independently replayable ordinal occurrence.
This reuses the common V3 ordinal traversal relation rather than defining a
second lookup convention. -/
theorem ViewWireSpec.input_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {input : Zcash.Transaction.Transparent.Wire.InputView}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At input index view.inputs) :
    ∃ afterEnvelope afterInputs afterCount before after,
      CountedSpec Zcash.Transaction.Transparent.Wire.InputWireSpec
        afterEnvelope view.inputs afterInputs ∧
      CompactSize64Spec afterEnvelope view.inputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.InputWireSpec afterCount afterInputs
          view.inputs index input before after := by
  rcases source with ⟨_, _, _, afterEnvelope, _, _, body⟩
  rcases body with ⟨afterInputs, _, _, _, _, _, _, _, _, inputs, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed inputs chosen
  exact ⟨afterEnvelope, afterInputs, afterCount, before, after, inputs, counted, indexed⟩

/-- The V4 output vector has an independently replayable ordinal occurrence. -/
theorem ViewWireSpec.output_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At output index view.outputs) :
    ∃ afterInputs afterOutputs afterCount before after,
      CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec
        afterInputs view.outputs afterOutputs ∧
      CompactSize64Spec afterInputs view.outputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.OutputWireSpec afterCount afterOutputs
          view.outputs index output before after := by
  rcases source with ⟨_, _, _, _, _, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, _, _, _, _, _, _, _, _, outputs, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed outputs chosen
  exact ⟨afterInputs, afterOutputs, afterCount, before, after, outputs, counted, indexed⟩

/-- The V4 Groth16 JoinSplit vector has an independently replayable ordinal occurrence. -/
theorem ViewWireSpec.joinSplit_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {joinSplit : Zcash.Pools.Sprout.Groth16Wire.View}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At joinSplit index view.joinSplits) :
    ∃ afterSaplingOutputs afterJoinSplits afterCount before after,
      CountedSpec Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec
        afterSaplingOutputs view.joinSplits afterJoinSplits ∧
      CompactSize64Spec afterSaplingOutputs view.joinSplits.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec afterCount afterJoinSplits
          view.joinSplits index joinSplit before after := by
  rcases source with ⟨_, _, _, _, _, _, body⟩
  rcases body with ⟨_, _, _, _, _, _, afterSaplingOutputs, afterJoinSplits, _, _, _, _, _, _, _, _, _, _, joinSplits, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed joinSplits chosen
  exact ⟨afterSaplingOutputs, afterJoinSplits, afterCount, before, after, joinSplits, counted, indexed⟩

/-- The V4 Sapling spend vector has an independently replayable ordinal occurrence. -/
theorem ViewWireSpec.saplingSpend_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {spend : Zcash.Pools.Sapling.WireV4.Spend.View}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At spend index view.spends) :
    ∃ afterBalance afterSpends afterCount before after,
      CountedSpec Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec
        afterBalance view.spends afterSpends ∧
      CompactSize64Spec afterBalance view.spends.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec afterCount afterSpends
          view.spends index spend before after := by
  rcases source with ⟨_, _, _, _, _, _, body⟩
  rcases body with ⟨_, _, _, _, afterBalance, afterSpends, _, _, _, _, _, _, _, _, _, _, spends, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed spends chosen
  exact ⟨afterBalance, afterSpends, afterCount, before, after, spends, counted, indexed⟩

/-- The V4 Sapling output vector has an independently replayable ordinal occurrence. -/
theorem ViewWireSpec.saplingOutput_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Pools.Sapling.WireV4.Output.View}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At output index view.saplingOutputs) :
    ∃ afterSpends afterSaplingOutputs afterCount before after,
      CountedSpec Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec
        afterSpends view.saplingOutputs afterSaplingOutputs ∧
      CompactSize64Spec afterSpends view.saplingOutputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec afterCount afterSaplingOutputs
          view.saplingOutputs index output before after := by
  rcases source with ⟨_, _, _, _, _, _, body⟩
  rcases body with ⟨_, _, _, _, _, afterSpends, afterSaplingOutputs, _, _, _, _, _, _, _, _, _, _, saplingOutputs, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed saplingOutputs chosen
  exact ⟨afterSpends, afterSaplingOutputs, afterCount, before, after, saplingOutputs, counted, indexed⟩

/-- A successful V4 input lookup retains its exact ordinal replay, original
backing bytes, and ZIP-143 outpoint and sequence source intervals. -/
theorem ViewWireSpec.input_original_at {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {input : Zcash.Transaction.Transparent.Wire.InputView}
    (chosen : view.inputs[index]? = some input) :
    ∃ afterEnvelope afterInputs afterCount before after afterHash afterIndex afterScript,
      CountedSpec Zcash.Transaction.Transparent.Wire.InputWireSpec
        afterEnvelope view.inputs afterInputs ∧
      CompactSize64Spec afterEnvelope view.inputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.InputWireSpec afterCount afterInputs
          view.inputs index input before after ∧
      Zcash.Transaction.Transparent.Wire.InputWireSpec before input after ∧
      Hash32WireSpec before input.previousOutput.hash afterHash ∧
      UInt32WireSpec afterHash input.previousOutput.index afterIndex ∧
      VarBytesSpec afterIndex input.scriptSig afterScript ∧
      UInt32WireSpec afterScript input.sequence after ∧
      afterEnvelope.bytes = cursor.bytes ∧
      afterInputs.bytes = cursor.bytes ∧
      afterCount.bytes = cursor.bytes ∧
      before.bytes = cursor.bytes ∧
      afterHash.bytes = cursor.bytes ∧
      afterIndex.bytes = cursor.bytes ∧
      afterScript.bytes = cursor.bytes ∧
      after.bytes = cursor.bytes ∧
      before.position ≤ after.position ∧
      input.scriptSig.ValidFor cursor.bytes ∧
      before.position ≤ input.scriptSig.start ∧
      input.scriptSig.stop ≤ after.position ∧
      cursor.bytes.extract before.position afterIndex.position =
        Zcash.Transaction.SignatureDigest.V3.inputOutpointBytes input ∧
      cursor.bytes.extract afterScript.position after.position =
        Zcash.Transaction.SignatureDigest.V3.inputSequenceBytes input := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, _, _, _, _, _, _, _, _, inputs, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed inputs
      (Zcash.Transaction.SignatureDigest.V3.At.of_getElem?_eq_some chosen)
  rcases indexed with ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry,
    trailingSteps⟩
  have interval : before.position ≤ after.position :=
    (Zcash.Transaction.Transparent.Wire.inputWireMinimum entry).position_le
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterCountBytes : afterCount.bytes = cursor.bytes :=
    counted.consumes.bytes_eq.trans afterEnvelopeBytes
  have beforeBytes : before.bytes = cursor.bytes :=
    (steps_preserve_view Zcash.Transaction.Transparent.Wire.inputWireMinimum leadingSteps).1.trans
      afterCountBytes
  have scriptBounds :
      input.scriptSig.ValidFor cursor.bytes ∧
        before.position ≤ input.scriptSig.start ∧ input.scriptSig.stop ≤ after.position := by
    simpa only [beforeBytes] using
      Zcash.Transaction.Transparent.Wire.inputWireSpec_script_bounds entry
  rcases entry.commitment_fields with ⟨afterHash, afterIndex, afterScript, hash, outpointIndex,
    script, sequence, outpoint, sequenceBytes⟩
  rcases hash with ⟨hashRaw, hashLE, hashValue⟩
  rcases outpointIndex with ⟨indexRaw, indexLE, indexValue⟩
  rcases script with ⟨scriptCount, afterScriptCount, compact, scriptBytes⟩
  rcases compact with ⟨compactWidth, canonical, compactConsumes⟩
  rcases sequence with ⟨sequenceRaw, sequenceLE, sequenceValue⟩
  have afterHashBytes : afterHash.bytes = cursor.bytes := hashLE.1.bytes_eq.trans beforeBytes
  have afterIndexBytes : afterIndex.bytes = cursor.bytes := indexLE.1.bytes_eq.trans afterHashBytes
  have afterScriptBytes : afterScript.bytes = cursor.bytes :=
    scriptBytes.1.bytes_eq.trans (compactConsumes.bytes_eq.trans afterIndexBytes)
  have afterBytes : after.bytes = cursor.bytes := sequenceLE.1.bytes_eq.trans afterScriptBytes
  let inputWire : Zcash.Transaction.Transparent.Wire.InputWireSpec before input after :=
    ⟨afterHash, afterIndex, afterScript, ⟨hashRaw, hashLE, hashValue⟩,
      ⟨indexRaw, indexLE, indexValue⟩,
      ⟨scriptCount, afterScriptCount, ⟨compactWidth, canonical, compactConsumes⟩, scriptBytes⟩,
      ⟨sequenceRaw, sequenceLE, sequenceValue⟩⟩
  refine ⟨afterEnvelope, afterInputs, afterCount, before, after, afterHash, afterIndex, afterScript,
    inputs, counted, ⟨leading, suffix, decomposition, prefixLength, leadingSteps,
      inputWire, trailingSteps⟩, inputWire, ⟨hashRaw, hashLE, hashValue⟩,
      ⟨indexRaw, indexLE, indexValue⟩,
      ⟨scriptCount, afterScriptCount, ⟨compactWidth, canonical, compactConsumes⟩, scriptBytes⟩,
      ⟨sequenceRaw, sequenceLE, sequenceValue⟩, afterEnvelopeBytes, afterInputsBytes,
      afterCountBytes, beforeBytes, afterHashBytes, afterIndexBytes, afterScriptBytes, afterBytes,
      interval, scriptBounds.1, scriptBounds.2.1, scriptBounds.2.2, ?_, ?_⟩
  · simpa only [beforeBytes] using outpoint
  · simpa only [beforeBytes] using sequenceBytes

/-- A successful V4 output lookup retains the complete original output
serialization, including its canonical script length and script bytes. -/
theorem ViewWireSpec.output_original_at {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (chosen : view.outputs[index]? = some output) :
    ∃ afterInputs afterOutputs afterCount before after,
      CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec
        afterInputs view.outputs afterOutputs ∧
      CompactSize64Spec afterInputs view.outputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.OutputWireSpec afterCount afterOutputs
          view.outputs index output before after ∧
      Zcash.Transaction.Transparent.Wire.OutputWireSpec before output after ∧
      afterInputs.bytes = cursor.bytes ∧
      afterOutputs.bytes = cursor.bytes ∧
      afterCount.bytes = cursor.bytes ∧
      before.bytes = cursor.bytes ∧
      after.bytes = cursor.bytes ∧
      before.position ≤ after.position ∧
      output.scriptPubKey.ValidFor cursor.bytes ∧
      before.position ≤ output.scriptPubKey.start ∧
      output.scriptPubKey.stop ≤ after.position ∧
      cursor.bytes.extract before.position after.position =
        Zcash.Transaction.Transparent.Wire.appendOutput ByteArray.empty
          (Zcash.Transaction.Transparent.Wire.OutputView.materialize cursor.bytes output) := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, _, _, _, _, _, _, _, inputs, outputs, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed outputs
      (Zcash.Transaction.SignatureDigest.V3.At.of_getElem?_eq_some chosen)
  rcases indexed with ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry,
    trailingSteps⟩
  have interval : before.position ≤ after.position :=
    (Zcash.Transaction.Transparent.Wire.outputWireMinimum entry).position_le
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  have afterCountBytes : afterCount.bytes = cursor.bytes :=
    counted.consumes.bytes_eq.trans afterInputsBytes
  have beforeBytes : before.bytes = cursor.bytes :=
    (steps_preserve_view Zcash.Transaction.Transparent.Wire.outputWireMinimum leadingSteps).1.trans
      afterCountBytes
  have afterBytes : after.bytes = cursor.bytes :=
    (Zcash.Transaction.Transparent.Wire.outputWireMinimum entry).2.1.trans beforeBytes
  have scriptBounds :
      output.scriptPubKey.ValidFor cursor.bytes ∧
        before.position ≤ output.scriptPubKey.start ∧ output.scriptPubKey.stop ≤ after.position := by
    simpa only [beforeBytes] using
      Zcash.Transaction.Transparent.Wire.outputWireSpec_script_bounds entry
  have original := Zcash.Transaction.Transparent.Wire.OutputWireSpec.complete_original entry
  refine ⟨afterInputs, afterOutputs, afterCount, before, after, outputs, counted,
    ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry, trailingSteps⟩,
    entry, afterInputsBytes, afterOutputsBytes, afterCountBytes, beforeBytes, afterBytes, interval,
    scriptBounds.1, scriptBounds.2.1, scriptBounds.2.2, ?_⟩
  simpa only [beforeBytes] using original
/-- A successful V4 JoinSplit lookup retains the complete 1,698-byte Groth16
description at its original source span. -/
theorem ViewWireSpec.joinSplit_original_at {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {joinSplit : Zcash.Pools.Sprout.Groth16Wire.View}
    (chosen : view.joinSplits[index]? = some joinSplit) :
    ∃ afterSaplingOutputs afterJoinSplits afterCount before after,
      CountedSpec Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec
        afterSaplingOutputs view.joinSplits afterJoinSplits ∧
      CompactSize64Spec afterSaplingOutputs view.joinSplits.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec afterCount afterJoinSplits
          view.joinSplits index joinSplit before after ∧
      Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec before joinSplit after ∧
      before.Consumes after Zcash.Pools.Sprout.Groth16Wire.wireBytes ∧
      afterSaplingOutputs.bytes = cursor.bytes ∧
      afterJoinSplits.bytes = cursor.bytes ∧
      afterCount.bytes = cursor.bytes ∧
      before.bytes = cursor.bytes ∧
      after.bytes = cursor.bytes ∧
      joinSplit.span.start = before.position ∧
      joinSplit.span.stop = after.position ∧
      joinSplit.span.ValidFor cursor.bytes ∧
      cursor.bytes.extract before.position after.position =
        Zcash.Pools.Sprout.Groth16Wire.append ByteArray.empty
          (Zcash.Pools.Sprout.Groth16Wire.View.materialize cursor.bytes joinSplit) := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, _, inputs, outputs, lock, _, expiry, _, balance, spends,
    saplingOutputs, joinSplits, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed joinSplits
      (Zcash.Transaction.SignatureDigest.V3.At.of_getElem?_eq_some chosen)
  rcases indexed with ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry,
    trailingSteps⟩
  have consumed := entry.consumes
  have interval : before.position ≤ after.position :=
    (Zcash.Pools.Sprout.Groth16Wire.elementMinimum entry).position_le
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans afterBalanceBytes
  have afterSaplingOutputsBytes : afterSaplingOutputs.bytes = cursor.bytes :=
    (saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans
      afterSpendsBytes
  have afterJoinSplitsBytes : afterJoinSplits.bytes = cursor.bytes :=
    (joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum).2.1.trans
      afterSaplingOutputsBytes
  have afterCountBytes : afterCount.bytes = cursor.bytes :=
    counted.consumes.bytes_eq.trans afterSaplingOutputsBytes
  have beforeBytes : before.bytes = cursor.bytes :=
    (steps_preserve_view Zcash.Pools.Sprout.Groth16Wire.elementMinimum leadingSteps).1.trans
      afterCountBytes
  have afterBytes : after.bytes = cursor.bytes :=
    (Zcash.Pools.Sprout.Groth16Wire.elementMinimum entry).2.1.trans beforeBytes
  have spanValidBefore : joinSplit.span.ValidFor before.bytes := by
    constructor
    · rw [entry.1, entry.2.1]
      exact interval
    · rw [entry.2.1]
      exact Nat.le_trans consumed.2.2 consumed.1.2
  have spanValid : joinSplit.span.ValidFor cursor.bytes := by
    simpa only [beforeBytes] using spanValidBefore
  have original :
      Zcash.Pools.Sprout.Groth16Wire.append ByteArray.empty
          (Zcash.Pools.Sprout.Groth16Wire.View.materialize before.bytes joinSplit) =
        before.bytes.extract before.position after.position :=
    Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec.append_reconstruct entry
  refine ⟨afterSaplingOutputs, afterJoinSplits, afterCount, before, after, joinSplits, counted,
    ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry, trailingSteps⟩,
    entry, consumed, afterSaplingOutputsBytes, afterJoinSplitsBytes, afterCountBytes, beforeBytes,
    afterBytes, entry.1, entry.2.1, spanValid, ?_⟩
  rw [beforeBytes] at original
  exact original.symm
/-- A successful Sapling-spend lookup retains the 320-byte ZIP-243 committed
prefix, ending after the proof and before `spendAuthSig`. -/
theorem ViewWireSpec.saplingSpend_original_at {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {spend : Zcash.Pools.Sapling.WireV4.Spend.View}
    (chosen : view.spends[index]? = some spend) :
    ∃ afterBalance afterSpends afterCount before after afterCv afterAnchor afterNullifier afterRk
      afterProof,
      CountedSpec Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec
        afterBalance view.spends afterSpends ∧
      CompactSize64Spec afterBalance view.spends.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec afterCount afterSpends
          view.spends index spend before after ∧
      Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec before spend after ∧
      Hash32WireSpec before spend.cv afterCv ∧
      Hash32WireSpec afterCv spend.anchor afterAnchor ∧
      Hash32WireSpec afterAnchor spend.nullifier afterNullifier ∧
      Hash32WireSpec afterNullifier spend.rk afterRk ∧
      BytesSpec Zcash.Pools.Sapling.WireV4.Spend.proofBytes afterRk spend.proofSpan afterProof ∧
      BytesSpec Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes afterProof
        spend.spendAuthSigSpan after ∧
      before.Consumes after Zcash.Pools.Sapling.WireV4.Spend.wireBytes ∧
      afterBalance.bytes = cursor.bytes ∧
      afterSpends.bytes = cursor.bytes ∧
      afterCount.bytes = cursor.bytes ∧
      before.bytes = cursor.bytes ∧
      afterCv.bytes = cursor.bytes ∧
      afterAnchor.bytes = cursor.bytes ∧
      afterNullifier.bytes = cursor.bytes ∧
      afterRk.bytes = cursor.bytes ∧
      afterProof.bytes = cursor.bytes ∧
      after.bytes = cursor.bytes ∧
      spend.proofSpan.ValidFor cursor.bytes ∧
      spend.spendAuthSigSpan.ValidFor cursor.bytes ∧
      afterProof.position = before.position + 320 ∧
      cursor.bytes.extract before.position afterProof.position =
        spend.cv.toWireBytes ++ spend.anchor.toWireBytes ++ spend.nullifier.toWireBytes ++
          spend.rk.toWireBytes ++ spend.proofSpan.extract cursor.bytes := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    _, _, _, inputs, outputs, lock, _, expiry, _, balance, spends, _, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed spends
      (Zcash.Transaction.SignatureDigest.V3.At.of_getElem?_eq_some chosen)
  rcases indexed with ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry,
    trailingSteps⟩
  rcases entry with ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk, afterProof,
    cv, anchor, nullifier, rk, proof, spendAuthSig⟩
  rcases cv with ⟨cvRaw, cvLE, cvValue⟩
  rcases anchor with ⟨anchorRaw, anchorLE, anchorValue⟩
  rcases nullifier with ⟨nullifierRaw, nullifierLE, nullifierValue⟩
  rcases rk with ⟨rkRaw, rkLE, rkValue⟩
  let spendWire : Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec before spend after :=
    ⟨spanStart, spanStop, afterCv, afterAnchor, afterNullifier, afterRk, afterProof,
      ⟨cvRaw, cvLE, cvValue⟩, ⟨anchorRaw, anchorLE, anchorValue⟩,
      ⟨nullifierRaw, nullifierLE, nullifierValue⟩, ⟨rkRaw, rkLE, rkValue⟩, proof, spendAuthSig⟩
  have consumed := spendWire.consumes
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans afterBalanceBytes
  have afterCountBytes : afterCount.bytes = cursor.bytes :=
    counted.consumes.bytes_eq.trans afterBalanceBytes
  have beforeBytes : before.bytes = cursor.bytes :=
    (steps_preserve_view Zcash.Pools.Sapling.WireV4.Spend.elementMinimum leadingSteps).1.trans
      afterCountBytes
  have afterCvBytes : afterCv.bytes = cursor.bytes := cvLE.1.bytes_eq.trans beforeBytes
  have afterAnchorBytes : afterAnchor.bytes = cursor.bytes :=
    anchorLE.1.bytes_eq.trans afterCvBytes
  have afterNullifierBytes : afterNullifier.bytes = cursor.bytes :=
    nullifierLE.1.bytes_eq.trans afterAnchorBytes
  have afterRkBytes : afterRk.bytes = cursor.bytes := rkLE.1.bytes_eq.trans afterNullifierBytes
  have afterProofBytes : afterProof.bytes = cursor.bytes := proof.1.bytes_eq.trans afterRkBytes
  have afterBytes : after.bytes = cursor.bytes := spendAuthSig.1.bytes_eq.trans afterProofBytes
  have proofValid : spend.proofSpan.ValidFor cursor.bytes := by
    simpa only [afterRkBytes] using bytesSpec_span_valid proof
  have signatureValid : spend.spendAuthSigSpan.ValidFor cursor.bytes := by
    simpa only [afterProofBytes] using bytesSpec_span_valid spendAuthSig
  have offsets := spendWire.fixedOffsets
  have proofEnd : afterProof.position = before.position + 320 := by
    rw [← proof.2.2]
    exact offsets.2.1
  have cvOriginal :
      before.bytes.extract before.position afterCv.position = spend.cv.toWireBytes :=
    Hash32WireSpec.source_extract_eq_toWireBytes ⟨cvRaw, cvLE, cvValue⟩
  have anchorOriginal :
      before.bytes.extract afterCv.position afterAnchor.position = spend.anchor.toWireBytes := by
    simpa only [cvLE.1.bytes_eq] using
      (Hash32WireSpec.source_extract_eq_toWireBytes ⟨anchorRaw, anchorLE, anchorValue⟩)
  have nullifierOriginal :
      before.bytes.extract afterAnchor.position afterNullifier.position = spend.nullifier.toWireBytes := by
    simpa only [anchorLE.1.bytes_eq, cvLE.1.bytes_eq] using
      (Hash32WireSpec.source_extract_eq_toWireBytes ⟨nullifierRaw, nullifierLE, nullifierValue⟩)
  have rkOriginal :
      before.bytes.extract afterNullifier.position afterRk.position = spend.rk.toWireBytes := by
    simpa only [nullifierLE.1.bytes_eq, anchorLE.1.bytes_eq, cvLE.1.bytes_eq] using
      (Hash32WireSpec.source_extract_eq_toWireBytes ⟨rkRaw, rkLE, rkValue⟩)
  have proofOriginal :
      before.bytes.extract afterRk.position afterProof.position =
        spend.proofSpan.extract before.bytes := by
    simpa only [rkLE.1.bytes_eq, nullifierLE.1.bytes_eq, anchorLE.1.bytes_eq, cvLE.1.bytes_eq] using
      (bytesSpec_extract proof).symm
  have cvPosition := cvLE.1.position_eq
  have anchorPosition := anchorLE.1.position_eq
  have nullifierPosition := nullifierLE.1.position_eq
  have rkPosition := rkLE.1.position_eq
  have proofPosition := proof.1.position_eq
  have cvToProof : afterCv.position ≤ afterProof.position := by omega
  have anchorToProof : afterAnchor.position ≤ afterProof.position := by omega
  have nullifierToProof : afterNullifier.position ≤ afterProof.position := by omega
  have rkToProof : afterRk.position ≤ afterProof.position := by omega
  have prefixOriginal :
      before.bytes.extract before.position afterProof.position =
        spend.cv.toWireBytes ++ spend.anchor.toWireBytes ++ spend.nullifier.toWireBytes ++
          spend.rk.toWireBytes ++ spend.proofSpan.extract before.bytes := by
    calc
      before.bytes.extract before.position afterProof.position =
          before.bytes.extract before.position afterCv.position ++
            before.bytes.extract afterCv.position afterProof.position :=
        ByteArray.extract_eq_extract_append_extract afterCv.position cvLE.1.advances.position_le cvToProof
      _ = before.bytes.extract before.position afterCv.position ++
            (before.bytes.extract afterCv.position afterAnchor.position ++
              before.bytes.extract afterAnchor.position afterProof.position) := by
        rw [ByteArray.extract_eq_extract_append_extract afterAnchor.position
          anchorLE.1.advances.position_le anchorToProof]
      _ = before.bytes.extract before.position afterCv.position ++
            (before.bytes.extract afterCv.position afterAnchor.position ++
              (before.bytes.extract afterAnchor.position afterNullifier.position ++
                before.bytes.extract afterNullifier.position afterProof.position)) := by
        rw [ByteArray.extract_eq_extract_append_extract afterNullifier.position
          nullifierLE.1.advances.position_le nullifierToProof]
      _ = before.bytes.extract before.position afterCv.position ++
            (before.bytes.extract afterCv.position afterAnchor.position ++
              (before.bytes.extract afterAnchor.position afterNullifier.position ++
                (before.bytes.extract afterNullifier.position afterRk.position ++
                  before.bytes.extract afterRk.position afterProof.position))) := by
        rw [ByteArray.extract_eq_extract_append_extract afterRk.position
          rkLE.1.advances.position_le rkToProof]
      _ = spend.cv.toWireBytes ++ spend.anchor.toWireBytes ++ spend.nullifier.toWireBytes ++
            spend.rk.toWireBytes ++ spend.proofSpan.extract before.bytes := by
        rw [cvOriginal, anchorOriginal, nullifierOriginal, rkOriginal, proofOriginal]
        simp only [ByteArray.append_assoc]
  refine ⟨afterBalance, afterSpends, afterCount, before, after, afterCv, afterAnchor, afterNullifier,
    afterRk, afterProof, spends, counted,
    ⟨leading, suffix, decomposition, prefixLength, leadingSteps, spendWire, trailingSteps⟩,
    spendWire, ⟨cvRaw, cvLE, cvValue⟩, ⟨anchorRaw, anchorLE, anchorValue⟩,
    ⟨nullifierRaw, nullifierLE, nullifierValue⟩, ⟨rkRaw, rkLE, rkValue⟩, proof, spendAuthSig,
    consumed, afterBalanceBytes, afterSpendsBytes, afterCountBytes, beforeBytes, afterCvBytes,
    afterAnchorBytes, afterNullifierBytes, afterRkBytes, afterProofBytes, afterBytes, proofValid,
    signatureValid, proofEnd, ?_⟩
  rw [← beforeBytes]
  exact prefixOriginal
/-- A successful Sapling-output lookup retains all 948 original description
bytes, including both ciphertexts and the Groth16 proof. -/
theorem ViewWireSpec.saplingOutput_original_at {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Pools.Sapling.WireV4.Output.View}
    (chosen : view.saplingOutputs[index]? = some output) :
    ∃ afterSpends afterSaplingOutputs afterCount before after,
      CountedSpec Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec
        afterSpends view.saplingOutputs afterSaplingOutputs ∧
      CompactSize64Spec afterSpends view.saplingOutputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec afterCount afterSaplingOutputs
          view.saplingOutputs index output before after ∧
      Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec before output after ∧
      before.Consumes after Zcash.Pools.Sapling.WireV4.Output.wireBytes ∧
      afterSpends.bytes = cursor.bytes ∧
      afterSaplingOutputs.bytes = cursor.bytes ∧
      afterCount.bytes = cursor.bytes ∧
      before.bytes = cursor.bytes ∧
      after.bytes = cursor.bytes ∧
      output.encCiphertextSpan.ValidFor cursor.bytes ∧
      output.outCiphertextSpan.ValidFor cursor.bytes ∧
      output.proofSpan.ValidFor cursor.bytes ∧
      cursor.bytes.extract before.position after.position =
        Zcash.Pools.Sapling.WireV4.Output.append ByteArray.empty
          (Zcash.Pools.Sapling.WireV4.Output.View.materialize cursor.bytes output) := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, _, _, inputs, outputs, lock, _, expiry, _, balance, spends,
    saplingOutputs, _, _, _⟩
  obtain ⟨afterCount, before, after, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed saplingOutputs
      (Zcash.Transaction.SignatureDigest.V3.At.of_getElem?_eq_some chosen)
  rcases indexed with ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry,
    trailingSteps⟩
  have consumed := entry.consumes
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans afterBalanceBytes
  have afterSaplingOutputsBytes : afterSaplingOutputs.bytes = cursor.bytes :=
    (saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans
      afterSpendsBytes
  have afterCountBytes : afterCount.bytes = cursor.bytes :=
    counted.consumes.bytes_eq.trans afterSpendsBytes
  have beforeBytes : before.bytes = cursor.bytes :=
    (steps_preserve_view Zcash.Pools.Sapling.WireV4.Output.elementMinimum leadingSteps).1.trans
      afterCountBytes
  have afterBytes : after.bytes = cursor.bytes :=
    (Zcash.Pools.Sapling.WireV4.Output.elementMinimum entry).2.1.trans beforeBytes
  have opaqueValid :
      output.encCiphertextSpan.ValidFor before.bytes ∧
        output.outCiphertextSpan.ValidFor before.bytes ∧ output.proofSpan.ValidFor before.bytes :=
    Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec.opaqueSpansValid entry
  have original :
      Zcash.Pools.Sapling.WireV4.Output.append ByteArray.empty
          (Zcash.Pools.Sapling.WireV4.Output.View.materialize before.bytes output) =
        before.bytes.extract before.position after.position :=
    Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec.append_reconstruct entry
  refine ⟨afterSpends, afterSaplingOutputs, afterCount, before, after, saplingOutputs, counted,
    ⟨leading, suffix, decomposition, prefixLength, leadingSteps, entry, trailingSteps⟩,
    entry, consumed, afterSpendsBytes, afterSaplingOutputsBytes, afterCountBytes, beforeBytes,
    afterBytes, ?_, ?_, ?_, ?_⟩
  · simpa only [beforeBytes] using opaqueValid.1
  · simpa only [beforeBytes] using opaqueValid.2.1
  · simpa only [beforeBytes] using opaqueValid.2.2
  · rw [beforeBytes] at original
    exact original.symm
/-- The signed V4 `valueBalance` is retained as its original eight-byte
little-endian source slice, independently of the presence of Sapling actions. -/
theorem ViewWireSpec.valueBalance_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    ∃ afterExpiry afterBalance,
      I64Spec afterExpiry view.saplingBalance afterBalance ∧
      afterExpiry.bytes = cursor.bytes ∧
      afterBalance.bytes = cursor.bytes ∧
      view.balanceSpan = ⟨afterExpiry.position, afterBalance.position⟩ ∧
      view.balanceSpan.ValidFor cursor.bytes ∧
      afterBalance.position = afterExpiry.position + 8 ∧
      cursor.bytes.extract afterExpiry.position afterBalance.position =
        appendI64 ByteArray.empty view.saplingBalance := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, _, _, _, _,
    inputs, outputs, lock, _, expiry, balanceStart, balance, _, _, _, _, _⟩
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have balanceSpan : view.balanceSpan = ⟨afterExpiry.position, afterBalance.position⟩ := by
    simp only [View.balanceSpan, balanceStart, balance.1.position_eq]
  have balanceValid : view.balanceSpan.ValidFor cursor.bytes := by
    rw [balanceSpan]
    constructor
    · exact balance.1.advances.position_le
    · simpa only [afterExpiryBytes] using Nat.le_trans balance.1.2.2 balance.1.1.2
  have balancePosition : afterBalance.position = afterExpiry.position + 8 := balance.1.position_eq
  refine ⟨afterExpiry, afterBalance, balance, afterExpiryBytes, afterBalanceBytes, balanceSpan,
    balanceValid, balancePosition, ?_⟩
  calc
    cursor.bytes.extract afterExpiry.position afterBalance.position =
        afterExpiry.bytes.extract afterExpiry.position afterBalance.position := by
      rw [afterExpiryBytes]
    _ = appendI64 ByteArray.empty view.saplingBalance :=
      appendI64_extract_of_spec balance
/-- V4 final scalars retain their original source words in wire order.  The
signed balance slice is not synthesized from the Sapling vectors. -/
theorem ViewWireSpec.raw_scalar_bytes {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    ∃ afterVersion afterEnvelope afterOutputs afterLock afterExpiry afterBalance,
      Zcash.Transaction.VersionWord.WireSpec cursor view.version afterVersion ∧
      UInt32WireSpec afterVersion view.groupId afterEnvelope ∧
      UInt32WireSpec afterOutputs view.lockTime afterLock ∧
      UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
      I64Spec afterExpiry view.saplingBalance afterBalance ∧
      afterVersion.bytes = cursor.bytes ∧
      afterEnvelope.bytes = cursor.bytes ∧
      afterOutputs.bytes = cursor.bytes ∧
      afterLock.bytes = cursor.bytes ∧
      afterExpiry.bytes = cursor.bytes ∧
      afterBalance.bytes = cursor.bytes ∧
      afterVersion.position ≤ afterEnvelope.position ∧
      afterEnvelope.position ≤ afterOutputs.position ∧
      afterOutputs.position ≤ afterLock.position ∧
      afterLock.position ≤ afterExpiry.position ∧
      afterExpiry.position ≤ afterBalance.position ∧
      cursor.bytes.extract cursor.position afterVersion.position =
        Zcash.Transaction.VersionWord.append ByteArray.empty view.version ∧
      cursor.bytes.extract afterVersion.position afterEnvelope.position =
        appendUInt32 ByteArray.empty view.groupId ∧
      cursor.bytes.extract afterOutputs.position afterLock.position =
        appendUInt32 ByteArray.empty view.lockTime ∧
      cursor.bytes.extract afterLock.position afterExpiry.position =
        appendUInt32 ByteArray.empty view.expiryHeight ∧
      cursor.bytes.extract afterExpiry.position afterBalance.position =
        appendI64 ByteArray.empty view.saplingBalance := by
  rcases source with ⟨_, _, _, afterEnvelope, envelope, selected, body⟩
  rcases envelope with ⟨_, _, afterVersion, version, group⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, _, _, _, _,
    inputs, outputs, lock, _, expiry, _, balance, _, _, _, _, _⟩
  have groupSpec : UInt32WireSpec afterVersion view.groupId afterEnvelope := by
    simpa [Zcash.Transaction.Envelope.GroupWireSpec, selected.1] using group
  obtain ⟨_, groupLE, _⟩ := groupSpec.raw_eq_toNat
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := version.1.1.bytes_eq
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes :=
    groupLE.1.bytes_eq.trans afterVersionBytes
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have versionToEnvelope : afterVersion.position ≤ afterEnvelope.position :=
    groupLE.1.advances.position_le
  have envelopeToOutputs : afterEnvelope.position ≤ afterOutputs.position :=
    Nat.le_trans (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).position_le
      (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).position_le
  have outputsToLock : afterOutputs.position ≤ afterLock.position := lockLE.1.advances.position_le
  have lockToExpiry : afterLock.position ≤ afterExpiry.position := expiryLE.1.advances.position_le
  have expiryToBalance : afterExpiry.position ≤ afterBalance.position :=
    balance.1.advances.position_le
  refine ⟨afterVersion, afterEnvelope, afterOutputs, afterLock, afterExpiry, afterBalance, version,
    groupSpec, lock, expiry, balance, afterVersionBytes, afterEnvelopeBytes, afterOutputsBytes,
    afterLockBytes, afterExpiryBytes, afterBalanceBytes, versionToEnvelope, envelopeToOutputs,
    outputsToLock, lockToExpiry, expiryToBalance, ?_, ?_, ?_, ?_, ?_⟩
  · exact Zcash.Transaction.VersionWord.source_extract_eq_append _ _ _ version
  · calc
      cursor.bytes.extract afterVersion.position afterEnvelope.position =
          afterVersion.bytes.extract afterVersion.position afterEnvelope.position := by
        rw [afterVersionBytes]
      _ = appendUInt32 ByteArray.empty view.groupId :=
        (appendUInt32_extract_of_spec groupSpec).symm
  · calc
      cursor.bytes.extract afterOutputs.position afterLock.position =
          afterOutputs.bytes.extract afterOutputs.position afterLock.position := by
        rw [afterOutputsBytes]
      _ = appendUInt32 ByteArray.empty view.lockTime :=
        (appendUInt32_extract_of_spec lock).symm
  · calc
      cursor.bytes.extract afterLock.position afterExpiry.position =
          afterLock.bytes.extract afterLock.position afterExpiry.position := by
        rw [afterLockBytes]
      _ = appendUInt32 ByteArray.empty view.expiryHeight :=
        (appendUInt32_extract_of_spec expiry).symm
  · calc
      cursor.bytes.extract afterExpiry.position afterBalance.position =
          afterExpiry.bytes.extract afterExpiry.position afterBalance.position := by
        rw [afterExpiryBytes]
      _ = appendI64 ByteArray.empty view.saplingBalance :=
        appendI64_extract_of_spec balance
/-- A present V4 JoinSplit authorization supplies exactly one transaction-level
public key after all JoinSplit descriptions. -/
theorem ViewWireSpec.joinSplit_public_key_source {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (present : view.authorization.isSome) :
    ∃ authorization afterJoinSplits afterPublicKey afterAuthorization,
      view.authorization = some authorization ∧
      view.joinSplits ≠ [] ∧
      AuthorizationWireSpec afterJoinSplits authorization afterAuthorization ∧
      BytesSpec 32 afterJoinSplits authorization.publicKey afterPublicKey ∧
      afterJoinSplits.bytes = cursor.bytes ∧
      afterPublicKey.bytes = cursor.bytes ∧
      authorization.publicKey.ValidFor cursor.bytes ∧
      authorization.publicKey.extract cursor.bytes =
        cursor.bytes.extract afterJoinSplits.position afterPublicKey.position := by
  have nonempty : view.joinSplits ≠ [] := source.authorization_iff_nonempty.mp present
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, afterAuthorization, inputs, outputs, lock, _, expiry, _,
    balance, spends, saplingOutputs, joinSplits, authorizationSpec, _⟩
  cases authorizationEq : view.authorization with
  | none => simp [authorizationEq] at present
  | some authorization =>
      have tailWire : AuthorizationWireSpec afterJoinSplits authorization afterAuthorization := by
        cases joinsEq : view.joinSplits with
        | nil => exact False.elim (nonempty joinsEq)
        | cons joinSplit joinSplits =>
            simpa [AuthorizationOptionWireSpec, joinsEq, authorizationEq] using authorizationSpec
      obtain ⟨afterPublicKey, publicKey, signature⟩ := tailWire
      have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
      have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
        (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans
          afterEnvelopeBytes
      have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
        (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans
          afterInputsBytes
      obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
      have afterLockBytes : afterLock.bytes = cursor.bytes :=
        lockLE.1.bytes_eq.trans afterOutputsBytes
      obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
      have afterExpiryBytes : afterExpiry.bytes = cursor.bytes :=
        expiryLE.1.bytes_eq.trans afterLockBytes
      have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
        balance.1.bytes_eq.trans afterExpiryBytes
      have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
        (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans
          afterBalanceBytes
      have afterSaplingOutputsBytes : afterSaplingOutputs.bytes = cursor.bytes :=
        (saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans
          afterSpendsBytes
      have afterJoinSplitsBytes : afterJoinSplits.bytes = cursor.bytes :=
        (joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum).2.1.trans
          afterSaplingOutputsBytes
      have afterPublicKeyBytes : afterPublicKey.bytes = cursor.bytes :=
        publicKey.1.bytes_eq.trans afterJoinSplitsBytes
      have keyValid : authorization.publicKey.ValidFor cursor.bytes := by
        simpa only [afterJoinSplitsBytes] using bytesSpec_span_valid publicKey
      refine ⟨authorization, afterJoinSplits, afterPublicKey, afterAuthorization, rfl,
        nonempty, ⟨afterPublicKey, publicKey, signature⟩, publicKey, afterJoinSplitsBytes,
        afterPublicKeyBytes, keyValid, ?_⟩
      calc
        authorization.publicKey.extract cursor.bytes =
            authorization.publicKey.extract afterJoinSplits.bytes := by rw [afterJoinSplitsBytes]
        _ = afterJoinSplits.bytes.extract afterJoinSplits.position afterPublicKey.position :=
          bytesSpec_extract publicKey
        _ = cursor.bytes.extract afterJoinSplits.position afterPublicKey.position := by
          rw [afterJoinSplitsBytes]
/-- The V4 binding signature source is present exactly for a nonempty Sapling
action vector; when present its span is the final original 64-byte interval. -/
theorem ViewWireSpec.binding_source {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    ∃ afterAuthorization,
      BindingWireSpec (decide (view.spends.length + view.saplingOutputs.length ≠ 0))
        afterAuthorization view.bindingSig next ∧
      afterAuthorization.bytes = cursor.bytes ∧
      (view.bindingSig.isSome ↔ 0 < view.spends.length + view.saplingOutputs.length) ∧
      ∀ signature, view.bindingSig = some signature →
        signature.ValidFor cursor.bytes ∧ signature.stop = next.position ∧
          signature.extract cursor.bytes =
            cursor.bytes.extract afterAuthorization.position next.position := by
  have present := source.binding_iff_nonempty
  rcases source with ⟨_, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, afterAuthorization, inputs, outputs, lock, _, expiry, _,
    balance, spends, saplingOutputs, joinSplits, authorization, binding⟩
  have afterEnvelopeBytes : afterEnvelope.bytes = cursor.bytes := envelope.advances.2.1
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans
      afterEnvelopeBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans
      afterInputsBytes
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have afterExpiryBytes : afterExpiry.bytes = cursor.bytes :=
    expiryLE.1.bytes_eq.trans afterLockBytes
  have afterBalanceBytes : afterBalance.bytes = cursor.bytes :=
    balance.1.bytes_eq.trans afterExpiryBytes
  have afterSpendsBytes : afterSpends.bytes = cursor.bytes :=
    (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1.trans
      afterBalanceBytes
  have afterSaplingOutputsBytes : afterSaplingOutputs.bytes = cursor.bytes :=
    (saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum).2.1.trans
      afterSpendsBytes
  have afterJoinSplitsBytes : afterJoinSplits.bytes = cursor.bytes :=
    (joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum).2.1.trans
      afterSaplingOutputsBytes
  have joinSplitsAdvance := joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorization
  have afterAuthorizationBytes : afterAuthorization.bytes = cursor.bytes :=
    authorizationAdvance.2.1.trans afterJoinSplitsBytes
  refine ⟨afterAuthorization, binding, afterAuthorizationBytes, present, ?_⟩
  intro signature isPresent
  have signatureWire : BytesSpec 64 afterAuthorization signature next := by
    have required := binding.present_iff
    simp only [isPresent, Option.isSome_some] at required
    simpa only [BindingWireSpec, isPresent, ← required] using binding
  have signatureValid : signature.ValidFor cursor.bytes := by
    simpa only [afterAuthorizationBytes] using bytesSpec_span_valid signatureWire
  refine ⟨signatureValid, signatureWire.2.2, ?_⟩
  calc
    signature.extract cursor.bytes = signature.extract afterAuthorization.bytes := by
      rw [afterAuthorizationBytes]
    _ = afterAuthorization.bytes.extract afterAuthorization.position next.position :=
      bytesSpec_extract signatureWire
    _ = cursor.bytes.extract afterAuthorization.position next.position := by
      rw [afterAuthorizationBytes]
end Zcash.Transaction.V4
