module

public import Zcash.Pools.Sapling.WireV4.Proofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.SourceBytesProofs
public import Zcash.Transaction.V4.Proofs

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

private theorem append_prepend {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (value : α) :
    writer (leading ++ out) value = leading ++ writer out value := by
  rw [law (leading ++ out), law out, ByteArray.append_assoc]

private theorem appendCounted_prepend {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (values : List α) :
    appendCounted (leading ++ out) writer values = leading ++ appendCounted out writer values := by
  rw [appendCounted_prefix writer _ law (leading ++ out), appendCounted_prefix writer _ law out,
    ByteArray.append_assoc]

private theorem replayBinding {start cursor next : Cursor} {out : ByteArray}
    {present : Bool} {signature : Option Span}
    (replay : AppendReplay start cursor out) (valid : cursor.Valid)
    (source : BindingWireSpec present cursor signature next) :
    AppendReplay start next (appendBinding out (signature.map (·.extract start.bytes))) := by
  apply replay.advance (source.advances valid)
  rw [appendBinding_prefix, ← replay.sameBytes, source.append_reconstruct]

/-- Complete V4 writes preserve every supplied accumulator prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  rcases value with ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, saplingBalance,
    spends, saplingOutputs, joinSplits, authorization, bindingSig⟩
  simp only [append]
  rw [Envelope.append_prefix leading]
  rw [appendCounted_prepend Transparent.Wire.appendInput Transparent.Wire.appendInput_prefix leading
    (Envelope.append ByteArray.empty { version, groupId := some groupId }) inputs]
  rw [appendCounted_prepend Transparent.Wire.appendOutput Transparent.Wire.appendOutput_prefix leading
    (appendCounted (Envelope.append ByteArray.empty { version, groupId := some groupId })
      Transparent.Wire.appendInput inputs) outputs]
  rw [append_prepend Zcash.Encoding.Words.appendUInt32 Zcash.Encoding.Words.appendUInt32_prefix
    leading (appendCounted
      (appendCounted (Envelope.append ByteArray.empty { version, groupId := some groupId })
        Transparent.Wire.appendInput inputs) Transparent.Wire.appendOutput outputs) lockTime]
  rw [append_prepend Zcash.Encoding.Words.appendUInt32 Zcash.Encoding.Words.appendUInt32_prefix
    leading (Zcash.Encoding.Words.appendUInt32
      (appendCounted (appendCounted (Envelope.append ByteArray.empty
        { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
        Transparent.Wire.appendOutput outputs) lockTime) expiryHeight]
  rw [append_prepend appendI64 appendI64_prefix leading
    (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
      (appendCounted (appendCounted (Envelope.append ByteArray.empty
        { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
        Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance]
  rw [appendCounted_prepend Zcash.Pools.Sapling.WireV4.Spend.append
    Zcash.Pools.Sapling.WireV4.Spend.append_prefix leading
    (appendI64 (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
      (appendCounted (appendCounted (Envelope.append ByteArray.empty
        { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
        Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance) spends]
  rw [appendCounted_prepend Zcash.Pools.Sapling.WireV4.Output.append
    Zcash.Pools.Sapling.WireV4.Output.append_prefix leading
    (appendCounted (appendI64 (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
      (appendCounted (appendCounted (Envelope.append ByteArray.empty
        { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
        Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance)
      Zcash.Pools.Sapling.WireV4.Spend.append spends) saplingOutputs]
  rw [appendCounted_prepend Zcash.Pools.Sprout.Groth16Wire.append
    Zcash.Pools.Sprout.Groth16Wire.append_prefix leading
    (appendCounted (appendCounted (appendI64
      (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
        (appendCounted (appendCounted (Envelope.append ByteArray.empty
          { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
          Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance)
      Zcash.Pools.Sapling.WireV4.Spend.append spends)
      Zcash.Pools.Sapling.WireV4.Output.append saplingOutputs) joinSplits]
  rw [append_prepend appendAuthorizationOption appendAuthorizationOption_prefix leading
    (appendCounted (appendCounted (appendCounted (appendI64
      (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
        (appendCounted (appendCounted (Envelope.append ByteArray.empty
          { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
          Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance)
      Zcash.Pools.Sapling.WireV4.Spend.append spends)
      Zcash.Pools.Sapling.WireV4.Output.append saplingOutputs)
      Zcash.Pools.Sprout.Groth16Wire.append joinSplits) authorization]
  exact append_prepend appendBinding appendBinding_prefix leading
    (appendAuthorizationOption (appendCounted (appendCounted (appendCounted (appendI64
      (Zcash.Encoding.Words.appendUInt32 (Zcash.Encoding.Words.appendUInt32
        (appendCounted (appendCounted (Envelope.append ByteArray.empty
          { version, groupId := some groupId }) Transparent.Wire.appendInput inputs)
          Transparent.Wire.appendOutput outputs) lockTime) expiryHeight) saplingBalance)
      Zcash.Pools.Sapling.WireV4.Spend.append spends)
      Zcash.Pools.Sapling.WireV4.Output.append saplingOutputs)
      Zcash.Pools.Sprout.Groth16Wire.append joinSplits) authorization) bindingSig

/-- Re-encoding a V4 source view reproduces its complete original interval,
including the retained envelope, signed balance, opaque Sapling and Groth16
material, and both conditional authorization tails. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  rcases source with ⟨backing, _, _, afterEnvelope, envelope, _, body⟩
  rcases body with ⟨afterInputs, afterOutputs, afterLock, afterExpiry, afterBalance, afterSpends,
    afterSaplingOutputs, afterJoinSplits, afterAuthorization, inputs, outputs, lock, expiryStart,
    expiry, balanceStart, balance, spends, saplingOutputs, joinSplits, authorization, binding⟩
  have outEnvelope : AppendReplay cursor afterEnvelope
      (Envelope.append ByteArray.empty { version := view.version, groupId := some view.groupId }) :=
    (AppendReplay.initial cursor).advance envelope.advances (by
      simpa using envelope.append_reconstruct)
  have outInputs := outEnvelope.counted inputs Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.appendInput
    Transparent.Wire.appendInput_prefix Transparent.Wire.input_append_extract
  have outOutputs := outInputs.counted outputs Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.appendOutput
    Transparent.Wire.appendOutput_prefix Transparent.Wire.output_append_extract
  obtain ⟨_, lockLE, _⟩ := lock.raw_eq_toNat
  have outLock := outOutputs.fixed lockLE.1
    (Zcash.Encoding.Words.appendUInt32_prefix _ _)
    (Zcash.Encoding.Words.appendUInt32_extract_of_spec lock).symm
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have outExpiry := outLock.fixed expiryLE.1
    (Zcash.Encoding.Words.appendUInt32_prefix _ _)
    (Zcash.Encoding.Words.appendUInt32_extract_of_spec expiry).symm
  have outBalance := outExpiry.fixed balance.1 (appendI64_prefix _ _)
    (appendI64_extract_of_spec balance)
  have outSpends := outBalance.counted spends Zcash.Pools.Sapling.WireV4.Spend.elementMinimum
    Zcash.Pools.Sapling.WireV4.Spend.View.materialize Zcash.Pools.Sapling.WireV4.Spend.append
    Zcash.Pools.Sapling.WireV4.Spend.append_prefix
    (fun wire => Zcash.Pools.Sapling.WireV4.Spend.ViewWireSpec.append_reconstruct wire |>.symm)
  have outSaplingOutputs := outSpends.counted saplingOutputs Zcash.Pools.Sapling.WireV4.Output.elementMinimum
    Zcash.Pools.Sapling.WireV4.Output.View.materialize Zcash.Pools.Sapling.WireV4.Output.append
    Zcash.Pools.Sapling.WireV4.Output.append_prefix
    (fun wire => Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec.append_reconstruct wire |>.symm)
  have outJoinSplits := outSaplingOutputs.counted joinSplits Zcash.Pools.Sprout.Groth16Wire.elementMinimum
    Zcash.Pools.Sprout.Groth16Wire.View.materialize Zcash.Pools.Sprout.Groth16Wire.append Zcash.Pools.Sprout.Groth16Wire.append_prefix
    (fun wire => Zcash.Pools.Sprout.Groth16Wire.ViewWireSpec.append_reconstruct wire |>.symm)
  have joinSplitsAdvance := joinSplits.advances Zcash.Pools.Sprout.Groth16Wire.elementMinimum
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorization
  have outAuthorization := outJoinSplits.advance authorizationAdvance
    (appendAuthorizationOption_reconstruct _ cursor.bytes outJoinSplits.sameBytes authorization)
  have outBinding := replayBinding outAuthorization
    (authorizationAdvance.nextValid (joinSplitsAdvance.nextValid joinSplitsAdvance.1)) binding
  simpa only [append, View.materialize, View.bytes, backing] using outBinding.original

end Zcash.Transaction.V4
