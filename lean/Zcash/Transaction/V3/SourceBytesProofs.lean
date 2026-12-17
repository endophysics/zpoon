module

public import Zcash.Pools.Sprout.Wire.SourceBytesProofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.SourceBytesProofs
public import Zcash.Transaction.V3.Proofs

@[expose] public section

namespace Zcash.Transaction.V3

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

/-- Complete V3 writes preserve every supplied accumulator prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  calc
    append leading value = append (leading ++ ByteArray.empty) value := by simp
    _ = leading ++ append ByteArray.empty value := by
      rcases value with ⟨version, groupId, inputs, outputs, lockTime, expiryHeight, joinSplits,
        authorization⟩
      cases authorization <;> simp only [append, appendAuthorizationOption,
        append_prepend Envelope.append Envelope.append_prefix,
        appendCounted_prepend Transparent.Wire.appendInput Transparent.Wire.appendInput_prefix,
        appendCounted_prepend Transparent.Wire.appendOutput Transparent.Wire.appendOutput_prefix,
        append_prepend Words.appendUInt32 Words.appendUInt32_prefix,
        appendCounted_prepend Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix,
        append_prepend appendAuthorization appendAuthorization_prefix]

/-- Re-encoding a V3 source view reproduces its complete original interval,
including the original flagged word, group identifier, expiry field, opaque
JoinSplit bytes, and conditional authorization. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨backing, _, _, afterVersion, afterGroup, _, _, afterLock, afterExpiry, _, version,
    group, selected, inputs, outputs, lock, expiryStart, expiry, joins, tail⟩ := source
  have envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterGroup.position⟩, ⟨view.version, some view.groupId⟩⟩ afterGroup := by
    refine ⟨rfl, rfl, afterVersion, version, ?_⟩
    rcases selected with ⟨flagged, raw, groupEq⟩
    simpa [Envelope.GroupWireSpec, flagged] using group
  have outEnvelope : AppendReplay cursor afterGroup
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
    (Words.appendUInt32_prefix _ _) (Words.appendUInt32_extract_of_spec lock).symm
  obtain ⟨_, expiryLE, _⟩ := expiry.raw_eq_toNat
  have outExpiry := outLock.fixed expiryLE.1
    (Words.appendUInt32_prefix _ _) (Words.appendUInt32_extract_of_spec expiry).symm
  have outJoins := outExpiry.counted joins Pools.Sprout.Wire.elementMinimum
    Pools.Sprout.Wire.View.materialize Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix
    (fun wire => Pools.Sprout.Wire.ViewWireSpec.append_reconstruct wire |>.symm)
  have joinsAdvance := joins.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have final := (outJoins.advance
    (authorizationOption_advances (joinsAdvance.nextValid joinsAdvance.1) tail)
    (appendAuthorizationOption_reconstruct _ cursor.bytes outJoins.sameBytes tail)).original
  simpa only [append, View.materialize, View.bytes, backing] using final

end Zcash.Transaction.V3
