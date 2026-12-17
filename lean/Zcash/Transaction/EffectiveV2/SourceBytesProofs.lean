module

public import Zcash.Transaction.EffectiveV2.Proofs
public import Zcash.Pools.Sprout.Wire.SourceBytesProofs
public import Zcash.Transaction.Transparent.Wire.SourceBytesProofs

@[expose] public section

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding
open Zcash.Encoding.Fields
open JoinSplitAuthorization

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

/-- Complete effective-V2 writes preserve an arbitrary accumulator prefix. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  calc
    append leading value = append (leading ++ ByteArray.empty) value := by simp
    _ = leading ++ append ByteArray.empty value := by
      rcases value with ⟨version, inputs, outputs, lockTime, joinSplits, authorization⟩
      cases authorization <;> simp only [append, appendAuthorizationOption,
        append_prepend VersionWord.append VersionWord.append_prefix,
        appendCounted_prepend Transparent.Wire.appendInput Transparent.Wire.appendInput_prefix,
        appendCounted_prepend Transparent.Wire.appendOutput Transparent.Wire.appendOutput_prefix,
        append_prepend Words.appendUInt32 Words.appendUInt32_prefix,
        appendCounted_prepend Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix,
        append_prepend appendAuthorization appendAuthorization_prefix]

/-- Re-encoding reconstructs the entire independently specified transaction,
including the original selector word and any transaction-wide authorization. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨backing, _, _, afterVersion, _, _, _, _, version, _, inputs, outputs, lock, joins, tail⟩ := source
  have outVersion : AppendReplay cursor afterVersion (VersionWord.append ByteArray.empty view.version) :=
    (AppendReplay.initial cursor).fixed version.1.1
      ByteArray.empty_append.symm (VersionWord.source_extract_eq_append _ _ _ version)
  have outInputs := outVersion.counted inputs Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.appendInput
    Transparent.Wire.appendInput_prefix Transparent.Wire.input_append_extract
  have outOutputs := outInputs.counted outputs Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.appendOutput
    Transparent.Wire.appendOutput_prefix Transparent.Wire.output_append_extract
  have lockConsumed := (show ∃ raw, LESpec 4 _ raw _ ∧ view.lockTime = UInt32.ofNat raw from lock)
  obtain ⟨_, lockLE, _⟩ := lockConsumed
  have outLockTime := outOutputs.fixed lockLE.1
    (Words.appendUInt32_prefix _ _) (Words.appendUInt32_extract_of_spec lock).symm
  have outJoins := outLockTime.counted joins Pools.Sprout.Wire.elementMinimum
    Pools.Sprout.Wire.View.materialize Pools.Sprout.Wire.append Pools.Sprout.Wire.append_prefix
    (fun wire => Pools.Sprout.Wire.ViewWireSpec.append_reconstruct wire |>.symm)
  have joinAdvance := joins.advances Pools.Sprout.Wire.elementMinimum
  have final := (outJoins.advance (authorizationOption_advances (joinAdvance.nextValid joinAdvance.1) tail)
    (appendAuthorizationOption_reconstruct _ cursor.bytes outJoins.sameBytes tail)).original
  simpa only [append, View.materialize, View.bytes, backing] using final

end Zcash.Transaction.EffectiveV2
