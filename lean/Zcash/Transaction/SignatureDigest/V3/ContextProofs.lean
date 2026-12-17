module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Words.Proofs
public import Zcash.Transaction.SignatureDigest.V3.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256

/-- The arithmetic source projection is exactly the native low-five-bit mask,
for every raw word, including its high bits. -/
theorem rawBase_mask (word : UInt32) : rawBase word = (word &&& 0x1f).toNat := by
  rw [UInt32.toNat_and]
  change word.toNat % 32 = word.toNat &&& (2 ^ 5 - 1)
  exact (Nat.and_two_pow_sub_one_eq_mod word.toNat 5).symm

/-- The ANYONECANPAY test is exactly the independent bit-seven mask. -/
theorem anyoneCanPay_mask (word : UInt32) :
    anyoneCanPay word = true ↔ (word &&& 0x80).toNat ≠ 0 := by
  rw [anyoneCanPay, decide_eq_true_eq, UInt32.toNat_and]
  change (word.toNat / 128) % 2 = 1 ↔ (word.toNat &&& 128) ≠ 0
  have low : (word.toNat &&& 128) % 128 = 0 := by
    change (word.toNat &&& 128) % (2 ^ 7) = 0
    rw [Nat.and_mod_two_pow]
    change (word.toNat % 128 &&& 0) = 0
    exact Nat.and_zero _
  have high : (word.toNat &&& 128) / 128 = (word.toNat / 128) % 2 := by
    change (word.toNat &&& 128) / (2 ^ 7) = _
    rw [Nat.and_div_two_pow]
    exact Nat.and_one_is_mod _
  have bit := Nat.mod_lt (word.toNat / 128) (by decide : 0 < 2)
  omega

/-- The semantic mask does not restrict the final word: reading the four
little-endian bytes at their fixed offset recovers all 32 input bits. -/
theorem rawHashType_full_word (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) :
    (finalPrefix view context prevouts sequences outputs joinSplits).extract 144 148 =
      appendUInt32 ByteArray.empty context.rawHashType := by
  let suffixStart :=
    let out := appendLE ByteArray.empty 4 view.version.original.toNat
    let out := appendUInt32 out view.groupId
    let out := out.fastAppend prevouts.val
    let out := out.fastAppend sequences.val
    let out := out.fastAppend outputs.val
    let out := out.fastAppend joinSplits.val
    let out := appendUInt32 out view.lockTime
    appendUInt32 out view.expiryHeight
  have size : suffixStart.size = 144 := by
    simp [suffixStart, appendUInt32, appendLE_size, ByteArray.fastAppend_eq,
      prevouts.property, sequences.property, outputs.property, joinSplits.property]
  have withWord : finalPrefix view context prevouts sequences outputs joinSplits =
      suffixStart ++ appendUInt32 ByteArray.empty context.rawHashType :=
    appendUInt32_prefix suffixStart context.rawHashType
  have extracted := ByteArray.extract_append_eq_right (a := suffixStart)
    (b := appendUInt32 ByteArray.empty context.rawHashType)
    (i := suffixStart.size) (j := suffixStart.size + (appendUInt32 ByteArray.empty context.rawHashType).size)
    rfl rfl
  rw [withWord]
  simpa only [size, appendUInt32, appendLE_size, ByteArray.size_empty] using extracted

/-- No output message is built merely to check whether the digest slot is active. -/
theorem outputsActive_eq_isSome (view : Zcash.Transaction.V3.View) (context : Context) :
    outputsActive view context = (selectedOutputMessage view context).isSome := by
  cases noneMode : isNone context.rawHashType <;> cases singleMode : isSingle context.rawHashType <;>
    cases target : context.target with
  | noTransparentInput => simp [outputsActive, selectedOutputMessage, noneMode, singleMode, target]
  | transparent index scriptCode amount =>
    cases selected : view.outputs[index]? <;>
      simp [outputsActive, selectedOutputMessage, noneMode, singleMode, target, selected]

/-- The impossible input index is never changed into a no-input request. -/
theorem plan_refuses_inputIndex (view : Zcash.Transaction.V3.View) (context : Context)
    (index : Nat) (scriptCode : ByteArray) (amount : Int)
    (target : context.target = .transparent index scriptCode amount)
    (outOfRange : view.inputs.length ≤ index) :
    plan view context = .error .inputIndex := by
  simp [plan, bind, Except.bind, checkTarget, target, List.getElem?_eq_none_iff.mpr outOfRange]

/-- An oversized script length is rejected before serializing its CompactSize. -/
theorem plan_refuses_scriptLength (view : Zcash.Transaction.V3.View) (context : Context)
    (index : Nat) (scriptCode : ByteArray) (amount : Int)
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input) (tooLong : maxCompactSize64 < scriptCode.size) :
    plan view context = .error .scriptLength := by
  simp [plan, bind, Except.bind, checkTarget, target, selected, Nat.not_le_of_lt tooLong]

/-- Representability, not MoneyRange, governs the raw helper's signed word. -/
theorem plan_refuses_amount (view : Zcash.Transaction.V3.View) (context : Context)
    (index : Nat) (scriptCode : ByteArray) (amount : Int)
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input) (bounded : scriptCode.size ≤ maxCompactSize64)
    (tooWide : ¬ I64InRange amount) : plan view context = .error .amountRange := by
  simp [plan, bind, Except.bind, checkTarget, target, selected, bounded, tooWide]

/-- Planning cannot return two distinct plans for the same view and context. -/
theorem plan_deterministic {view : Zcash.Transaction.V3.View} {context : Context} {left right : Plan}
    (first : plan view context = .ok left) (second : plan view context = .ok right) : left = right :=
  Except.ok.inj (first.symm.trans second)

end Zcash.Transaction.SignatureDigest.V3
