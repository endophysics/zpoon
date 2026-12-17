module

public import Zcash.Transaction.V7.Coinbase.Raw
public import Zcash.Transaction.V7.Coinbase.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded.Laws

private theorem counted_iff {α width} {read : Cursor → Except DecodeError (α × Cursor)}
    {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (c : Cursor) (xs : List α) (n : Cursor) :
    readCounted width c.remaining read c = .ok (xs,n) ↔ CountedSpec R c xs n := by
  constructor
  · intro h
    exact (readCounted_sound _ _ _ _ law c xs n h).1
  · intro h
    have bound := Nat.le_trans (countedSpec_le_remaining_div pos lower h)
      (Nat.div_le_self c.remaining width)
    exact (readCounted_iff _ _ _ _ law pos lower c xs n bound).mpr h

theorem readRaw_iff (c : Cursor) (v : View) (n : Cursor) :
    readRaw c = .ok (v,n) ↔
      ∃ a b d e f subsidy, LESpec 4 c v.height a ∧ LESpec 8 a subsidy b ∧
        v.subsidy = Int.ofNat subsidy ∧ CountedSpec DepositSpec b v.deposits d ∧
        VarBytesSpec d v.minerData e ∧ CountedSpec SignalSpec e v.signals f ∧
        TailSpec f v.signals v.pollDigest n := by
  rcases v with ⟨height, subsidy, deposits, data, signals, digest⟩
  simp only [readRaw, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, View.mk.injEq,
    readLE_iff, readVarBytes_iff,
    counted_iff readDeposit_iff (by decide : 0 < 9) depositMinimum,
    counted_iff readSignal_iff (by decide : 0 < 2) signalMinimum, readTail_iff]
  constructor
  · rintro ⟨_, a, h, _, b, k, _, d, hd, _, e, he, _, f, hf,
      _, _, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨a, b, d, e, f, _, h, k, rfl, hd, he, hf, ht⟩
  · rintro ⟨a, b, d, e, f, amount, h, k, rfl, hd, he, hf, ht⟩
    exact ⟨_, a, h, amount, b, k, deposits, d, hd, data, e, he,
      signals, f, hf, digest, n, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem decodeRaw_iff (c : Cursor) (v : View) : decodeRaw c = some v ↔ RawSource c v := by
  unfold RawSource
  rw [← readRaw_iff]
  unfold decodeRaw
  cases h : readRaw c with
  | error err => simp [Except.toOption, bind, Option.bind]
  | ok pair =>
    rcases pair with ⟨x,n⟩
    simp only [Except.toOption, bind, Option.bind]
    by_cases cond : n = {c with position := c.limit}
    · simp [cond, eq_comm]
    · simp [cond, eq_comm]

theorem RawSource.reconstruct {c : Cursor} {v : View} (source : RawSource c v) :
    appendView ByteArray.empty c.bytes v = c.bytes.extract c.position c.limit := by
  rcases source with ⟨a, b, d, e, f, amount, height, subsidy, amountEq, deposits, data,
    signals, tail⟩
  let o1 := appendLE ByteArray.empty 4 v.height
  let o2 := appendLE o1 8 v.subsidy.toNat
  let o3 := appendCounted o2 appendDeposit v.deposits
  let o4 := appendVarBytes o3 (v.minerData.extract c.bytes)
  let o5 := appendCounted o4 appendSignal v.signals
  have r1 : AppendReplay c a o1 := by
    apply (AppendReplay.initial c).fixed height.1 (field := appendLE ByteArray.empty 4 v.height)
    · simp [o1]
    · exact appendLE_extract_of_spec height
  have r2 : AppendReplay c b o2 := by
    apply r1.fixed subsidy.1 (field := appendLE ByteArray.empty 8 amount)
    · change appendLE o1 8 v.subsidy.toNat = _
      rw [amountEq]
      exact appendLE_prefix _ _ _
    · simpa only [amountEq] using appendLE_extract_of_spec subsidy
  have r3 : AppendReplay c d o3 := by
    apply r2.advance (deposits.advances depositMinimum)
    dsimp [o3]
    rw [deposits_reconstruct _ deposits, r2.sameBytes]
  have r4 : AppendReplay c e o4 := by
    apply r3.advance data.advances
    dsimp [o4]
    rw [← r3.sameBytes]
    exact appendVarBytes_extract_of_spec _ data
  have r5 : AppendReplay c f o5 := by
    apply r4.advance (signals.advances signalMinimum)
    dsimp [o5]
    rw [signals_reconstruct _ signals, r4.sameBytes]
  by_cases empty : v.signals.isEmpty
  · simp only [TailSpec, empty, ↓reduceIte] at tail
    rcases tail with ⟨digest, final⟩
    have result := r5.original
    have pos := congrArg Cursor.position final
    simp only at pos
    simpa [appendView, o5, o4, o3, o2, o1, digest, pos] using result
  · simp only [TailSpec, empty] at tail
    rcases tail with ⟨digest, digestEq, bytes⟩
    have replay := r5.fixed bytes.1
      (out := o5) (field := digest.extract c.bytes)
      (cooked := o5 ++ digest.extract c.bytes) rfl (by
        rw [← r5.sameBytes]
        exact (bytesSpec_extract bytes).symm)
    simpa [appendView, o5, o4, o3, o2, o1, digestEq] using replay.original

theorem checked_iff_raw (maxMoney : Int) (c : Cursor) (v : View) :
    decode maxMoney c = some v ↔ decodeRaw c = some v ∧ Shape maxMoney v := by
  rw [decode_iff, decodeRaw_iff]
  rfl

end Zcash.Transaction.V7.Coinbase
