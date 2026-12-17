module

public import Zcash.Transaction.V7.Coinbase.Exec
public import Zcash.Transaction.V7.Shielded.ReaderProofs

@[expose] public section

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded.Laws

theorem readDeposit_iff (c : Cursor) (v : Nat × Int) (n : Cursor) :
    readDeposit c = .ok (v,n) ↔ DepositSpec c v n := by
  rcases v with ⟨id, value⟩
  simp only [readDeposit, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq,
    readCompactSize64_iff, readLE_iff, DepositSpec]
  constructor
  · rintro ⟨_, a, h, _, _, k, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨a, _, h, k, rfl⟩
  · rintro ⟨a, amount, h, k, rfl⟩
    exact ⟨_, a, h, amount, n, k, ⟨rfl, rfl⟩, rfl⟩

theorem readSignal_iff (c : Cursor) (v : Nat × Nat) (n : Cursor) :
    readSignal c = .ok (v,n) ↔ SignalSpec c v n := by
  rcases v with ⟨code, level⟩
  simp only [readSignal, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq,
    readLE_iff, SignalSpec]
  constructor
  · rintro ⟨_, a, h, _, _, k, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨a, h, k⟩
  · rintro ⟨a, h, k⟩
    exact ⟨_, a, h, _, n, k, ⟨rfl, rfl⟩, rfl⟩

theorem depositMinimum : ElementMinimum 9 DepositSpec := by
  rintro c v n ⟨a, amount, h, k, _⟩
  have w := compactSizeWidth_positive v.1
  have p := h.consumes.position_eq
  have q := k.1.position_eq
  refine ⟨h.consumes.1, ?_, ?_, by omega, ?_⟩
  · rw [k.1.bytes_eq, h.consumes.bytes_eq]
  · rw [k.1.limit_eq, h.consumes.limit_eq]
  · simpa only [h.consumes.limit_eq] using k.1.2.2

theorem signalMinimum : ElementMinimum 2 SignalSpec := by
  rintro c v n ⟨a, h, k⟩
  have p := h.1.position_eq
  have q := k.1.position_eq
  refine ⟨h.1.1, ?_, ?_, by omega, ?_⟩
  · rw [k.1.bytes_eq, h.1.bytes_eq]
  · rw [k.1.limit_eq, h.1.limit_eq]
  · simpa only [h.1.limit_eq] using k.1.2.2

theorem DepositSpec.replace_source {c n replacement : Cursor} {v : Nat × Int}
    (source : DepositSpec c v n) (frame : c.Replacement n replacement) :
    DepositSpec replacement v {replacement with position := n.position} := by
  rcases source with ⟨a, amount, id, value, eq⟩
  rcases frame.split id.consumes.advances value.1.advances.position_le with ⟨f, g⟩
  exact ⟨_, amount, id.replace_source f, value.replace_source g, eq⟩

theorem SignalSpec.replace_source {c n replacement : Cursor} {v : Nat × Nat}
    (source : SignalSpec c v n) (frame : c.Replacement n replacement) :
    SignalSpec replacement v {replacement with position := n.position} := by
  rcases source with ⟨a, code, level⟩
  rcases frame.split code.1.advances level.1.advances.position_le with ⟨f, g⟩
  exact ⟨_, code.replace_source f, level.replace_source g⟩

theorem deposits_replace_source {c n replacement : Cursor} {xs : List (Nat × Int)}
    (source : CountedSpec DepositSpec c xs n) (frame : c.Replacement n replacement) :
    CountedSpec DepositSpec replacement xs {replacement with position := n.position} :=
  source.replace_source depositMinimum (fun h f => h.replace_source f) frame

theorem signals_replace_source {c n replacement : Cursor} {xs : List (Nat × Nat)}
    (source : CountedSpec SignalSpec c xs n) (frame : c.Replacement n replacement) :
    CountedSpec SignalSpec replacement xs {replacement with position := n.position} :=
  source.replace_source signalMinimum (fun h f => h.replace_source f) frame

theorem TailSpec.replace_source {c n replacement : Cursor} {signals : List (Nat × Nat)}
    {digest : Option Span} (source : TailSpec c signals digest n)
    (frame : c.Replacement n replacement) :
    TailSpec replacement signals digest {replacement with position := n.position} := by
  by_cases h : signals.isEmpty
  · simp only [TailSpec, h, ↓reduceIte] at source ⊢
    obtain ⟨rfl, rfl⟩ := source
    refine ⟨rfl, ?_⟩
    cases replacement with
    | mk bytes pos limit =>
      simp only at frame ⊢
      cases frame.start_eq
      rfl
  · simp only [TailSpec, h, ↓reduceIte] at source ⊢
    obtain ⟨s, rfl, hs⟩ := source
    exact ⟨s, rfl, hs.replace_source frame⟩

theorem TailSpec.advances {c n : Cursor} {signals : List (Nat × Nat)}
    {digest : Option Span} (source : TailSpec c signals digest n) (valid : c.Valid) :
    c.AdvancesAtLeast n 0 := by
  by_cases h : signals.isEmpty
  · simp only [TailSpec, h, ↓reduceIte] at source
    obtain ⟨_, rfl⟩ := source
    exact ⟨valid, rfl, rfl, by simp, valid.1⟩
  · simp only [TailSpec, h, ↓reduceIte] at source
    obtain ⟨_, _, hs⟩ := source
    have a := hs.1.advances
    exact ⟨a.1, a.2.1, a.2.2.1, by simpa using a.position_le, a.2.2.2.2⟩

theorem appendDeposit_prefix (out : ByteArray) (v : Nat × Int) :
    appendDeposit out v = out ++ appendDeposit ByteArray.empty v := by
  unfold appendDeposit
  rw [appendLE_prefix (appendCompactSize64 out v.1), appendCompactSize64_prefix out,
    appendLE_prefix (appendCompactSize64 ByteArray.empty v.1), ByteArray.append_assoc]

theorem appendSignal_prefix (out : ByteArray) (v : Nat × Nat) :
    appendSignal out v = out ++ appendSignal ByteArray.empty v := by
  unfold appendSignal
  rw [appendLE_prefix (appendLE out 1 v.1), appendLE_prefix out,
    appendLE_prefix (appendLE ByteArray.empty 1 v.1), ByteArray.append_assoc]

theorem deposit_extract {c n : Cursor} {v : Nat × Int} (source : DepositSpec c v n) :
    c.bytes.extract c.position n.position = appendDeposit ByteArray.empty v := by
  rcases source with ⟨a, amount, id, value, eq⟩
  have p := id.consumes.advances.position_le
  have q := value.1.advances.position_le
  rw [ByteArray.extract_eq_extract_append_extract a.position p q,
    appendCompactSize64_extract_of_spec id, ← id.consumes.bytes_eq,
    appendLE_extract_of_spec value]
  unfold appendDeposit
  rw [eq]
  change _ = appendLE (appendCompactSize64 ByteArray.empty v.1) 8 amount
  exact (appendLE_prefix _ _ _).symm

theorem signal_extract {c n : Cursor} {v : Nat × Nat} (source : SignalSpec c v n) :
    c.bytes.extract c.position n.position = appendSignal ByteArray.empty v := by
  rcases source with ⟨a, code, level⟩
  have p := code.1.advances.position_le
  have q := level.1.advances.position_le
  rw [ByteArray.extract_eq_extract_append_extract a.position p q,
    appendLE_extract_of_spec code, ← code.1.bytes_eq,
    appendLE_extract_of_spec level]
  unfold appendSignal
  exact (appendLE_prefix _ _ _).symm

theorem deposits_reconstruct (out : ByteArray) {c n : Cursor} {xs : List (Nat × Int)}
    (source : CountedSpec DepositSpec c xs n) :
    appendCounted out appendDeposit xs = out ++ c.bytes.extract c.position n.position :=
  appendCounted_extract_of_spec out DepositSpec 9 appendDeposit appendDeposit_prefix
    (fun h => deposit_extract h) depositMinimum source

theorem signals_reconstruct (out : ByteArray) {c n : Cursor} {xs : List (Nat × Nat)}
    (source : CountedSpec SignalSpec c xs n) :
    appendCounted out appendSignal xs = out ++ c.bytes.extract c.position n.position :=
  appendCounted_extract_of_spec out SignalSpec 2 appendSignal appendSignal_prefix
    (fun h => signal_extract h) signalMinimum source

private theorem counted_iff {α width} {read : Cursor → Except DecodeError (α × Cursor)}
    {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (cap : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    readCounted width cap read c = .ok (xs,n) ↔ CountedSpec R c xs n ∧ xs.length ≤ cap :=
  ⟨readCounted_sound _ _ _ _ law c xs n, fun h =>
    (readCounted_iff _ _ _ _ law pos lower c xs n h.2).mpr h.1⟩

theorem readTail_iff (signals : List (Nat × Nat)) (c : Cursor) (digest : Option Span) (n : Cursor) :
    readTail signals c = .ok (digest,n) ↔ TailSpec c signals digest n := by
  by_cases h : signals.isEmpty
  · simp [readTail, TailSpec, h, eq_comm]
  · simp only [readTail, TailSpec, h, Bool.false_eq_true, ↓reduceIte]
    cases hr : readBytes 16 c with
    | error err =>
      simp only [hr, bind, Except.bind, Except.error.injEq, reduceCtorEq, false_iff]
      rintro ⟨s, _, hs⟩
      have := (readBytes_iff 16 c s n).2 hs
      rw [hr] at this
      contradiction
    | ok pair =>
      rcases pair with ⟨s, next⟩
      have hs := (readBytes_iff 16 c s next).1 hr
      simp only [hr, bind, Except.bind, pure, Except.pure, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨s, rfl, hs⟩
      · rintro ⟨s', rfl, hs'⟩
        have eq := hr.symm.trans ((readBytes_iff 16 c s' n).2 hs')
        cases eq
        rfl

theorem read_iff (c : Cursor) (v : View) (n : Cursor) :
    read c = .ok (v,n) ↔
      (∃ a b d e f subsidy, LESpec 4 c v.height a ∧ LESpec 8 a subsidy b ∧
        v.subsidy = Int.ofNat subsidy ∧ CountedSpec DepositSpec b v.deposits d ∧
        VarBytesSpec d v.minerData e ∧ CountedSpec SignalSpec e v.signals f ∧
        TailSpec f v.signals v.pollDigest n) ∧ v.deposits.length ≤ 2 ∧ v.signals.length ≤ 256 := by
  rcases v with ⟨height, subsidy, deposits, data, signals, digest⟩
  simp only [read, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, View.mk.injEq,
    readLE_iff, readVarBytes_iff,
    counted_iff readDeposit_iff (by decide : 0 < 9) depositMinimum,
    counted_iff readSignal_iff (by decide : 0 < 2) signalMinimum, readTail_iff]
  constructor
  · rintro ⟨_, a, h, _, b, k, _, d, ⟨hd, cd⟩, _, e, he, _, f, ⟨hf, cf⟩,
      _, _, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨a, b, d, e, f, _, h, k, rfl, hd, he, hf, ht⟩, cd, cf⟩
  · rintro ⟨⟨a, b, d, e, f, amount, h, k, rfl, hd, he, hf, ht⟩, cd, cf⟩
    exact ⟨_, a, h, amount, b, k, deposits, d, ⟨hd, cd⟩, data, e, he,
      signals, f, ⟨hf, cf⟩, digest, n, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Source.replace_source {maxMoney : Int} {c replacement : Cursor} {v : View}
    (source : Source maxMoney c v)
    (frame : c.Replacement {c with position := c.limit} replacement)
    (sameLimit : replacement.limit = c.limit) :
    Source maxMoney replacement v := by
  rcases source with ⟨⟨a, b, d, e, f, amount, height, subsidy, amountEq, deposits, data,
    signals, tail⟩, shape⟩
  have ha := height.1.advances
  have hb := subsidy.1.advances
  have hd := deposits.advances depositMinimum
  have he := data.advances
  have hf := signals.advances signalMinimum
  have validF : f.Valid := ⟨by rw [hf.2.2.1]; exact hf.2.2.2.2,
    by rw [hf.2.2.1, hf.2.1]; exact hf.1.2⟩
  have ht := tail.advances validF
  have p1 := ha.position_le
  have p2 := hb.position_le
  have p3 := hd.position_le
  have p4 := he.position_le
  have p5 := hf.position_le
  have p6 := ht.position_le
  change f.position ≤ c.limit at p6
  rcases frame.split ha (by simp only; omega) with ⟨fa, rest1⟩
  rcases rest1.split hb (by simp only; omega) with ⟨fb, rest2⟩
  rcases rest2.split hd (by simp only; omega) with ⟨fd, rest3⟩
  rcases rest3.split he (by simp only; omega) with ⟨fe, rest4⟩
  rcases rest4.split hf (by simp only; omega) with ⟨ff, ft⟩
  refine ⟨⟨_, _, _, _, _, amount, height.replace_source fa, subsidy.replace_source fb,
    amountEq, deposits_replace_source deposits fd, data.replace_source fe,
    signals_replace_source signals ff, ?_⟩, shape⟩
  simpa only [sameLimit] using tail.replace_source ft

theorem Source.reconstruct {maxMoney : Int} {c : Cursor} {v : View}
    (source : Source maxMoney c v) :
    appendView ByteArray.empty c.bytes v = c.bytes.extract c.position c.limit := by
  rcases source with ⟨⟨a, b, d, e, f, amount, height, subsidy, amountEq, deposits, data,
    signals, tail⟩, shape⟩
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
  · simp only [TailSpec, empty, ↓reduceIte] at tail
    rcases tail with ⟨digest, digestEq, bytes⟩
    have replay := r5.fixed bytes.1
      (out := o5) (field := digest.extract c.bytes)
      (cooked := o5 ++ digest.extract c.bytes) rfl (by
        rw [← r5.sameBytes]
        exact (bytesSpec_extract bytes).symm)
    simpa [appendView, o5, o4, o3, o2, o1, digestEq] using replay.original

theorem decode_iff (maxMoney : Int) (c : Cursor) (v : View) :
    decode maxMoney c = some v ↔ Source maxMoney c v := by
  have source_iff : Source maxMoney c v ↔
      read c = .ok (v, {c with position := c.limit}) ∧ Shape maxMoney v := by
    unfold Source Shape at *
    rw [read_iff]
    constructor
    · rintro ⟨wire, shape⟩
      exact ⟨⟨wire, shape.2.2.2.2.2.2.2.2.1, shape.2.2.2.2.2.2.2.2.2⟩, shape⟩
    · rintro ⟨⟨wire, _, _⟩, shape⟩
      exact ⟨wire, shape⟩
  rw [source_iff]
  unfold decode
  cases h : read c with
  | error err => simp [h, Except.toOption, bind, Option.bind]
  | ok pair =>
    rcases pair with ⟨x, n⟩
    simp only [h, Except.toOption, bind, Option.bind]
    by_cases cond : n = {c with position := c.limit} ∧ Shape maxMoney x
    · simp only [cond.1, cond.2, and_self, ↓reduceIte, Option.some.injEq,
        Except.ok.injEq, Prod.mk.injEq, true_and, and_true]
      constructor
      · intro eq
        subst x
        exact ⟨rfl, cond.2⟩
      · exact fun eq => eq.1
    · simp only [cond, ↓reduceIte, reduceCtorEq, false_iff, Except.ok.injEq, Prod.mk.injEq]
      intro eq
      apply cond
      rcases eq with ⟨⟨rfl, hn⟩, shape⟩
      exact ⟨hn, shape⟩

end Zcash.Transaction.V7.Coinbase
