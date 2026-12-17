module

public import Zcash.Transaction.V7.Shielded.Exec
public import Zcash.Transaction.V7.Envelope.Payload
public import Zcash.Pools.Sapling.WireV5.Proofs
public import Zcash.Pools.Orchard.WireV5.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

namespace Laws

theorem bind_ok {ε α β} (act : Except ε α) (next : α → Except ε β) (y : β) :
    (act >>= next) = .ok y ↔ ∃ x, act = .ok x ∧ next x = .ok y := by
  cases act <;> simp [bind, Except.bind]

theorem map_ok {ε δ α} (act : Except ε α) (f : ε → δ) (x : α) :
    act.mapError f = .ok x ↔ act = .ok x := by
  cases act <;> simp [Except.mapError]

theorem guard_ok {ε α} (p : Prop) [Decidable p] (act : Except ε α) (e : ε) (x : α) :
    (if p then act else .error e) = .ok x ↔ p ∧ act = .ok x := by
  by_cases h : p <;> simp [h]

theorem pure_ok {ε α} (x y : α) : (pure x : Except ε α) = .ok y ↔ x = y := by
  simp [pure, Except.pure]

end Laws
open Laws

theorem readExact_iff {α} (read : Reader α) (c : Cursor) (x : α) :
    readExact read c = .ok x ↔ read c = .ok (x, {c with position := c.limit}) := by
  simp only [readExact, bind_ok, Prod.exists, guard_ok, Except.ok.injEq]
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  · exact fun h => ⟨_, _, h, rfl, rfl⟩

theorem readExact_payload {α} (read : Reader α) (v : Envelope.View) (l : Envelope.Located Span) :
    readExact read (Envelope.payloadCursor v l) = Envelope.runPayload v l read := by
  unfold readExact Envelope.runPayload
  cases h : read (Envelope.payloadCursor v l) with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨x, ⟨bytes, pos, lim⟩⟩
    simp [bind, Except.bind, Envelope.payloadCursor, and_comm]

theorem readSignature_iff (c : Cursor) (r : Record) (n : Cursor) :
    readSignature c = .ok (r,n) ↔ SignatureSpec c r n := by
  cases r
  simp only [readSignature, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Signature.mk.injEq,
    readVarBytes_iff, readBytes_iff, SignatureSpec]
  constructor
  · rintro ⟨_, a, s, _, _, t, ⟨rfl, rfl⟩, rfl⟩; exact ⟨a,s,t⟩
  · rintro ⟨a, s, t⟩; exact ⟨_, a, s, _, n, t, ⟨rfl, rfl⟩, rfl⟩

theorem readRecord_iff (c : Cursor) (r : Record) (n : Cursor) :
    readRecord c = .ok (r,n) ↔ RecordSpec c r n := by
  simp only [readRecord, bind_ok, Prod.exists, guard_ok, Except.ok.injEq, Prod.mk.injEq,
    readSignature_iff, RecordSpec]
  constructor
  · rintro ⟨_, _, h, shape, rfl, rfl⟩; exact ⟨h, shape⟩
  · exact fun h => ⟨_, _, h.1, h.2, rfl, rfl⟩

theorem signatureMinimum : ElementMinimum 66 RecordSpec := by
  rintro c r n ⟨⟨a, ⟨k, b, count, info⟩, sig⟩, positive, _⟩
  have w := compactSizeWidth_positive k
  rw [bytesSpec_length info] at positive
  have p := count.consumes.position_eq
  have q := info.1.position_eq
  have t := sig.1.position_eq
  refine ⟨count.consumes.1, ?_, ?_, by omega, ?_⟩
  · rw [sig.1.bytes_eq, info.1.bytes_eq, count.consumes.bytes_eq]
  · rw [sig.1.limit_eq, info.1.limit_eq, count.consumes.limit_eq]
  · simpa only [info.1.limit_eq, count.consumes.limit_eq] using sig.1.2.2

private theorem series_iff {α width} {read : Reader α} {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (k : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    readSeries width k read c = .ok (xs,n) ↔ Steps R k c xs n := by
  constructor
  · exact fun h => (readCountedBody_sound _ _ _ _ _ _ R law h).1
  · intro s
    cases s with
    | nil => simp [readSeries, readCountedBody, Nat.ne_of_gt pos, readCountedLoop]
    | cons h t =>
      exact readCountedBody_complete _ _ _ _ _ _ R law pos lower
        (lower h).1 (.cons h t) (Nat.le_refl _)

private theorem counted_iff {α width} {read : Reader α} {R : Cursor → α → Cursor → Prop}
    (law : ∀ c v n, read c = .ok (v,n) ↔ R c v n) (pos : 0 < width)
    (lower : ElementMinimum width R) (cap : Nat) (c : Cursor) (xs : List α) (n : Cursor) :
    readCounted width cap read c = .ok (xs,n) ↔ CountedSpec R c xs n ∧ xs.length ≤ cap :=
  ⟨readCounted_sound _ _ _ _ law c xs n, fun h =>
    (readCounted_iff _ _ _ _ law pos lower c xs n h.2).mpr h.1⟩

private theorem proofMinimum : ElementMinimum 192 (BytesSpec 192) := fun h => h.1.advances

namespace Sapling
open Zcash.Pools.Sapling.WireV5

theorem readEffects_iff (cap : Nat) (c : Cursor) (e : Effects) (n : Cursor) :
    readEffects cap c = .ok (e,n) ↔ EffectsSpec c e n ∧ e.cost ≤ cap := by
  rcases e with ⟨spends, outputs⟩
  simp only [readEffects, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Effects.mk.injEq,
    counted_iff Spend.read_iff (by decide : 0 < 96) Spend.elementMinimum,
    counted_iff Output.read_iff (by decide : 0 < 756) Output.elementMinimum,
    EffectsSpec, Effects.cost]
  constructor
  · rintro ⟨_, a, ⟨s, bs⟩, _, _, ⟨o, bo⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨⟨a,s,o⟩, by omega⟩
  · rintro ⟨⟨a,s,o⟩, ok⟩
    exact ⟨spends, a, ⟨s, by omega⟩, outputs, n, ⟨o, by omega⟩, ⟨rfl,rfl⟩,rfl⟩

theorem readAnchor_iff (k : Nat) (c : Cursor) (x : Option Span) (n : Cursor) :
    readAnchor k c = .ok (x,n) ↔ AnchorSpec k c x n := by
  by_cases h : k = 0
  · simp [readAnchor, AnchorSpec, h, eq_comm]
  · simp only [readAnchor, AnchorSpec, ite_eq_right h, bind_ok, Prod.exists, pure_ok,
      Prod.mk.injEq, readBytes_iff]
    constructor
    · rintro ⟨z, _, s, rfl, rfl⟩; exact ⟨z,rfl,s⟩
    · rintro ⟨z, rfl, s⟩; exact ⟨z,n,s,rfl,rfl⟩

theorem readAuth_iff (k l : Nat) (c : Cursor) (a : Auth Span) (n : Cursor) :
    readAuth k l c = .ok (a,n) ↔ AuthSpec k l c a n := by
  cases a
  simp only [readAuth, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Auth.mk.injEq,
    readAnchor_iff, series_iff (readBytes_iff 192) (by decide) proofMinimum,
    series_iff readRecord_iff (by decide) signatureMinimum, readRecord_iff, AuthSpec]
  constructor
  · rintro ⟨_, p, a, _, q, sp, _, r, ss, _, s, op, _, _, b, ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl⟩
    exact ⟨p,q,r,s,a,sp,ss,op,b⟩
  · rintro ⟨p,q,r,s,a,sp,ss,op,b⟩
    exact ⟨_,p,a,_,q,sp,_,r,ss,_,s,op,_,n,b,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem decode_iff (cap : Nat) (e a : Cursor) (v : View) :
    decode cap e a = .ok v ↔ BodySpec e a v ∧ v.effects.cost ≤ cap := by
  cases v
  simp only [decode, bind_ok, map_ok, guard_ok, pure_ok, View.mk.injEq, readExact_iff,
    readEffects_iff, readAuth_iff, BodySpec, Exact]
  constructor
  · rintro ⟨_, ⟨s, b⟩, p, _, t, rfl, rfl⟩; exact ⟨⟨s,p,t⟩,b⟩
  · rintro ⟨⟨s,p,t⟩,b⟩; exact ⟨_,⟨s,b⟩,p,_,t,rfl,rfl⟩

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5

theorem readFlags_iff (k : Nat) (c : Cursor) (x : Option UInt8) (n : Cursor) :
    readFlags k c = .ok (x,n) ↔ FlagsSpec k c x n := by
  by_cases h : k = 0
  · simp [readFlags, FlagsSpec, h, eq_comm]
  · simp only [readFlags, FlagsSpec, ite_eq_right h, bind_ok, Prod.exists, pure_ok,
      Prod.mk.injEq, readLE_iff]
    constructor
    · rintro ⟨i, _, s, rfl, rfl⟩
      have small : i < 256 := LESpec_value_range s
      exact ⟨_, rfl, by simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt small] using s⟩
    · rintro ⟨f, rfl, s⟩; exact ⟨f.toNat,n,s,by simp,rfl⟩

theorem readEffects_iff (cap : Nat) (c : Cursor) (e : Effects) (n : Cursor) :
    readEffects cap c = .ok (e,n) ↔ EffectsSpec c e n ∧ e.actions.length ≤ cap := by
  cases e
  simp only [readEffects, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Effects.mk.injEq,
    counted_iff Action.read_iff (by decide : 0 < 820) Action.elementMinimum, readFlags_iff, EffectsSpec]
  constructor
  · rintro ⟨_, a, ⟨s, b⟩, _, _, f, ⟨rfl,rfl⟩, rfl⟩; exact ⟨⟨a,s,f⟩, b⟩
  · rintro ⟨⟨a,s,f⟩,b⟩; exact ⟨_,a,⟨s,b⟩,_,n,f,⟨rfl,rfl⟩,rfl⟩

theorem readAuth_iff (k : Nat) (c : Cursor) (a : Auth Span) (n : Cursor) :
    readAuth k c = .ok (a,n) ↔ AuthSpec k c a n := by
  cases a
  simp only [readAuth, bind_ok, Prod.exists, pure_ok, Prod.mk.injEq, Auth.mk.injEq,
    readBytes_iff, readVarBytes_iff, series_iff readRecord_iff (by decide) signatureMinimum,
    readRecord_iff, AuthSpec]
  constructor
  · rintro ⟨_,p,x,_,q,y,_,r,z,_,_,b,⟨rfl,rfl,rfl,rfl⟩,rfl⟩; exact ⟨p,q,r,x,y,z,b⟩
  · rintro ⟨p,q,r,x,y,z,b⟩; exact ⟨_,p,x,_,q,y,_,r,z,_,n,b,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem decode_iff (pool : Pool) (cap : Nat) (e a : Cursor) (v : View) :
    decode pool cap e a = .ok v ↔ BodySpec pool e a v ∧ v.effects.actions.length ≤ cap := by
  cases v
  simp only [decode, bind_ok, map_ok, guard_ok, Except.ok.injEq, View.mk.injEq,
    readExact_iff, readEffects_iff, readAuth_iff, BodySpec, Exact]
  constructor
  · rintro ⟨_, ⟨s, b⟩, p, _, t, f, rfl, rfl⟩; exact ⟨⟨s,p,t,f⟩,b⟩
  · rintro ⟨⟨s,p,t,f⟩,b⟩; exact ⟨_,⟨s,b⟩,p,_,t,f,rfl,rfl⟩

end Protocol
end Zcash.Transaction.V7.Shielded
