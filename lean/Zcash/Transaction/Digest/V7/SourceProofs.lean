module

public import Zcash.Transaction.Digest.V7.Source
public import Zcash.Transaction.V7.Transparent.ProjectionProofs
public import Zcash.Transaction.V7.Shielded.ProjectionProofs
public import Zcash.Transaction.V7.Coinbase.RawProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded.Laws

private theorem unsupported_iff {α} (p : Envelope.Key → Bool) (xs : List (Envelope.Located α)) :
    firstUnsupported p xs = none ↔ ∀ x ∈ xs, p x.item.key = true := by
  simp [firstUnsupported, List.find?_eq_none]

private theorem transparent_iff (cap : Nat) (v : Envelope.View) (x : Option Transparent.Owned) :
    transparent cap v = .ok x ↔ TransparentSelection v x ∧
      x.elim 0 (fun y => y.body.effects.cost) ≤ cap := by
  simp only [transparent, bind_ok, map_ok, Transparent.select_iff]
  cases x with
  | none =>
    constructor
    · rintro ⟨sel, ⟨hs,hc⟩, h⟩
      cases sel with
      | absent =>
        simp only [Transparent.SelectionSpec] at hs
        simp [TransparentSelection, hs]
      | «opaque» k =>
        simp only [Transparent.SelectionSpec] at hs
        simp [TransparentSelection, hs.1, hs.2]
      | projected b => simp [pure, Except.pure] at h
    · intro h
      cases hv : (v.join 0).variant with
      | none => exact ⟨.absent, ⟨hv, by simp [Transparent.Selection.cost]⟩, rfl⟩
      | some k =>
        have hk : k ≠ 0 := by simpa [TransparentSelection, hv] using h.1
        exact ⟨.opaque k, ⟨⟨hv,hk⟩, by simp [Transparent.Selection.cost]⟩, rfl⟩
  | some x =>
    constructor
    · rintro ⟨sel, ⟨hs,hc⟩, h⟩
      cases sel with
      | absent => simp [pure, Except.pure] at h
      | «opaque» k => simp [pure, Except.pure] at h
      | projected b =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst b
        exact ⟨hs,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨.projected x, ⟨hs,hc⟩, rfl⟩

private theorem coinbase_iff (v : Envelope.View) (x : Option Coinbase.View) :
    coinbase v = .ok x ↔ CoinbaseSelection v x := by
  cases ha : (v.join 1).auth with
  | some a => simp [coinbase, CoinbaseSelection, ha, throwThe, throw, MonadExceptOf.throw, bind, Except.bind]
  | none =>
    cases h : (v.join 1).effect with
    | none => cases x <;> simp [coinbase, CoinbaseSelection, ha, h, pure, Except.pure]
    | some occurrence =>
      cases x with
      | none =>
        cases r : Coinbase.decodeRaw (Envelope.payloadCursor v occurrence.2) <;>
          simp [coinbase, CoinbaseSelection, ha, h, r, pure, Except.pure]
      | some body =>
        cases r : Coinbase.decodeRaw (Envelope.payloadCursor v occurrence.2) with
        | none =>
          have no : ¬Coinbase.RawSource (Envelope.payloadCursor v occurrence.2) body := by
            intro hs
            rw [← Coinbase.decodeRaw_iff, r] at hs
            contradiction
          simp [coinbase, CoinbaseSelection, ha, h, r, no]
        | some b =>
          simp [coinbase, CoinbaseSelection, ha, h, r, ← Coinbase.decodeRaw_iff, pure, Except.pure]

private theorem shieldedSelect_iff {α} (v : Envelope.View) (t : Nat) (cap : Nat)
    (read : Nat → Cursor → Cursor → Except Shielded.BodyError α)
    (R : Cursor → Cursor → α → Prop) (charge : α → Nat)
    (law : ∀ b e a x, read b e a = .ok x ↔ R e a x ∧ charge x ≤ b) (x : Option (Shielded.Owned α)) :
    Shielded.select v t (read cap) = .ok x ↔ Shielded.SelectionSpec v t R x ∧ Shielded.cost charge x ≤ cap := by
  by_cases known : (v.join t).variant = some 0
  · cases eff : (v.join t).effect with
    | none => cases x <;> simp [Shielded.select, Shielded.SelectionSpec, Shielded.Owner.Original, known, eff]
    | some e =>
      cases auth : (v.join t).auth with
      | none => cases x <;> simp [Shielded.select, Shielded.SelectionSpec, Shielded.Owner.Original, known, eff, auth]
      | some a =>
        cases x with
        | none =>
          simp only [Shielded.select, known, ite_true, eff, auth, bind_ok, pure_ok, Shielded.SelectionSpec]
          simp
        | some x =>
          rcases x with ⟨⟨source, effect, authorization, delta⟩, body⟩
          simp only [Shielded.select, known, ite_true, eff, auth, bind_ok, map_ok, law, pure_ok,
            Option.some.injEq, Shielded.Owned.mk.injEq, Shielded.Owner.mk.injEq, Shielded.SelectionSpec,
            Shielded.Owner.Original, Shielded.cost, Option.elim_some, true_and]
          constructor
          · rintro ⟨_, ⟨s,b⟩, ⟨rfl,rfl,rfl,rfl⟩, rfl⟩
            exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,s⟩,b⟩
          · rintro ⟨⟨⟨rfl,rfl,rfl,rfl⟩,s⟩,b⟩
            exact ⟨_,⟨s,b⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · cases x <;> simp [Shielded.select, Shielded.SelectionSpec, Shielded.Owner.Original, known, Shielded.cost]

private theorem checkSupported_iff {α} (p : Envelope.Key → Bool) (xs : List (Envelope.Located α)) :
    checkSupported p xs = .ok () ↔ ∀ x ∈ xs, p x.item.key = true := by
  rw [← unsupported_iff]
  cases h : firstUnsupported p xs <;> simp [checkSupported, h]

theorem decode_iff (cap : Nat) (c : Cursor) (v : Joined) :
    decode cap c = .ok v ↔ Source c v ∧ Allowed cap v := by
  rcases v with ⟨env,t,cb,⟨se,s,o,i⟩⟩
  simp only [decode]
  by_cases budget : c.remaining ≤ cap
  · simp only [Nat.not_lt.mpr budget, ↓reduceIte, bind_ok, Prod.exists, map_ok,
      Envelope.decodeExactWithBudget_iff, transparent_iff, coinbase_iff,
      shieldedSelect_iff _ _ _ Shielded.Sapling.decode Shielded.Sapling.BodySpec
        Shielded.saplingCost Shielded.Sapling.decode_iff,
      shieldedSelect_iff _ _ _ (Shielded.Protocol.decode .orchard) (Shielded.Protocol.BodySpec .orchard)
        Shielded.protocolCost (Shielded.Protocol.decode_iff .orchard),
      shieldedSelect_iff _ _ _ (Shielded.Protocol.decode .ironwood) (Shielded.Protocol.BodySpec .ironwood)
        Shielded.protocolCost (Shielded.Protocol.decode_iff .ironwood),
      pure_ok, Joined.mk.injEq, Shielded.Projection.mk.injEq]
    constructor
    · rintro ⟨_,n,⟨wire,outer,last⟩,_,he,_,ha,_,⟨ht,ct⟩,_,hc,
        _,⟨hs,cs⟩,_,⟨ho,co⟩,_,⟨hi,ci⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      have cursor := wire.1
      refine ⟨⟨⟨n,wire,last⟩,(checkSupported_iff ..).mp he,(checkSupported_iff ..).mp ha,
        ht,hc,rfl,⟨⟨n,wire,last⟩,hs,ho,hi⟩⟩, ?_⟩
      simp only [Allowed, cursor]
      exact ⟨budget,outer,ct,cs,co,ci⟩
    · rintro ⟨source,allowed⟩
      rcases source with ⟨⟨n,wire,last⟩,he,ha,ht,hc,hse,⟨_,hs,ho,hi⟩⟩
      cases hse
      have cursor := wire.1
      simp only [Allowed] at allowed
      rw [cursor] at allowed
      exact ⟨env,n,⟨wire,allowed.2.1,last⟩,(),(checkSupported_iff ..).mpr he,
        (), (checkSupported_iff ..).mpr ha,t,⟨ht,allowed.2.2.1⟩,
        cb,hc,s,⟨hs,allowed.2.2.2.1⟩,o,⟨ho,allowed.2.2.2.2.1⟩,
        i,⟨hi,allowed.2.2.2.2.2⟩,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · simp only [Nat.not_le.mp budget, ↓reduceIte, throwThe, throw, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq, false_iff]
    rintro ⟨source,allowed⟩
    have cursor := source.envelope.choose_spec.1.1
    simp only [Allowed] at allowed
    rw [cursor] at allowed
    exact budget allowed.1

end Zcash.Transaction.Digest.V7
