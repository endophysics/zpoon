module

public import Zcash.Transaction.Digest.V7.Reconstruction
public import Zcash.Transaction.Digest.V7.SourceProofs
public import Zcash.Transaction.V7.Transparent.ReconstructionProofs
public import Zcash.Transaction.V7.Shielded.ReconstructionProofs
public import Zcash.Transaction.V7.Envelope.WriterProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Encoding.Fields

private theorem transparent_effect (x : Transparent.Owned)
    (h : Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body) :
    appendEffect .empty (.transparent ⟨(transparentValue x).inputs, (transparentValue x).outputs,
      (transparentValue x).pqInputs, (transparentValue x).pqOutputs, (transparentValue x).lockTime⟩) =
      x.owner.effectCursor.bytes.extract x.owner.effectCursor.position x.owner.effectCursor.limit := by
  have result := Transparent.BodySpec.reconstruct h
  have wf := Transparent.BodySpec.materialize_wellFormed h
  simp only [Transparent.encode, wf, ↓reduceIte, Except.ok.injEq, Transparent.Payloads.mk.injEq] at result
  simpa [appendEffect, transparentValue, Transparent.appendEffects] using result.1

private theorem transparent_auth (x : Transparent.Owned) (a : Transparent.Auth ByteArray)
    (h : Transparent.BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (ha : (transparentValue x).auth = some a) :
    ∃ c, x.owner.authCursor = some c ∧ appendAuthorization .empty (.transparent a) =
      c.bytes.extract c.position c.limit := by
  have result := Transparent.BodySpec.reconstruct h
  have wf := Transparent.BodySpec.materialize_wellFormed h
  simp only [Transparent.encode, wf, ↓reduceIte, Except.ok.injEq, Transparent.Payloads.mk.injEq] at result
  cases hc : x.owner.authCursor with
  | none =>
    simp only [transparentValue, hc, Option.elim_none] at ha
    simp only [hc, Option.elim_none, Option.map_none, Option.map_eq_none_iff] at result
    rw [ha] at result
    simp at result
  | some c =>
    refine ⟨c,rfl,?_⟩
    simp only [transparentValue, hc, Option.elim_some] at ha
    simp only [hc, Option.elim_some, Option.map_some, Option.map_eq_some_iff] at result
    obtain ⟨b, hb, eq⟩ := result.2
    rw [ha] at hb
    cases hb
    exact eq

private theorem sapling_effect (x : Shielded.Owned Shielded.Sapling.View)
    (h : Shielded.Sapling.BodySpec x.owner.effectCursor x.owner.authCursor x.body) :
    appendEffect .empty (.sapling (saplingValue x).spends (saplingValue x).outputs) =
      x.owner.effectCursor.bytes.extract x.owner.effectCursor.position x.owner.effectCursor.limit := by
  have result := Shielded.Sapling.BodySpec.reconstruct h
  have wf := Shielded.Sapling.BodySpec.materialize_wellFormed h
  simp only [Shielded.Sapling.encode, wf, ↓reduceIte, Except.ok.injEq, Shielded.Payloads.mk.injEq] at result
  simpa [appendEffect, saplingValue, Shielded.Sapling.appendEffects] using result.1

private theorem sapling_auth (x : Shielded.Owned Shielded.Sapling.View)
    (h : Shielded.Sapling.BodySpec x.owner.effectCursor x.owner.authCursor x.body) :
    appendAuthorization .empty (.sapling (saplingValue x).auth) =
      x.owner.authCursor.bytes.extract x.owner.authCursor.position x.owner.authCursor.limit := by
  have result := Shielded.Sapling.BodySpec.reconstruct h
  have wf := Shielded.Sapling.BodySpec.materialize_wellFormed h
  simp only [Shielded.Sapling.encode, wf, ↓reduceIte, Except.ok.injEq, Shielded.Payloads.mk.injEq] at result
  simpa [appendAuthorization, saplingValue] using result.2

private theorem protocol_effect (p : Shielded.Pool) (x : Shielded.Owned Shielded.Protocol.View)
    (h : Shielded.Protocol.BodySpec p x.owner.effectCursor x.owner.authCursor x.body) :
    appendEffect .empty (.protocol p (protocolValue x).actions (protocolValue x).flags) =
      x.owner.effectCursor.bytes.extract x.owner.effectCursor.position x.owner.effectCursor.limit := by
  have result := Shielded.Protocol.BodySpec.reconstruct h
  have wf := Shielded.Protocol.BodySpec.materialize_wellFormed h
  simp only [Shielded.Protocol.encode, wf, ↓reduceIte, Except.ok.injEq, Shielded.Payloads.mk.injEq] at result
  simpa [appendEffect, protocolValue, Shielded.Protocol.appendEffects] using result.1

private theorem protocol_auth (p : Shielded.Pool) (x : Shielded.Owned Shielded.Protocol.View)
    (h : Shielded.Protocol.BodySpec p x.owner.effectCursor x.owner.authCursor x.body) :
    appendAuthorization .empty (.protocol p (protocolValue x).auth) =
      x.owner.authCursor.bytes.extract x.owner.authCursor.position x.owner.authCursor.limit := by
  have result := Shielded.Protocol.BodySpec.reconstruct h
  have wf := Shielded.Protocol.BodySpec.materialize_wellFormed h
  simp only [Shielded.Protocol.encode, wf, ↓reduceIte, Except.ok.injEq, Shielded.Payloads.mk.injEq] at result
  simpa [appendAuthorization, protocolValue] using result.2

private theorem effect_owner {c n : Cursor} {v : Envelope.View} {x : Envelope.Located Span}
    {i : Nat} {e : Envelope.Located Span} (wire : Envelope.ViewWireSpec c v n)
    (mem : x ∈ v.effects) (found : Envelope.lookup v.effects x.item.key.typeId = some (i,e)) :
    e = x := by
  have hm := Envelope.lookup_mem found
  exact Envelope.ordered_located_unique wire.2.2.2.2.effects hm.1 mem hm.2

private theorem auth_owner {c n : Cursor} {v : Envelope.View} {x : Envelope.Located Span}
    {i : Nat} {e : Envelope.Located Span} (wire : Envelope.ViewWireSpec c v n)
    (mem : x ∈ v.auths) (found : Envelope.lookup v.auths x.item.key.typeId = some (i,e)) :
    e = x := by
  have hm := Envelope.lookup_mem found
  exact Envelope.ordered_located_unique wire.2.2.2.2.auths hm.1 mem hm.2

private theorem effect_restores {c : Cursor} {v : Joined} (source : Source c v)
    (x : Envelope.Located Span) (mem : x ∈ v.envelope.effects) :
    ∃ b, effectAt v x.item.key = some b ∧
      appendEffect .empty b = x.item.body.extract v.envelope.cursor.bytes := by
  obtain ⟨n, wire, _⟩ := source.envelope
  have supported := source.supportedEffects x mem
  simp only [effectSupported, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at supported
  have variant : (v.envelope.join x.item.key.typeId).variant = some 0 := by
    have := wire.join_variant (k := x.item.key) (by
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨x,mem,rfl⟩)))
    simpa [supported.1] using this
  have casesType : x.item.key.typeId = 0 ∨ x.item.key.typeId = 1 ∨
      x.item.key.typeId = 2 ∨ x.item.key.typeId = 3 ∨ x.item.key.typeId = 4 := by omega
  rcases casesType with t | t | t | t | t
  · have known : (v.envelope.join 0).variant = some 0 := by simpa [t] using variant
    cases hx : v.transparent with
    | none =>
      have selection := source.transparentSelection
      simp [TransparentSelection, hx, known] at selection
    | some a =>
      have body := source.transparent a hx
      have original := body.1
      have located : a.owner.effect.2 = x := by
        apply effect_owner wire mem
        simpa [t, Envelope.View.join] using original.2.2.1
      let val := transparentValue a
      refine ⟨.transparent ⟨val.inputs,val.outputs,val.pqInputs,val.pqOutputs,val.lockTime⟩, ?_, ?_⟩
      · simp [effectAt, supported.1, t, hx, val]
      · have result := transparent_effect a body.2
        simpa [Transparent.Owner.effectCursor, Envelope.payloadCursor, original.2.1,
          located, Span.extract, val] using result
  · have selection := source.coinbaseSelection.2
    have lookup : ∃ i, (v.envelope.join 1).effect = some (i,x) := by
      obtain ⟨i, hi⟩ := Envelope.lookup_complete wire.2.2.2.2.effects mem
      exact ⟨i, by simpa [Envelope.View.join, t] using hi⟩
    obtain ⟨i, lookup⟩ := lookup
    cases hx : v.coinbase with
    | none => simp [hx, lookup] at selection
    | some b =>
      simp only [hx] at selection
      obtain ⟨entry, found, raw⟩ := selection
      rw [lookup] at found
      cases found
      refine ⟨.coinbase ⟨b.height,b.subsidy,b.deposits,b.minerData.extract v.envelope.cursor.bytes,
        b.signals,b.pollDigest.map (·.extract v.envelope.cursor.bytes)⟩, ?_, ?_⟩
      · simp [effectAt, supported.1, t, hx]
      · have result := Coinbase.RawSource.reconstruct raw
        cases h : b.pollDigest <;>
          simpa [appendEffect, Coinbase.appendView, Envelope.payloadCursor, Span.extract, h] using result
  · have known : (v.shielded.envelope.join 2).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.sapling
    cases hx : v.shielded.sapling with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.effect.2 = x := by
        apply effect_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.1
      refine ⟨.sapling (saplingValue a).spends (saplingValue a).outputs, ?_, ?_⟩
      · simp [effectAt, supported.1, t, hx]
      · have result := sapling_effect a selection.2
        simpa [Shielded.Owner.effectCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result
  · have known : (v.shielded.envelope.join 3).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.orchard
    cases hx : v.shielded.orchard with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.effect.2 = x := by
        apply effect_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.1
      refine ⟨.protocol .orchard (protocolValue a).actions (protocolValue a).flags, ?_, ?_⟩
      · simp [effectAt, supported.1, t, hx]
      · have result := protocol_effect .orchard a selection.2
        simpa [Shielded.Owner.effectCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result
  · have known : (v.shielded.envelope.join 4).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.ironwood
    cases hx : v.shielded.ironwood with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.effect.2 = x := by
        apply effect_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.1
      refine ⟨.protocol .ironwood (protocolValue a).actions (protocolValue a).flags, ?_, ?_⟩
      · simp [effectAt, supported.1, t, hx]
      · have result := protocol_effect .ironwood a selection.2
        simpa [Shielded.Owner.effectCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result

private theorem auth_restores {c : Cursor} {v : Joined} (source : Source c v)
    (x : Envelope.Located Span) (mem : x ∈ v.envelope.auths) :
    ∃ b, authAt v x.item.key = some b ∧
      appendAuthorization .empty b = x.item.body.extract v.envelope.cursor.bytes := by
  obtain ⟨n, wire, _⟩ := source.envelope
  have supported := source.supportedAuths x mem
  simp only [authSupported, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at supported
  have variant : (v.envelope.join x.item.key.typeId).variant = some 0 := by
    have := wire.join_variant (k := x.item.key) (by
      simp only [List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨x,mem,rfl⟩))
    simpa [supported.1] using this
  have casesType : x.item.key.typeId = 0 ∨ x.item.key.typeId = 2 ∨
      x.item.key.typeId = 3 ∨ x.item.key.typeId = 4 := by omega
  rcases casesType with t | t | t | t
  · have known : (v.envelope.join 0).variant = some 0 := by simpa [t] using variant
    cases hx : v.transparent with
    | none =>
      have selection := source.transparentSelection
      simp [TransparentSelection, hx, known] at selection
    | some a =>
      have body := source.transparent a hx
      have original := body.1
      obtain ⟨j, found⟩ := Envelope.lookup_complete wire.2.2.2.2.auths mem
      have authFound : a.owner.auth = some (j,x) := by
        have eq := original.2.2.2.1
        simp only [Envelope.View.join] at eq
        rw [← t] at eq
        exact eq.symm.trans found
      have cursor : a.owner.authCursor = some (Envelope.payloadCursor v.envelope x) := by
        simp [Transparent.Owner.authCursor, authFound, original.2.1]
      cases ha : (transparentValue a).auth with
      | none =>
        have result := Transparent.BodySpec.reconstruct body.2
        have wf := Transparent.BodySpec.materialize_wellFormed body.2
        have authNone : (a.body.materialize a.owner.effectCursor.bytes
            (a.owner.authCursor.elim .empty Cursor.bytes)).auth = none := ha
        simp only [Transparent.encode, wf, ↓reduceIte, Except.ok.injEq,
          Transparent.Payloads.mk.injEq, authNone, Option.map_none] at result
        rw [cursor] at result
        simp at result
      | some b =>
        refine ⟨.transparent b, ?_, ?_⟩
        · simp [authAt, supported.1, t, hx, ha]
        · obtain ⟨ac,hac,result⟩ := transparent_auth a b body.2 ha
          rw [cursor] at hac
          cases hac
          simpa [Envelope.payloadCursor, Span.extract] using result
  · have known : (v.shielded.envelope.join 2).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.sapling
    cases hx : v.shielded.sapling with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.auth.2 = x := by
        apply auth_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.2.1
      refine ⟨.sapling (saplingValue a).auth, ?_, ?_⟩
      · simp [authAt, supported.1, t, hx]
      · have result := sapling_auth a selection.2
        simpa [Shielded.Owner.authCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result
  · have known : (v.shielded.envelope.join 3).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.orchard
    cases hx : v.shielded.orchard with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.auth.2 = x := by
        apply auth_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.2.1
      refine ⟨.protocol .orchard (protocolValue a).auth, ?_, ?_⟩
      · simp [authAt, supported.1, t, hx]
      · have result := protocol_auth .orchard a selection.2
        simpa [Shielded.Owner.authCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result
  · have known : (v.shielded.envelope.join 4).variant = some 0 := by
      simpa [source.shieldedEnvelope, t] using variant
    have selection := source.shielded.ironwood
    cases hx : v.shielded.ironwood with
    | none => simp [Shielded.SelectionSpec, hx, known] at selection
    | some a =>
      simp only [hx, Shielded.SelectionSpec] at selection
      have located : a.owner.auth.2 = x := by
        apply auth_owner wire mem
        simpa [source.shieldedEnvelope, t, Envelope.View.join] using selection.1.2.2.2.1
      refine ⟨.protocol .ironwood (protocolValue a).auth, ?_, ?_⟩
      · simp [authAt, supported.1, t, hx]
      · have result := protocol_auth .ironwood a selection.2
        simpa [Shielded.Owner.authCursor, Envelope.payloadCursor, selection.1.2.1,
          source.shieldedEnvelope, located, Span.extract] using result

private theorem filterMap_restore {α β γ : Type} (xs : List α) (decode : α → Option β)
    (encode : β → γ) (expected : α → γ)
    (h : ∀ x ∈ xs, ∃ b, decode x = some b ∧ encode b = expected x) :
    (xs.filterMap decode).map encode = xs.map expected := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,hb,he⟩ := h x (by simp)
    simp only [List.filterMap_cons, hb, List.map_cons]
    rw [he, ih (fun y hy => h y (by simp [hy]))]

/-- Every effect is covered exactly once in its original map position, including
its original type and variant. The associated encoded body is the original one. -/
theorem Source.effect_entries {c : Cursor} {v : Joined} (source : Source c v) :
    (fields v).effects.bundles.map (fun x => (⟨x.key, appendEffect .empty x.body⟩ : Envelope.Entry ByteArray)) =
      v.envelope.effects.map (Envelope.materializeBundle v.envelope.cursor.bytes) := by
  apply filterMap_restore
  intro x mem
  obtain ⟨b, found, restored⟩ := effect_restores source x mem
  refine ⟨⟨x.item.key,b⟩, ?_, ?_⟩
  · simp [found]
  · simp [Envelope.materializeBundle, restored]

/-- The same ordered, tagged coverage for authorizing entries. -/
theorem Source.auth_entries {c : Cursor} {v : Joined} (source : Source c v) :
    (fields v).auths.map (fun x => (⟨x.key, appendAuthorization .empty x.body⟩ : Envelope.Entry ByteArray)) =
      v.envelope.auths.map (Envelope.materializeBundle v.envelope.cursor.bytes) := by
  apply filterMap_restore
  intro x mem
  obtain ⟨b, found, restored⟩ := auth_restores source x mem
  refine ⟨⟨x.item.key,b⟩, ?_, ?_⟩
  · simp [found]
  · simp [Envelope.materializeBundle, restored]

theorem Source.effect_keys {c : Cursor} {v : Joined} (source : Source c v) :
    (fields v).effects.bundles.map Envelope.Entry.key = Envelope.keys v.envelope.effects := by
  have h := congrArg (List.map Envelope.Entry.key) source.effect_entries
  simpa [List.map_map, Envelope.materializeBundle, Envelope.keys, Function.comp_def] using h

theorem Source.auth_keys {c : Cursor} {v : Joined} (source : Source c v) :
    (fields v).auths.map Envelope.Entry.key = Envelope.keys v.envelope.auths := by
  have h := congrArg (List.map Envelope.Entry.key) source.auth_entries
  simpa [List.map_map, Envelope.materializeBundle, Envelope.keys, Function.comp_def] using h

/-- All bytes, including every map tag, count and typed payload, are recovered
from the field decomposition alone over the exact supplied cursor interval. -/
theorem Source.reconstruct {c : Cursor} {v : Joined} (source : Source c v) :
    (fields v).reassemble = c.bytes.extract c.position c.limit := by
  obtain ⟨n, wire, last⟩ := source.envelope
  unfold Fields.reassemble
  rw [source.effect_entries, source.auth_entries]
  change Envelope.append .empty v.envelope.materialize = _
  rw [wire.append_reconstruct, last]

theorem decode_reconstruct {cap : Nat} {c : Cursor} {v : Joined}
    (h : decode cap c = .ok v) :
    (fields v).reassemble = c.bytes.extract c.position c.limit :=
  ((decode_iff ..).mp h).1.reconstruct

end Zcash.Transaction.Digest.V7
