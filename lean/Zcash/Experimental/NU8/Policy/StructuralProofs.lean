module

public import Zcash.Experimental.NU8.Policy.PreflightProofs
public import Zcash.Transaction.V7.Transparent.IndexProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Transaction.V7 Zcash.Encoding.Fields

/-- Registry lookup compares the full natural-valued wire identifiers, not a
truncating conversion to the registry's byte representation. -/
def RegisteredFor (k : Envelope.Key) (permission : Zcash.Network.NU8.BundleRegistration → Bool) : Prop :=
  ∃ r ∈ Zcash.Network.NU8.registeredBundles,
    r.id.1.toNat = k.typeId ∧ r.id.2.toNat = k.variant ∧ permission r = true ∧
    ∃ a ∈ Zcash.Network.NU8.activeBundleIds,
      a.1.toNat = k.typeId ∧ a.2.toNat = k.variant

private theorem registry_delta {k : Envelope.Key} (h : k.typeId ≤ 6 ∧ k.variant = 0) :
    RegisteredFor k (·.valuePoolDelta) := by
  rcases h with ⟨ht, hv⟩
  have cases : k.typeId = 0 ∨ k.typeId = 1 ∨ k.typeId = 2 ∨ k.typeId = 3 ∨
      k.typeId = 4 ∨ k.typeId = 5 ∨ k.typeId = 6 := by omega
  rcases cases with h | h | h | h | h | h | h <;>
    simp [RegisteredFor, Zcash.Network.NU8.registeredBundles,
      Zcash.Network.NU8.activeBundleIds, h, hv]

private theorem registry_effect {k : Envelope.Key} (h : k.typeId ≤ 4 ∧ k.variant = 0) :
    RegisteredFor k (·.effects) := by
  rcases h with ⟨ht, hv⟩
  have cases : k.typeId = 0 ∨ k.typeId = 1 ∨ k.typeId = 2 ∨ k.typeId = 3 ∨ k.typeId = 4 := by omega
  rcases cases with h | h | h | h | h <;>
    simp [RegisteredFor, Zcash.Network.NU8.registeredBundles,
      Zcash.Network.NU8.activeBundleIds, h, hv]

private theorem registry_auth {k : Envelope.Key} (h : k.typeId ≤ 4 ∧ k.typeId ≠ 1 ∧ k.variant = 0) :
    RegisteredFor k (·.authorization) := by
  rcases h with ⟨ht, hn, hv⟩
  have cases : k.typeId = 0 ∨ k.typeId = 2 ∨ k.typeId = 3 ∨ k.typeId = 4 := by omega
  rcases cases with h | h | h | h <;>
    simp [RegisteredFor, Zcash.Network.NU8.registeredBundles,
      Zcash.Network.NU8.activeBundleIds, h, hv]

theorem admitted_registry {c : Context} {i : Nat} {v : Zcash.Transaction.Digest.V7.Joined}
    (h : Admitted c i (.v7 v)) :
    (∀ e ∈ v.envelope.deltas, RegisteredFor e.item.key (·.valuePoolDelta)) ∧
    (∀ e ∈ v.envelope.effects, RegisteredFor e.item.key (·.effects)) ∧
    (∀ e ∈ v.envelope.auths, RegisteredFor e.item.key (·.authorization)) := by
  have maps := h.1.2.2.1
  simp only [mapsAllowed, Bool.and_eq_true, List.all_eq_true] at maps
  refine ⟨?_, ?_, ?_⟩
  · intro e he; exact registry_delta (envelope_delta_active h.1 he)
  · intro e he
    exact registry_effect ⟨by simpa using maps.1 e he, (envelope_effect_active h.1 he).2⟩
  · intro e he
    have hm := maps.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm
    exact registry_auth ⟨hm.1, hm.2, (envelope_auth_active h.1 he).2⟩

theorem admitted_map_companions {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    (∀ e ∈ v.envelope.deltas, e.item.key.typeId ≤ 4 →
      (v.envelope.join e.item.key.typeId).effect ≠ none) ∧
    (∀ e ∈ v.envelope.auths, (v.envelope.join e.item.key.typeId).effect ≠ none) ∧
    (∀ t ∈ [2, 3, 4], (v.envelope.join t).effect.isSome = (v.envelope.join t).auth.isSome) := by
  have hc := h.1.2.2.2
  simp [companionsAllowed, List.all_eq_true] at hc
  refine ⟨?_, ?_, ?_⟩
  · intro e he bound
    have x := hc.1.1 e he
    rcases x with x | x
    · omega
    · cases z : (v.envelope.join e.item.key.typeId).effect <;> simp_all
  · intro e he
    have x := hc.1.2 e he
    cases z : (v.envelope.join e.item.key.typeId).effect <;> simp_all
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2

theorem admitted_shielded_present {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    ((v.envelope.join 2).effect ≠ none ↔ ∃ s, v.shielded.sapling = some s) ∧
    ((v.envelope.join 3).effect ≠ none ↔ ∃ s, v.shielded.orchard = some s) ∧
    ((v.envelope.join 4).effect ≠ none ↔ ∃ s, v.shielded.ironwood = some s) := by
  have ht := h.2.1
  simp [typedAllowed, present, optionAll_iff] at ht
  have a := ht.1.1.1.1.1.1.1.2
  have b := ht.1.1.1.1.1.1.2
  have c := ht.1.1.1.1.1.2
  cases hs : v.shielded.sapling <;> cases ho : v.shielded.orchard <;>
    cases hi : v.shielded.ironwood <;>
    cases h2 : (v.envelope.join 2).effect <;>
    cases h3 : (v.envelope.join 3).effect <;>
    cases h4 : (v.envelope.join 4).effect <;> simp_all

theorem admitted_pq_creation {c : Context} {i : Nat} {v : Zcash.Transaction.Digest.V7.Joined}
    (h : Admitted c i (.v7 v)) {t : Transparent.Owned} (ht : v.transparent = some t) :
    ∀ o ∈ t.body.effects.pqOutputs, o.data.format = 0 ∧ o.data.scheme = 1 := by
  have hp := h.2.2.2.1
  simpa [pqOutputsAllowed, ht, List.all_eq_true] using hp

theorem admitted_transparent_companion {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t) :
    t.owner.envelope = v.envelope ∧ (v.envelope.join 0).effect = some t.owner.effect ∧
    (v.envelope.join 0).auth = t.owner.auth ∧ (v.envelope.join 0).delta = t.owner.delta ∧
    (t.body.auth.isSome = true ↔ 0 < t.body.effects.inputs.length + t.body.effects.pqInputs.length) ∧
    (∀ a, t.body.auth = some a → a.legacy.length = t.body.effects.inputs.length ∧
      a.pq.length = t.body.effects.pqInputs.length) := by
  have typed := h.2.1
  simp [typedAllowed, ht, optionAll_iff] at typed
  obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩ := typed.1.1.1.2
  exact ⟨a, b, d, e, by rw [f]; simp, g⟩

theorem admitted_metadata_active {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    (∀ n ∈ [0, 2, 3, 4], ∃ a ∈ Zcash.Network.NU8.activeSighashVariants,
      a.1.toNat = n ∧ a.2.toNat = 0) ∧ MetadataSource v := by
  refine ⟨?_, h.2.2.1⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp [Zcash.Network.NU8.activeSighashVariants]

/-- Each occurrence is checked against the selected sighash inventory as
well as the serialized variant-0 representation, including binding records. -/
def ActiveMetadata (bundle : Nat) (bytes : ByteArray) (span : Span) : Prop :=
  (∃ a ∈ Zcash.Network.NU8.activeSighashVariants,
    a.1.toNat = bundle ∧ a.2.toNat = 0) ∧
  span.length = 1 ∧ byteAt bytes span.start = some 0

theorem admitted_all_metadata_uses {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    (∀ t, v.transparent = some t → ∀ a, t.body.auth = some a →
      (∀ r ∈ a.legacy, ActiveMetadata 0 v.envelope.cursor.bytes r.info) ∧
      (∀ r ∈ a.pq, ActiveMetadata 0 v.envelope.cursor.bytes r.info)) ∧
    (∀ s, v.shielded.sapling = some s →
      (∀ r ∈ s.body.auth.spendSigs, ActiveMetadata 2 v.envelope.cursor.bytes r.info) ∧
      ActiveMetadata 2 v.envelope.cursor.bytes s.body.auth.binding.info) ∧
    (∀ s, v.shielded.orchard = some s →
      (∀ r ∈ s.body.auth.actionSigs, ActiveMetadata 3 v.envelope.cursor.bytes r.info) ∧
      ActiveMetadata 3 v.envelope.cursor.bytes s.body.auth.binding.info) ∧
    (∀ s, v.shielded.ironwood = some s →
      (∀ r ∈ s.body.auth.actionSigs, ActiveMetadata 4 v.envelope.cursor.bytes r.info) ∧
      ActiveMetadata 4 v.envelope.cursor.bytes s.body.auth.binding.info) := by
  have hm := h.2.2.1
  simpa [ActiveMetadata, MetadataSource, MetadataRecord, Zcash.Network.NU8.activeSighashVariants] using hm

theorem admitted_sapling_companion {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Sapling.View} (hs : v.shielded.sapling = some s) :
    s.owner.envelope = v.envelope ∧ (v.envelope.join 2).effect = some s.owner.effect ∧
    (v.envelope.join 2).auth = some s.owner.auth ∧
    (v.envelope.join 2).delta = s.owner.delta := by
  have typed := h.2.1
  simp [typedAllowed, hs, optionAll_iff, shieldedOwnerAllowed] at typed
  exact ⟨typed.1.1.2.1.1.1, typed.1.1.2.1.1.2,
    typed.1.1.2.1.2, typed.1.1.2.2⟩

theorem admitted_v7_zip219 {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    Zip219.Permitted true (Fees.saplingFacts v.shielded) := by
  have typed := h.2.1
  have env : v.shielded.envelope = v.envelope := by
    simp [typedAllowed, optionAll_iff] at typed
    exact typed.1.1.1.1.2
  have hs := h.2.2.2.2.2.2.2.2.2.2.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  cases s : v.shielded.sapling with
  | none => simp [Zip219.Permitted, Fees.saplingFacts, s, Zip219.Facts.balance]
  | some x =>
    simp [Fees.ownedBalance, s, Shielded.Owner.balance] at hs
    simp only [Zip219.Permitted, Fees.saplingFacts, s, Zip219.Facts.balance, env]
    intro _
    refine ⟨hs.1, ?_⟩
    intro cb
    have z := hs.2
    simp [cb, s] at z
    simpa using z.2

theorem admitted_orchard_companion {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.orchard = some s) :
    s.owner.envelope = v.envelope ∧ (v.envelope.join 3).effect = some s.owner.effect ∧
    (v.envelope.join 3).auth = some s.owner.auth ∧
    (v.envelope.join 3).delta = s.owner.delta := by
  have typed := h.2.1
  simp [typedAllowed, hs, optionAll_iff, shieldedOwnerAllowed] at typed
  exact ⟨typed.1.2.1.1.1, typed.1.2.1.1.2, typed.1.2.1.2, typed.1.2.2⟩

theorem admitted_ironwood_companion {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.ironwood = some s) :
    s.owner.envelope = v.envelope ∧ (v.envelope.join 4).effect = some s.owner.effect ∧
    (v.envelope.join 4).auth = some s.owner.auth ∧
    (v.envelope.join 4).delta = s.owner.delta := by
  have typed := h.2.1
  simp [typedAllowed, hs, optionAll_iff, shieldedOwnerAllowed] at typed
  exact ⟨typed.2.1.1.1, typed.2.1.1.2, typed.2.1.2, typed.2.2⟩

theorem admitted_v7_coinbase_fields {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {b : Coinbase.View} (hb : v.coinbase = some b) :
    b.height = c.height ∧ Coinbase.Shape c.profile.consensus.subsidy.maxMoney b := by
  have hh := h.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.1
  simpa [hb] using And.intro hh hs

theorem admitted_v7_coinbase_restrictions {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    (cb : Fees.isCB7 v.envelope = true) :
    (∀ t, v.transparent = some t → t.body.effects.inputs = [] ∧ t.body.effects.pqInputs = []) ∧
    (∀ s, v.shielded.sapling = some s → s.body.effects.spends = [] ∧ s.body.effects.outputs = []) ∧
    v.shielded.orchard = none ∧
    (∀ s, v.shielded.ironwood = some s →
      ∀ flags, s.body.effects.flags = some flags → Shielded.Protocol.enableSpends flags = false) := by
  have hc := h.2.2.2.2.2.2.2.1
  have hs := h.2.2.2.2.2.2.2.2.2.2.1
  have ho := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp [cb, modernCoinbase, optionAll_iff] at hc
  simp [cb, optionAll_iff] at hs ho
  exact ⟨hc.1, hs.2, ho.2, hc.2⟩

theorem admitted_v7_shape {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    ((∃ t, v.transparent = some t ∧ 0 < t.body.effects.inputs.length + t.body.effects.pqInputs.length) ∨
      (∃ e ∈ v.envelope.effects, e.item.key.typeId = 1) ∨
      (∃ s, v.shielded.sapling = some s ∧ s.body.effects.spends ≠ []) ∨
      (∃ s f, v.shielded.orchard = some s ∧ s.body.effects.flags = some f ∧ Shielded.Protocol.enableSpends f = true) ∨
      (∃ s f, v.shielded.ironwood = some s ∧ s.body.effects.flags = some f ∧ Shielded.Protocol.enableSpends f = true)) ∧
    ((∃ t, v.transparent = some t ∧ 0 < t.body.effects.outputs.length + t.body.effects.pqOutputs.length) ∨
      (∃ s, v.shielded.sapling = some s ∧ s.body.effects.outputs ≠ []) ∨
      (∃ s f, v.shielded.orchard = some s ∧ s.body.effects.flags = some f ∧ Shielded.Protocol.enableOutputs f = true) ∨
      (∃ s f, v.shielded.ironwood = some s ∧ s.body.effects.flags = some f ∧ Shielded.Protocol.enableOutputs f = true) ∨
      Fees.delta v.envelope 6 < 0) := by
  have shape := h.2.2.2.2.2.2.2.2.2.1
  simp only [Bool.and_eq_true] at shape
  cases ht : v.transparent <;>
    simpa [modernShape, Fees.isCB7, Fees.enabled, List.any_eq_true,
      Option.any_eq_true, or_assoc, ht] using shape.1

theorem admitted_v7_pool_flags {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    (∀ s, v.shielded.orchard = some s →
      ∃ f, s.body.effects.flags = some f ∧ Shielded.Protocol.FlagsShape .orchard f ∧
        (Shielded.Protocol.enableSpends f = true ∨ Shielded.Protocol.enableOutputs f = true)) ∧
    (∀ s, v.shielded.ironwood = some s →
      ∃ f, s.body.effects.flags = some f ∧ Shielded.Protocol.FlagsShape .ironwood f ∧
        (Shielded.Protocol.enableSpends f = true ∨ Shielded.Protocol.enableOutputs f = true)) := by
  have hp := h.2.2.2.2.2.2.2.2.1
  simpa [protocolFlags, optionAll_iff, Option.any_eq_true] using hp

theorem admitted_v5_shape {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V5Projection.Body}
    (h : Admitted c i (.old (.v5 x))) :
    (x.inputs ≠ [] ∨ x.sapling.spends ≠ [] ∨ x.orchardEnableSpends = some true) ∧
    (x.outputs ≠ [] ∨ x.sapling.outputs ≠ [] ∨ x.orchardEnableOutputs = some true) := by
  have hs := h.2.2.2.1
  simpa [oldShape, or_assoc] using hs

theorem admitted_v6_shape {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V6Projection.Body}
    (h : Admitted c i (.old (.v6 x))) :
    (x.inputs ≠ [] ∨ x.sapling.spends ≠ [] ∨
      (∃ o, x.orchardBundle = some o ∧ o.enableSpends = true) ∨
      (∃ o, x.ironwoodBundle = some o ∧ o.enableSpends = true)) ∧
    (x.outputs ≠ [] ∨ x.sapling.outputs ≠ [] ∨
      (∃ o, x.orchardBundle = some o ∧ o.enableOutputs = true) ∨
      (∃ o, x.ironwoodBundle = some o ∧ o.enableOutputs = true)) := by
  have hs := h.2.2.2.1
  simpa [oldShape, Option.any_eq_true, or_assoc] using hs

/-- ZIP 219 facts from the same legacy projection used by admission. -/
def legacySaplingFacts (b : Fees.LegacyBody) : Zip219.Facts :=
  match b with
  | .v5 x => ⟨5, x.branchId.toNat, !(x.sapling.spends.isEmpty && x.sapling.outputs.isEmpty),
      x.sapling.balance.map Prod.fst, x.sapling.spends.length, x.sapling.outputs.length,
      b.coinbase, some x.inputs.length⟩
  | .v6 x => ⟨6, x.branchId.toNat, !(x.sapling.spends.isEmpty && x.sapling.outputs.isEmpty),
      x.sapling.balance.map Prod.fst, x.sapling.spends.length, x.sapling.outputs.length,
      b.coinbase, some x.inputs.length⟩

theorem admitted_old_zip219 {c : Context} {i : Nat} {b : Fees.LegacyBody}
    (h : Admitted c i (.old b)) : Zip219.Permitted true (legacySaplingFacts b) := by
  have hs := h.2.2.2.2.1
  cases b with
  | v5 x =>
    simp [oldSapling] at hs
    cases hb : x.sapling.balance <;>
      simp_all [Zip219.Permitted, legacySaplingFacts, Zip219.Facts.balance,
        Zcash.Validation.Historical.V5Projection.Body.saplingBalance] <;>
      intro cb <;> simp_all
  | v6 x =>
    simp [oldSapling] at hs
    cases hb : x.sapling.balance <;>
      simp_all [Zip219.Permitted, legacySaplingFacts, Zip219.Facts.balance,
        Zcash.Validation.Historical.V6Projection.Body.saplingBalance] <;>
      intro cb <;> simp_all

theorem admitted_old_coinbase_shape {c : Context} {i : Nat} {b : Fees.LegacyBody}
    (h : Admitted c i (.old b)) (cb : b.coinbase = true) :
    ∃ input, b.inputs = [input] ∧ input.point.isNull = true ∧
      2 ≤ input.scriptSig.size ∧ input.scriptSig.size ≤ 100 ∧
      Zcash.Validation.Historical.hasPrefix input.scriptSig
        (Zcash.Validation.Historical.bip34Prefix c.height) = true := by
  have shape := h.2.1
  have hp := h.2.2.1
  simp [cb] at shape hp
  cases hi : b.inputs with
  | nil => simp [oldCoinbaseShape, hi] at shape
  | cons input rest =>
    cases rest with
    | nil =>
      simp [oldCoinbaseShape, hi] at shape
      simp [oldBip34, hi] at hp
      exact ⟨input, rfl, shape.1.1.1, shape.1.1.2, shape.1.2, hp⟩
    | cons x xs => simp [oldCoinbaseShape, hi] at shape

theorem admitted_v5_coinbase_spends {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V5Projection.Body}
    (h : Admitted c i (.old (.v5 x))) (cb : (Fees.LegacyBody.v5 x).coinbase = true) :
    x.sapling.spends = [] ∧
    (∀ o, x.orchardBundle = some o → o.enableSpends = false) := by
  have hc := h.2.1
  simp [cb, Fees.LegacyBody.noCoinbaseSpends, optionAll_iff] at hc
  exact hc.2

theorem admitted_v6_coinbase_spends {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V6Projection.Body}
    (h : Admitted c i (.old (.v6 x))) (cb : (Fees.LegacyBody.v6 x).coinbase = true) :
    x.sapling.spends = [] ∧
    (∀ o, x.orchardBundle = some o → o.enableSpends = false) ∧
    (∀ o, x.ironwoodBundle = some o → o.enableSpends = false) := by
  have hc := h.2.1
  simp [cb, Fees.LegacyBody.noCoinbaseSpends, optionAll_iff] at hc
  exact ⟨hc.2.1.1, hc.2.1.2, hc.2.2⟩

theorem admitted_v5_orchard {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V5Projection.Body}
    (h : Admitted c i (.old (.v5 x))) :
    (∀ o, x.orchardBundle = some o → 0 ≤ o.valueBalance) ∧
    ((Fees.LegacyBody.v5 x).coinbase = true → x.orchard.actions = []) := by
  have ho := h.2.2.2.2.2.1
  simp [oldOrchard, optionAll_iff] at ho
  refine ⟨ho.1, ?_⟩
  intro cb
  simpa [cb] using ho.2

theorem admitted_v6_orchard {c : Context} {i : Nat}
    {x : Zcash.Validation.Historical.V6Projection.Body}
    (h : Admitted c i (.old (.v6 x))) :
    (∀ o, x.orchardBundle = some o → 0 ≤ o.valueBalance) ∧
    ((Fees.LegacyBody.v6 x).coinbase = true → x.orchard.actions = []) := by
  have ho := h.2.2.2.2.2.1
  simp [oldOrchard, optionAll_iff] at ho
  refine ⟨ho.1, ?_⟩
  intro cb
  simpa [cb] using ho.2

theorem admitted_v7_orchard {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    0 ≤ Fees.ownedBalance v.shielded.orchard ∧
    (Fees.isCB7 v.envelope = true → v.shielded.orchard = none) := by
  have ho := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp at ho
  refine ⟨ho.1, ?_⟩
  intro cb
  simpa [cb] using ho.2

theorem Ready.original_v7_zip219 {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw)
    {v : Zcash.Transaction.Digest.V7.Joined}
    (projected : f.transactions[i]? = some (.v7 v)) :
    Origin raw (.v7 v) ∧ Zip219.Permitted true (Fees.saplingFacts v.shielded) := by
  obtain ⟨_, _, _, _, t, atTx, origin, admitted, _⟩ := ready.original hit
  have eq := Option.some.inj (atTx.symm.trans projected)
  cases eq
  exact ⟨origin, admitted_v7_zip219 admitted⟩

theorem Ready.original_old_zip219 {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw) {b : Fees.LegacyBody}
    (projected : f.transactions[i]? = some (.old b)) :
    Origin raw (.old b) ∧ Zip219.Permitted true (legacySaplingFacts b) := by
  obtain ⟨_, _, _, _, t, atTx, origin, admitted, _⟩ := ready.original hit
  have eq := Option.some.inj (atTx.symm.trans projected)
  cases eq
  exact ⟨origin, admitted_old_zip219 admitted⟩

theorem Ready.original_transparent_auth {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw)
    {v : Zcash.Transaction.Digest.V7.Joined}
    (projected : f.transactions[i]? = some (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t) :
    ((v.envelope.join 0).auth.isSome = true ↔
      0 < t.body.effects.inputs.length + t.body.effects.pqInputs.length) := by
  obtain ⟨_, _, _, _, tx, atTx, origin, admitted, _⟩ := ready.original hit
  have eq := Option.some.inj (atTx.symm.trans projected)
  cases eq
  cases origin with
  | v7 source _ =>
    have pair := (source.transparent t ht).2.2.2
    have owner := (admitted_transparent_companion admitted ht).2.2.1
    rw [owner]
    by_cases hz : t.body.effects.inputs.length + t.body.effects.pqInputs.length = 0
    · simp only [Transparent.PairSpec, if_pos hz] at pair
      have no : t.owner.auth = none := by
        cases z : t.owner.auth <;> simp [Transparent.Owner.authCursor, z] at pair ⊢
      simp [no, hz]
    · simp only [Transparent.PairSpec, if_neg hz] at pair
      obtain ⟨cur, _, ha, _, _⟩ := pair
      have yes : t.owner.auth.isSome = true := by
        cases z : t.owner.auth <;> simp [Transparent.Owner.authCursor, z] at ha ⊢
      simp [yes, Nat.pos_of_ne_zero hz]

/-- Each selected PQ input script is the payload interval in the original
block buffer; the CompactSize header is outside that interval. -/
theorem Ready.original_pq_script_size {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw)
    {v : Zcash.Transaction.Digest.V7.Joined}
    (projected : f.transactions[i]? = some (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t)
    {site : Transparent.Site} (mem : site ∈ Transparent.sites t .pq) :
    site.record.scriptSig.ValidFor q.cursor.bytes ∧
      (site.record.scriptSig.extract q.cursor.bytes).size = site.record.scriptSig.length ∧
      site.record.scriptSig.length ≤ 174080 := by
  obtain ⟨_, backing, _, _, tx, atTx, origin, admitted, _⟩ := ready.original hit
  have eq := Option.some.inj (atTx.symm.trans projected)
  cases eq
  cases origin with
  | v7 source envelope =>
    have body := (source.transparent t ht).2
    have owner := (admitted_transparent_companion admitted ht).1
    obtain ⟨a, b, recordSpec, bytes, _⟩ :=
      Transparent.site_auth_original_bytes t body .pq site mem
    obtain ⟨⟨middle, info, script⟩, _⟩ := recordSpec
    obtain ⟨_, after, header, payload⟩ := info
    obtain ⟨_, scriptAfter, scriptHeader, scriptPayload⟩ := script
    have scriptBytes : scriptAfter.bytes = a.bytes :=
      scriptHeader.consumes.bytes_eq.trans (payload.1.bytes_eq.trans header.consumes.bytes_eq)
    have originalBytes : a.bytes = q.cursor.bytes := by
      rw [bytes, owner, envelope, backing]
    have valid : site.record.scriptSig.ValidFor q.cursor.bytes := by
      simpa [scriptBytes, originalBytes] using bytesSpec_span_valid scriptPayload
    obtain ⟨_, _, record, _, atRecord, siteEq⟩ := (Transparent.sites_iff t .pq site).1 mem
    cases ha : t.body.auth with
    | none => simp [ha] at atRecord
    | some auth =>
      have member : record ∈ auth.pq := by
        exact List.mem_of_getElem? (by simpa [ha] using atRecord)
      have bound := admitted_pq_script_size admitted ht ha member
      exact ⟨valid, Span.extract_size valid, by simpa [siteEq] using bound⟩

theorem Ready.original_v7_registry {d q f} (ready : Ready d q f) {i : Nat} {raw}
    (hit : f.plan.view.transactions[i]? = some raw)
    {v : Zcash.Transaction.Digest.V7.Joined}
    (projected : f.transactions[i]? = some (.v7 v)) :
    (∀ e ∈ v.envelope.deltas, RegisteredFor e.item.key (·.valuePoolDelta)) ∧
    (∀ e ∈ v.envelope.effects, RegisteredFor e.item.key (·.effects)) ∧
    (∀ e ∈ v.envelope.auths, RegisteredFor e.item.key (·.authorization)) := by
  obtain ⟨_, _, _, _, t, atTx, _, admitted, _⟩ := ready.original hit
  have eq := Option.some.inj (atTx.symm.trans projected)
  cases eq
  exact admitted_registry admitted

end Zcash.Experimental.NU8.Policy
