module

public import Zcash.Experimental.NU8.Policy.AdmissionExec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Transaction.V7

theorem checkEnvelope_iff (v : Envelope.View) :
    checkEnvelope v = .ok () ↔ EnvelopeAllowed v := by
  cases h₁ : (allKeys v).all knownKey <;>
  cases h₂ : (allKeys v).all activeKey <;>
  cases h₃ : mapsAllowed v <;>
  cases h₄ : companionsAllowed v <;>
    simp [checkEnvelope, EnvelopeAllowed, h₁, h₂, h₃, h₄]

theorem checkAdmission_iff (xs : List (String × Bool)) :
    checkAdmission xs = .ok () ↔ ∀ x ∈ xs, x.2 = true := by
  induction xs with
  | nil => simp [checkAdmission]
  | cons x xs ih =>
    cases x with
    | mk code ok => cases ok <;> simp [checkAdmission, ih]

theorem optionAll_iff {α : Type} (x : Option α) (f : α → Bool) :
    x.all f = true ↔ ∀ a, x = some a → f a = true := by
  cases x <;> simp

theorem metadataAllowed_iff (v : Zcash.Transaction.Digest.V7.Joined) :
    metadataAllowed v = true ↔ MetadataSource v := by
  simp [metadataAllowed, MetadataSource, MetadataRecord, metadataSpan, optionAll_iff, and_assoc]

theorem admit_iff (c : Context) (i : Nat) (t : Tx) :
    admit c i t = .ok () ↔ Admitted c i t := by
  cases t <;>
    simp [admit, checkAdmission_iff, AdmissionChecks, Admitted, EnvelopeAllowed,
      metadataAllowed_iff, and_assoc]

/-- Every PQ authorization record is bounded independently of execution sites. -/
theorem admitted_pq_script_size {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t)
    {a : Transparent.Auth Zcash.Encoding.Fields.Span} (ha : t.body.auth = some a)
    {r : Transparent.AuthView} (hr : r ∈ a.pq) :
    r.scriptSig.length ≤ 174080 := by
  have size := h.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp [pqScriptSizeAllowed, ht, ha, List.all_eq_true] at size
  exact size r hr

theorem envelope_delta_active {v : Envelope.View} (h : EnvelopeAllowed v)
    {e : Envelope.Located Int} (he : e ∈ v.deltas) :
    e.item.key.typeId ≤ 6 ∧ e.item.key.variant = 0 := by
  have ha := h.2.1
  simp only [allKeys, List.all_append, Bool.and_eq_true, Envelope.keys, List.all_map,
    List.all_eq_true] at ha
  have hk := ha.1.1 e he
  simpa [activeKey] using hk

theorem envelope_effect_active {v : Envelope.View} (h : EnvelopeAllowed v)
    {e : Envelope.Located Zcash.Encoding.Fields.Span} (he : e ∈ v.effects) :
    e.item.key.typeId ≤ 6 ∧ e.item.key.variant = 0 := by
  have ha := h.2.1
  simp only [allKeys, List.all_append, Bool.and_eq_true, Envelope.keys, List.all_map,
    List.all_eq_true] at ha
  have hk := ha.1.2 e he
  simpa [activeKey] using hk

theorem envelope_auth_active {v : Envelope.View} (h : EnvelopeAllowed v)
    {e : Envelope.Located Zcash.Encoding.Fields.Span} (he : e ∈ v.auths) :
    e.item.key.typeId ≤ 6 ∧ e.item.key.variant = 0 := by
  have ha := h.2.1
  simp only [allKeys, List.all_append, Bool.and_eq_true, Envelope.keys, List.all_map,
    List.all_eq_true] at ha
  have hk := ha.2 e he
  simpa [activeKey] using hk

theorem admitted_v7_coinbase_ordinal {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    Fees.isCB7 v.envelope = (i == 0) := h.2.2.2.2.1

theorem admitted_v7_envelope {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v)) :
    EnvelopeAllowed v.envelope := h.1

theorem metadataSpan_iff (bytes : ByteArray) (s : Zcash.Encoding.Fields.Span) :
    metadataSpan bytes s = true ↔
      s.length = 1 ∧ Zcash.Encoding.Fields.byteAt bytes s.start = some 0 := by
  simp [metadataSpan]

theorem admitted_transparent_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t)
    {a : Transparent.Auth Zcash.Encoding.Fields.Span} (ha : t.body.auth = some a)
    {r : Transparent.AuthView} (hr : r ∈ a.legacy ∨ r ∈ a.pq) :
    metadataSpan v.envelope.cursor.bytes r.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, ht, ha] at hm
  rcases hr with hr | hr
  · exact hm.1.1.1.1 r hr
  · exact hm.1.1.1.2 r hr

theorem admitted_transparent_metadata_fields {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {t : Transparent.Owned} (ht : v.transparent = some t)
    {a : Transparent.Auth Zcash.Encoding.Fields.Span} (ha : t.body.auth = some a)
    {r : Transparent.AuthView} (hr : r ∈ a.legacy ∨ r ∈ a.pq) :
    r.info.length = 1 ∧ Zcash.Encoding.Fields.byteAt v.envelope.cursor.bytes r.info.start = some 0 :=
  (metadataSpan_iff _ _).1 (admitted_transparent_metadata h ht ha hr)

theorem admitted_sapling_binding_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Sapling.View} (hs : v.shielded.sapling = some s) :
    metadataSpan v.envelope.cursor.bytes s.body.auth.binding.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.1.1.2.2


theorem admitted_sapling_spend_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Sapling.View} (hs : v.shielded.sapling = some s)
    {r : Shielded.Record} (hr : r ∈ s.body.auth.spendSigs) :
    metadataSpan v.envelope.cursor.bytes r.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.1.1.2.1 r hr

theorem admitted_orchard_binding_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.orchard = some s) :
    metadataSpan v.envelope.cursor.bytes s.body.auth.binding.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.1.2.2

theorem admitted_ironwood_binding_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.ironwood = some s) :
    metadataSpan v.envelope.cursor.bytes s.body.auth.binding.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.2.2

theorem admitted_orchard_action_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.orchard = some s)
    {r : Shielded.Record} (hr : r ∈ s.body.auth.actionSigs) :
    metadataSpan v.envelope.cursor.bytes r.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.1.2.1 r hr

theorem admitted_ironwood_action_metadata {c : Context} {i : Nat}
    {v : Zcash.Transaction.Digest.V7.Joined} (h : Admitted c i (.v7 v))
    {s : Shielded.Owned Shielded.Protocol.View} (hs : v.shielded.ironwood = some s)
    {r : Shielded.Record} (hr : r ∈ s.body.auth.actionSigs) :
    metadataSpan v.envelope.cursor.bytes r.info = true := by
  have hm := (metadataAllowed_iff v).2 h.2.2.1
  simp [metadataAllowed, hs] at hm
  exact hm.2.1 r hr

/-- Component controls independent of the wire decoder's own flag rejection. -/
theorem orchard_policy_rejects_cross_address
    (x : Shielded.Owned Shielded.Protocol.View)
    (h : x.body.effects.flags = some 6) :
    protocolFlags .orchard (some x) = false := by
  simp [protocolFlags, h, Shielded.Protocol.FlagsShape, Shielded.Protocol.PoolFlags,
    Shielded.Protocol.enableCrossAddress] <;> decide

theorem ironwood_policy_accepts_cross_address
    (x : Shielded.Owned Shielded.Protocol.View)
    (h : x.body.effects.flags = some 6) :
    protocolFlags .ironwood (some x) = true := by
  simp [protocolFlags, h, Shielded.Protocol.FlagsShape, Shielded.Protocol.PoolFlags,
    Shielded.Protocol.enableOutputs] <;> decide
theorem orchard_cross_address_forbidden :
    decide (Shielded.Protocol.FlagsShape .orchard 4) = false := by decide

theorem ironwood_cross_address_allowed :
    decide (Shielded.Protocol.FlagsShape .ironwood 4) = true := by decide

theorem ironwood_reserved_flag_forbidden :
    decide (Shielded.Protocol.FlagsShape .ironwood 8) = false := by decide

end Zcash.Experimental.NU8.Policy
