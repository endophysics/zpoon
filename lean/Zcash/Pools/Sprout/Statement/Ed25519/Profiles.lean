module

public import Zcash.Pools.Sprout.Statement.Ed25519.Decode
public import Zcash.Pools.Sprout.Statement.Ed25519.Encoding
public import Zcash.Pools.Sprout.Statement.Ed25519.Scale

public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Validation.Historical.JoinSplitPlan (SignatureInput SignatureRevision)

private def wellFormedCheck (input : SignatureInput) (s : Nat) : Bool :=
  decide (input.key.size = 32 ∧ input.signature.size = 64 ∧ input.message.size = 32 ∧ s < ell)

private theorem wellFormedCheck_iff (input : SignatureInput) :
    wellFormedCheck input (scalar input) = true ↔ WellFormed input := by
  simp [wellFormedCheck, WellFormed]

private def decoded (raw : Nat) : Option GroupPoint :=
  (decodeChecked raw).map fun q => ⟨q.val, q.property.2.2.1⟩

private theorem decoded_eq_some_iff (raw : Nat) (q : GroupPoint) :
    decoded raw = some q ↔ Decodes raw q.val := by
  cases h : decodeChecked raw with
  | none =>
    have absent := decodeChecked_none_iff.mp h
    simp only [decoded, h, Option.map_none, reduceCtorEq, false_iff]
    exact fun hq => absent ⟨q.val, hq⟩
  | some r =>
    simp only [decoded, h, Option.map_some, Option.some.injEq, Subtype.ext_iff]
    exact ⟨fun hr => hr ▸ r.property, fun hq => decodes_unique r.property hq⟩

private def protocolRAllowed (revision : SignatureRevision) (raw : Nat) : Bool :=
  match revision with
  | .preCanopy => decide (raw ∉ excludedPreCanopyR)
  | .canopy => true

private def protocolEquation (revision : SignatureRevision) (r ka sb : GroupPoint) : Bool :=
  match revision with
  | .preCanopy => decide (add r ka = sb)
  | .canopy => decide (add (scale 8 r) (scale 8 ka) = scale 8 sb)

/-- The protocol profile uses the original R encoding in the old exclusion
list and the full SHA-512 challenge in both eras. The Canopy equation clears
both sides by the cofactor; it imposes neither a canonical encoding nor a
small-order ban on either decoded point. -/
def verifyProtocolWith (sha512 : Sha512) (input : SignatureInput) : Bool :=
  let s := scalar input
  wellFormedCheck input s &&
    (let raw := rEncoding input
    protocolRAllowed input.revision raw &&
      match decoded (keyEncoding input) with
      | none => false
      | some a =>
        match decoded raw with
        | none => false
        | some r =>
          protocolEquation input.revision r (scale (challenge sha512 input) a) (scale s groupBase))

private theorem protocolChecks_iff (revision : SignatureRevision) (raw : Nat)
    (r ka sb : GroupPoint) :
    (protocolRAllowed revision raw = true ∧ protocolEquation revision r ka sb = true) ↔
    match revision with
    | .preCanopy => raw ∉ excludedPreCanopyR ∧ Adds r.val ka.val sb.val
    | .canopy => ∃ sb8 r8 ka8,
        Scales 8 sb.val sb8 ∧ Scales 8 r.val r8 ∧ Scales 8 ka.val ka8 ∧ Adds r8 ka8 sb8 := by
  cases revision with
  | preCanopy =>
    simp [protocolRAllowed, protocolEquation, Subtype.ext_iff, adds_iff]
  | canopy =>
    simp only [protocolRAllowed, true_and, protocolEquation, decide_eq_true_eq, Subtype.ext_iff]
    constructor
    · intro h
      exact ⟨(scale 8 sb).val, (scale 8 r).val, (scale 8 ka).val,
        (scales_iff 8 sb _).mpr rfl, (scales_iff 8 r _).mpr rfl, (scales_iff 8 ka _).mpr rfl,
        (adds_iff _ _ _).mpr h⟩
    · rintro ⟨sb8, r8, ka8, hsb, hr, hka, h⟩
      rw [← (scales_iff 8 sb _).mp hsb, ← (scales_iff 8 r _).mp hr,
        ← (scales_iff 8 ka _).mp hka] at h
      exact (adds_iff _ _ _).mp h

theorem verifyProtocolWith_eq_true_iff (sha512 : Sha512) (input : SignatureInput) :
    verifyProtocolWith sha512 input = true ↔ Valid sha512 input := by
  constructor
  · intro ok
    simp only [verifyProtocolWith, Bool.and_eq_true, wellFormedCheck_iff] at ok
    obtain ⟨wf, allowed, equation⟩ := ok
    cases ha : decoded (keyEncoding input) with
    | none => simp [ha] at equation
    | some a =>
      cases hr : decoded (rEncoding input) with
      | none => simp [ha, hr] at equation
      | some r =>
        simp only [ha, hr] at equation
        exact ⟨wf, a.val, r.val, (scale (scalar input) groupBase).val,
          (scale (challenge sha512 input) a).val,
          (decoded_eq_some_iff _ _).mp ha, (decoded_eq_some_iff _ _).mp hr,
          (scales_iff _ groupBase _).mpr rfl, (scales_iff _ a _).mpr rfl,
          (protocolChecks_iff _ _ _ _ _).mp ⟨allowed, equation⟩⟩
  · rintro ⟨wf, a, r, sb, ka, ha, hr, hsb, hka, checks⟩
    let a' : GroupPoint := ⟨a, ha.2.2.1⟩
    let r' : GroupPoint := ⟨r, hr.2.2.1⟩
    have hsb' : (scale (scalar input) groupBase).val = sb := (scales_iff _ _ _).mp hsb
    have hka' : (scale (challenge sha512 input) a').val = ka := (scales_iff _ _ _).mp hka
    subst sb
    subst ka
    obtain ⟨allowed, equation⟩ := (protocolChecks_iff input.revision (rEncoding input) r'
      (scale (challenge sha512 input) a') (scale (scalar input) groupBase)).mpr checks
    have ha' := (decoded_eq_some_iff _ a').mpr ha
    have hr' := (decoded_eq_some_iff _ r').mpr hr
    simp [verifyProtocolWith, wellFormedCheck_iff, wf, allowed, ha', hr', equation]

/-- The legacy non-COMPAT path decodes the original key, but does not decode
R and compare points. It compares the original R to the canonical encoding
of `[S]B - [k mod ell]A`. The raw all-zero key and 12-entry raw R exclusion
are separate checks. -/
def verifyLegacyWith (sha512 : Sha512) (input : SignatureInput) : Bool :=
  decide (input.revision = .preCanopy) &&
    (let s := scalar input
    wellFormedCheck input s &&
      (let raw := rEncoding input
      let key := keyEncoding input
      decide (key ≠ 0) && (decide (raw ∉ (2 * p + 1) :: excludedPreCanopyR) &&
        match decoded key with
        | none => false
        | some a =>
          let sb := scale s groupBase
          let ka := scale (challenge sha512 input % ell) a
          decide (raw = encode (add sb (neg ka)).val))))

theorem verifyLegacyWith_eq_true_iff (sha512 : Sha512) (input : SignatureInput) :
    verifyLegacyWith sha512 input = true ↔ LegacySodiumValid sha512 input := by
  constructor
  · intro ok
    simp only [verifyLegacyWith, Bool.and_eq_true, wellFormedCheck_iff, decide_eq_true_eq] at ok
    obtain ⟨rev, wf, nz, allowed, equation⟩ := ok
    cases ha : decoded (keyEncoding input) with
    | none => simp [ha] at equation
    | some a =>
      let sb := scale (scalar input) groupBase
      let ka := scale (challenge sha512 input % ell) a
      let r := add sb (neg ka)
      have canonical : rEncoding input = encode r.val := by
        simpa only [ha, decide_eq_true_eq] using equation
      exact ⟨rev, wf, nz, allowed, a.val, r.val, sb.val, ka.val,
        (decoded_eq_some_iff _ _).mp ha, canonical.trans (encode_eq _),
        (scales_iff _ groupBase _).mpr rfl, (scales_iff _ a _).mpr rfl,
        (adds_iff_recomputed ka sb _).mpr rfl⟩
  · rintro ⟨rev, wf, nz, allowed, a, r, sb, ka, ha, canonical, hsb, hka, adds⟩
    let a' : GroupPoint := ⟨a, ha.2.2.1⟩
    have hsb' : (scale (scalar input) groupBase).val = sb := (scales_iff _ _ _).mp hsb
    have hka' : (scale (challenge sha512 input % ell) a').val = ka := (scales_iff _ _ _).mp hka
    subst sb
    subst ka
    have hr := (adds_iff_recomputed (scale (challenge sha512 input % ell) a')
      (scale (scalar input) groupBase) r).mp adds
    have ha' := (decoded_eq_some_iff _ a').mpr ha
    have hraw : rEncoding input = encode r := canonical.trans (encode_eq _).symm
    simp only [verifyLegacyWith, Bool.and_eq_true, decide_eq_true_eq, wellFormedCheck_iff, ha']
    exact ⟨rev, wf, nz, allowed, hraw.trans (congrArg encode hr).symm⟩

/-- The operational legacy result implies the protocol equation only when
reducing this challenge for the decoded key preserves its scalar product. -/
theorem LegacySodiumValid.protocol_of_challenge_agreement {sha512 : Sha512} {input : SignatureInput}
    (legacy : LegacySodiumValid sha512 input)
    (agrees : ∀ a ka, Decodes (keyEncoding input) a →
      Scales (challenge sha512 input % ell) a ka → Scales (challenge sha512 input) a ka) :
    Valid sha512 input := by
  obtain ⟨rev, wf, _, allowed, a, r, sb, ka, ha, hraw, hsb, hka, adds⟩ := legacy
  have onCurveR : r.onCurve := adds.1
  have hr : rEncoding input = encode r := hraw.trans (encode_eq _).symm
  have decR : Decodes (rEncoding input) r :=
    decode_eq_some_iff.mp (hr.symm ▸ decode_encode onCurveR)
  exact ⟨wf, a, r, sb, ka, ha, decR, hsb, agrees a ka ha hka, by
    rw [rev]
    exact ⟨fun h => allowed (List.mem_cons_of_mem _ h), adds⟩⟩

end Zcash.Pools.Sprout.Statement.Ed25519
