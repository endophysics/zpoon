module

public import Zcash.Experimental.NU8.Parallel.SpendBatch
public import Zcash.Primitives.RedPallas.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Pools.Orchard.Statement (Point)
open Zcash.Primitives

/-- The concrete individual verifier, not the pilot's interpreted `Member → Bool`. -/
def Member.individual (m : Member) : Bool :=
  RedPallas.verify .spendAuth m.key.toWireBytes m.message.val m.signature

theorem Member.individual_iff (m : Member) : m.individual = true ↔
    RedPallas.Valid .spendAuth m.key.toWireBytes m.message.val m.signature :=
  RedPallas.verify_iff _ _ _ _

def Member.decode (m : Member) : Option RedPallas.DecodedInputs :=
  RedPallas.decodeInputs m.key.toWireBytes m.signature

def Member.EncodingValid (m : Member) : Prop := ∃ d, m.decode = some d

/-- Raw RedDSA does not exclude identity keys. This separate contextual
predicate is the worker's Action randomized-key guard, not a condition on
raw signature encoding or on the residual. -/
def Member.ActionKeyAdmitted (m : Member) : Prop :=
  ∃ vk, Pallas.decodeBytes m.key.toWireBytes = some vk ∧ vk ≠ .identity

theorem Member.actionKeyAdmitted_of_decoded {m : Member} {d : RedPallas.DecodedInputs}
    (decoded : m.decode = some d) : m.ActionKeyAdmitted ↔ d.key ≠ .identity := by
  have canonical := ((RedPallas.decodeInputs_iff _ _ _).mp decoded).1.keyCanonical
  have key := (Pallas.decodeBytes_iff _ _).mpr canonical
  simp [Member.ActionKeyAdmitted, key]

/-- Locked `HStar<SpendAuth>` input order: original R region, original key
bytes, then the original 32-byte signing digest. BLAKE2b-512 with
`Zcash_RedPallasH` is reduced as a little-endian integer modulo the order. -/
def Member.challenge (m : Member) : Nat :=
  RedPallas.challenge (m.signature.extract 0 32) m.key.toWireBytes m.message.val

theorem Member.challenge_eq_spec (m : Member) : m.challenge =
    RedPallas.challengeSpec (m.signature.extract 0 32) m.key.toWireBytes m.message.val :=
  RedPallas.challenge_eq_spec _ _ _

/-- `-sG + R + cVK`, the sign used by the locked batch MSM. In particular
identity R and zero S enter this equation as ordinary decoded values. -/
def Member.decodedResidual (m : Member) (d : RedPallas.DecodedInputs) : Pallas.SW :=
  -(d.scalar.val • Pallas.toSW Pallas.spendBase) + Pallas.toSW d.nonce +
    m.challenge • Pallas.toSW d.key

/-- `verify_prehashed` checks `sG - cVK - R`. Negation changes its sign but
not the identity test, since Pallas has cofactor one. -/
theorem Member.decodedResidual_eq_neg_single (m : Member) (d : RedPallas.DecodedInputs) :
    m.decodedResidual d =
      -(d.scalar.val • Pallas.toSW Pallas.spendBase - m.challenge • Pallas.toSW d.key -
        Pallas.toSW d.nonce) := by
  unfold Member.decodedResidual
  abel

/-- Invalid encodings have no residual; they are not modeled by an arbitrary
nonidentity point that could be cancelled by another member. -/
def Member.residual (m : Member) : Option Point :=
  m.decode.map fun d => Pallas.fromSW (m.decodedResidual d)

theorem Member.encodingValid_iff_residual (m : Member) :
    m.EncodingValid ↔ ∃ e, m.residual = some e := by
  cases h : m.decode <;> simp [Member.EncodingValid, Member.residual, h]

theorem Member.residual_none_iff (m : Member) : m.residual = none ↔ ¬ m.EncodingValid := by
  cases h : m.decode <;> simp [Member.EncodingValid, Member.residual, h]

theorem Member.valid_iff_residual (m : Member) :
    RedPallas.Valid .spendAuth m.key.toWireBytes m.message.val m.signature ↔
      m.residual = some .identity := by
  constructor
  · rintro ⟨vk, nonce, s, enc, eq⟩
    let d : RedPallas.DecodedInputs := ⟨vk, nonce, ⟨s, enc.scalarRange⟩, m.signature.extract 0 32⟩
    have readback : m.decode = some d := (RedPallas.decodeInputs_iff
      m.key.toWireBytes m.signature d).mpr ⟨enc, rfl⟩
    have zero : m.decodedResidual d = 0 := by
      unfold Member.decodedResidual
      rw [m.challenge_eq_spec, ← enc.keyCanonical]
      exact eq
    simp only [Member.residual, readback, Option.map_some, zero, Pallas.fromSW_zero]
  · intro zero
    cases readback : m.decode with
    | none => simp [Member.residual, readback] at zero
    | some d =>
      have enc := ((RedPallas.decodeInputs_iff m.key.toWireBytes m.signature d).mp readback).1
      have atIdentity : Pallas.fromSW (m.decodedResidual d) = .identity := by
        simpa only [Member.residual, readback, Option.map_some, Option.some.injEq] using zero
      have eq := (Pallas.toSW_eq_zero _).mpr atIdentity
      rw [Pallas.toSW_fromSW] at eq
      refine ⟨d.key, d.nonce, d.scalar.val, enc, ?_⟩
      rw [enc.keyCanonical, ← m.challenge_eq_spec]
      exact eq

theorem Member.individual_eq_true_iff (m : Member) :
    m.individual = true ↔ m.residual = some .identity :=
  m.individual_iff.trans m.valid_iff_residual

/-- Project to the original Action by occurrence, not by matching equal
keys, signing digests, signatures or residuals in different slots. -/
theorem Group.valid_action {p : Parallel.Plan} (g : Group p) {i : Nat}
    {a : Authorization.Shielded.Action} {m : Member} (selected : g.bundle.actions[i]? = some a)
    (member : g.members[i]? = some m) (zero : m.residual = some .identity) :
    RedPallas.Valid .spendAuth a.effect.rk.toWireBytes a.auth.message.val a.auth.signature := by
  rw [g.member_at, selected, Option.map_some, Option.some.injEq] at member
  subst m
  exact ((Member.ofAction i a).valid_iff_residual).mpr zero

end Zcash.Experimental.NU8.Parallel.SpendBatch
