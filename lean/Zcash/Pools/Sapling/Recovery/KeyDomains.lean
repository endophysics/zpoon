module

public import Zcash.Pools.Sapling.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

open Statement Statement.Jubjub

/-- Integer multiplication preserves the prime subgroup when its input is in it.
    The multiplication itself still acts on the full group. -/
theorem scaleInteger_inSubgroup (n : Int) {p : Represented} (hp : group.InSubgroup p.val) :
    group.InSubgroup (scaleInteger n p).val := by
  refine ⟨(scaleInteger n p).property, ?_⟩
  change group.scale (Int.ofNat jubjubR) (group.scale n p.val) = group.identity
  rw [← laws.scaleMul _ _ _ p.property, mul_comm (Int.ofNat jubjubR) n,
    laws.scaleMul _ _ _ p.property, hp.2, identity_refines]
  have zero : toAffine (scaleInteger n (ofAffine 0)) = toAffine (ofAffine 0) := by
    rw [scaleInteger_spec, toAffine_ofAffine, smul_zero]
  exact congrArg Subtype.val (representation.injective zero)

/-- Sapling agreement returns a subgroup element even for an arbitrary
    full-group public point: the cofactor clears torsion before the action
    of the private scalar. Recovery admission is independently stricter. -/
theorem agree_inSubgroup (s : PrivateScalar) (p : Represented) :
    group.InSubgroup (agree s p).val := by
  have eq : agree s p = scaleInteger (Int.ofNat s.val) (clear p).represented := by
    apply Subtype.ext
    change group.scale (Int.ofNat (8 * s.val)) p.val =
      group.scale (Int.ofNat s.val) (group.scale 8 p.val)
    rw [← laws.scaleMul _ _ _ p.property]
    change group.scale ((8 * s.val : Nat) : Int) p.val = group.scale ((s.val : Int) * 8) p.val
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm 8]
  rw [eq]
  exact scaleInteger_inSubgroup _ (clear p).property

/-- DerivePublic has no cofactor; it stays in the subgroup for a subgroup base. -/
theorem derivePublic_inSubgroup (s : PrivateScalar) {base : Represented}
    (hb : group.InSubgroup base.val) : group.InSubgroup (derivePublic s base).val :=
  scaleInteger_inSubgroup _ hb

/-- Scalar zero is permitted and produces identity at both operations. -/
theorem zero_keyResults (p : Represented) :
    agree ⟨0, by decide⟩ p = ofAffine 0 ∧ derivePublic ⟨0, by decide⟩ p = ofAffine 0 := by
  have zero : scaleInteger 0 p = ofAffine 0 :=
    Subtype.ext ((laws.scaleZero _ p.property).trans identity_refines)
  exact ⟨zero, zero⟩

/-- Domain and exact wire readback of the V2 key operations. In particular,
    the cofactored argument is encoded as its full integer, not modulo `r`. -/
def KeyDomains (input : Input) (note : Note) (w : Witness) : Prop :=
  ∃ (s : PrivateScalar) (pkd gd : Represented),
    w.esk = le 32 s.val ∧ number w.esk = s.val ∧
    8 * s.val < 2^256 ∧ number (le 32 (8 * number w.esk)) = 8 * s.val ∧
    Recipient pkd ∧ encode pkd = note.pkd ∧
    Recipient gd ∧ encode gd = w.gd ∧ diversifyLocal note.diversifier = some w.gd ∧
    w.shared = encode (agree s pkd) ∧ group.InSubgroup (agree s pkd).val ∧
    wire input.ephemeralKey = encode (derivePublic s gd) ∧ group.InSubgroup (derivePublic s gd).val

/-- The locally derived base is for the same recovered diversifier, and the
    derived public key is compared to the original serialized ephemeral key. -/
theorem Related.keyDomains {p : Primitives} {input : Input} {note : Note}
    (recovered : Related (keyPrimitives p) input note) :
    ∃ w, OutgoingClause (keyPrimitives p) input note w ∧ PlaintextClause (keyPrimitives p) input note w ∧
      SeedClause (keyPrimitives p) input note w ∧ CommitmentClause (keyPrimitives p) input note w ∧
      EphemeralClause (keyPrimitives p) input note w ∧ KeyDomains input note w := by
  obtain ⟨w, ho, hp, hs, hc, he, s, pkd, gd, esk, scalar, pkdDomain, pkdBytes, gdDomain, gdBytes,
    shared, epk⟩ := recovered.keyEquations
  have diversify : diversifyLocal note.diversifier = some w.gd := by
    obtain ⟨_, _, _, _, _, _, _, _, hd, _⟩ := hs
    exact hd
  have fits := cofactored_fits s
  have cofactor : number (le 32 (8 * number w.esk)) = 8 * s.val := by
    rw [scalar]
    exact number_le 32 _ fits
  exact ⟨w, ho, hp, hs, hc, he, s, pkd, gd, esk, scalar, fits, cofactor,
    pkdDomain, pkdBytes, gdDomain, gdBytes, diversify, shared, agree_inSubgroup s pkd,
    epk, derivePublic_inSubgroup s gdDomain.1⟩

end Zcash.Pools.Sapling.Recovery
