module

public import Zcash.Pools.Orchard.Recovery.KeysProofs
import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas

/-- A strictly admitted scalar cannot annihilate a nonidentity Pallas point.
    This uses the order of the full group, with no subgroup assumption. -/
theorem derivePublic_eq_identity_iff (s : PrivateScalar) (p : Point) :
    derivePublic s p = .identity ↔ p = .identity := by
  constructor
  · intro h
    by_contra hn
    have order : addOrderOf (toSW p) = pallasR := by
      have : Fact (Nat.Prime pallasR) := ⟨CompElliptic.Fields.Pasta.PALLAS_SCALAR_is_prime⟩
      apply addOrderOf_eq_prime
      · rw [scalar_modulus, ← card_eq]
        exact card_nsmul_eq_zero'
      · exact mt (toSW_eq_zero p).mp hn
    have zero : s.val.val • toSW p = 0 := by rw [← derivePublic_spec, h, toSW_identity]
    have dvd := addOrderOf_dvd_of_nsmul_eq_zero zero
    rw [order] at dvd
    exact (Nat.not_le_of_lt s.val.isLt) (Nat.le_of_dvd s.property dvd)
  · rintro rfl
    apply toSW_injective
    rw [derivePublic_spec, toSW_identity, nsmul_zero]

theorem derivePublic_nonidentity (s : PrivateScalar) {base : Point} (hb : base ≠ .identity) :
    derivePublic s base ≠ .identity := mt (derivePublic_eq_identity_iff s base).mp hb

theorem agree_nonidentity (s : PrivateScalar) {publicKey : Point} (hk : publicKey ≠ .identity) :
    agree s publicKey ≠ .identity := derivePublic_nonidentity s hk

/-- The identity has exactly the zero compressed encoding. -/
theorem encode_eq_zero_iff (p : Point) : encode p = zeros 32 ↔ p = .identity := by
  constructor
  · intro h
    exact Option.some.inj (((decodeBytes_iff _ _).mpr h).symm.trans (decodeBytes_encode .identity))
  · rintro rfl
    rfl

/-- If the external group hash gives a nonidentity encoding for the fixed
    fallback message, DiversifyHash cannot return the identity encoding. -/
theorem diversifyPrimitive_ne_zero_of_fallback (p : Primitives) (d : ByteArray)
    (fallback : p.hashToCurve "z.cash:Orchard-gd".toUTF8 ByteArray.empty ≠ zeros 32) :
    diversifyPrimitive p d ≠ zeros 32 := by
  dsimp only [diversifyPrimitive]
  split
  · exact fallback
  · rename_i notEqual
    intro h
    apply notEqual
    rw [h]
    exact beq_self_eq_true (zeros 32).data

/-- Domain and wire readback at the two reached V3 multiplications. The
    recipient's affine bytes are distinct from the compressed bytes of the
    base, shared secret and original Action ephemeral key. -/
def KeyDomains (p : Primitives) (input : Input) (note : Note) (w : Witness) : Prop :=
  ∃ (s : PrivateScalar) (pkd gd : Point),
    w.esk = le 32 s.val.val ∧ number w.esk = s.val.val ∧
    pkd ≠ .identity ∧ encode pkd = note.pkd ∧ w.affine = affineBytes pkd ∧
    gd ≠ .identity ∧ encode gd = w.gd ∧ diversifyPrimitive p note.diversifier = w.gd ∧
    w.shared = encode (agree s pkd) ∧ agree s pkd ≠ .identity ∧
    wire input.ephemeralKey = encode (derivePublic s gd) ∧ derivePublic s gd ≠ .identity

/-- Nonidentity of the reached base follows either from the interpretation
    of DiversifyHash for this note or from independently checked nonidentity
    of the original Action ephemeral key. The latter uses the reached wire
    equality, not a new decoding or interpretation of DiversifyHash. -/
theorem Related.keyDomains {p : Primitives} {input : Input} {note : Note}
    (recovered : Related (keyPrimitives p) input note)
    (domain : diversifyPrimitive p note.diversifier ≠ zeros 32 ∨
      ∃ epk, Point.Decodes input.ephemeralKey epk ∧ epk ≠ .identity) :
    ∃ w, OutgoingClause (keyPrimitives p) input note w ∧ PlaintextClause (keyPrimitives p) input note w ∧
      SeedClause (keyPrimitives p) input note w ∧ CommitmentClause (keyPrimitives p) input note w ∧
      EphemeralClause (keyPrimitives p) input note w ∧ KeyDomains p input note w := by
  obtain ⟨w, s, pkd, gd, ho, hp, hs, hc, he, esk, pkdDomain, pkdBytes, affine, gdBytes, shared, epk⟩ :=
    recovered.keyEquations
  have diversify : diversifyPrimitive p note.diversifier = w.gd := by
    obtain ⟨_, _, _, _, _, _, hd, _⟩ := hs
    exact hd
  have gdDomain : gd ≠ .identity := by
    intro h
    rcases domain with interpreted | ⟨e, checked, nonidentity⟩
    · exact interpreted (diversify.trans (gdBytes.symm.trans ((encode_eq_zero_iff gd).mpr h)))
    · change e.representation = input.ephemeralKey at checked
      have wireChecked : encode e = wire input.ephemeralKey := congrArg wire checked
      have zero : derivePublic s gd = .identity := (derivePublic_eq_identity_iff s gd).mpr h
      exact nonidentity ((encode_eq_zero_iff e).mp
        (wireChecked.trans (epk.trans ((encode_eq_zero_iff _).mpr zero))))
  have scalar : number w.esk = s.val.val := (congrArg number esk).trans
    (number_le 32 _ (s.val.isLt.trans (by decide)))
  exact ⟨w, ho, hp, hs, hc, he, s, pkd, gd, esk, scalar, pkdDomain, pkdBytes, affine,
    gdDomain, gdBytes, diversify, shared, agree_nonidentity s pkdDomain, epk, derivePublic_nonidentity s gdDomain⟩

end Zcash.Pools.Orchard.Recovery
