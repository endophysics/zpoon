import Zcash.Primitives.Poseidon
import Zcash.Primitives.Pallas.GroupHash.Bases
import Zcash.Primitives.Sinsemilla.Concrete

namespace Zcash.Pools.Orchard.Nullifier

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Primitives
open Pallas (decodeField decodeBytes encode group laws)

/-- The selected Orchard statement operations. `other` is consulted only for
GroupHash or Sinsemilla calls outside the supported profiles. -/
def primitives (other : Primitives) : Primitives :=
  Sinsemilla.specialize (Pallas.GroupHash.specialize {other with poseidon := Poseidon.hash})

@[simp] theorem poseidon_eq (other : Primitives) : (primitives other).poseidon = Poseidon.hash := rfl

theorem groupHash_eq (other : Primitives) :
    (primitives other).groupHash =
      (Pallas.GroupHash.specialize {other with poseidon := Poseidon.hash}).groupHash := rfl

theorem baseAgreement (other : Primitives) : (primitives other).ProtocolBases group := by
  unfold Primitives.ProtocolBases
  rw [groupHash_eq]
  exact Pallas.GroupHash.protocolBases {other with poseidon := Poseidon.hash}

theorem nullifierK (other : Primitives) :
    (primitives other).groupHash "z.cash:Orchard" "K" = Pallas.Generators.nullifierK := by
  rw [groupHash_eq]
  exact Pallas.GroupHash.nullifierK {other with poseidon := Poseidon.hash}

/-- Reduce the sum in the base field before interpreting its canonical
representative as a scalar. `rho` and `psi` are distinct inputs. -/
def scalar (nk rho psi : BaseField) : Scalar :=
  (baseOfNat ((Poseidon.hash nk rho).val + psi.val)).canonicalScalar

@[simp] theorem scalar_val (nk rho psi : BaseField) :
    (scalar nk rho psi).val = ((Poseidon.hash nk rho).val + psi.val) % pallasQ := rfl

/-- `rhoandnullifiers`, `concreteextractorpallas`: complete Pallas addition,
including cancellation and identity. The commitment is a full point.
This component does not check the note opening or authorize an Action. -/
def derive (nk rho psi : BaseField) (cm : Point) : BaseField :=
  (group.add (group.scale (scalar nk rho psi) Pallas.Generators.nullifierK) cm).extract

theorem cancellation (nk rho psi : BaseField) :
    derive nk rho psi (group.neg (group.scale (scalar nk rho psi) Pallas.Generators.nullifierK)) = 0 := by
  unfold derive
  rw [laws.addNeg]
  rfl

/-- The independent generic statement's exact call, not a result premise. -/
theorem derive_eq (other : Primitives) (nk rho psi : BaseField) (cm : Point) :
    (primitives other).deriveNullifier group nk rho psi cm = derive nk rho psi cm := by
  unfold Primitives.deriveNullifier
  rw [poseidon_eq, nullifierK]
  rfl

/-- Exactly three canonical field encodings and one canonical Pallas point
encoding. The result is a field encoding, not a compressed point. -/
def deriveBytes (nk rho psi cm : ByteArray) : Option ByteArray := do
  return (encodeBase (derive (← decodeField nk) (← decodeField rho)
    (← decodeField psi) (← decodeBytes cm))).toWireBytes

theorem deriveBytes_readback (nk rho psi cm out : ByteArray) :
    deriveBytes nk rho psi cm = some out ↔ ∃ a b c : BaseField, ∃ d : Point,
      nk = (encodeBase a).toWireBytes ∧ rho = (encodeBase b).toWireBytes ∧
      psi = (encodeBase c).toWireBytes ∧ encode d = cm ∧
      out = (encodeBase (derive a b c d)).toWireBytes := by
  change ((decodeField nk).bind fun a => (decodeField rho).bind fun b =>
    (decodeField psi).bind fun c => (decodeBytes cm).bind fun d =>
      some (encodeBase (derive a b c d)).toWireBytes) = some out ↔ _
  simp only [Option.bind_eq_some_iff, Pallas.decodeBytes_iff,
    Pallas.decodeField_iff, Option.some.injEq]
  exact ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, eq⟩ => ⟨a, b, c, d, ha, hb, hc, hd, eq.symm⟩,
    fun ⟨a, b, c, d, ha, hb, hc, hd, eq⟩ => ⟨a, ha, b, hb, c, hc, d, hd, eq.symm⟩⟩

theorem deriveBytes_encode (nk rho psi : BaseField) (cm : Point) :
    deriveBytes (encodeBase nk).toWireBytes (encodeBase rho).toWireBytes
      (encodeBase psi).toWireBytes (encode cm) = some (encodeBase (derive nk rho psi cm)).toWireBytes :=
  (deriveBytes_readback _ _ _ _ _).mpr ⟨nk, rho, psi, cm, rfl, rfl, rfl, rfl, rfl⟩

end Zcash.Pools.Orchard.Nullifier
