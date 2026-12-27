module

public import Zcash.Primitives.Pedersen.Protocol
public import Zcash.Primitives.SaplingPRF.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Concrete

open Zcash.Types
open Zcash.Primitives
open Zcash.Primitives.Jubjub.GroupHash

/-- The selected concrete statement, with no remaining PRF/CRH callback.
The existing Pedersen note commitment, position base and Merkle CRH are unchanged. -/
def primitives : Primitives :=
  Zcash.Primitives.Pedersen.Protocol.primitives SaplingPRF.prfNf SaplingPRF.crhIvk

theorem domainLaws : primitives.DomainLaws Coordinates.group :=
  Zcash.Primitives.Pedersen.Protocol.domainLaws _ _

theorem protocolBases (other : String → String → Point) :
    primitives.ProtocolBases Coordinates.group (specializeFind other) :=
  Zcash.Primitives.Pedersen.Protocol.protocolBases _ _ other

/-- No modulo-r admission check: this action accepts the entire 252-bit domain. -/
def nullifierKeyPoint (nsk : ScalarBits) : Point :=
  Coordinates.group.scale (Int.ofNat nsk.val) Coordinates.group.provingBase

theorem nullifierKeyPoint_eq (w : SpendWitness) :
    (nullifierKeyPoint w.provingKey).representation = w.nullifierKey Coordinates.group := rfl

theorem nullifierKeyPoint_wellFormed (nsk : ScalarBits) : (nullifierKeyPoint nsk).WellFormed :=
  Jubjub.laws.scaleClosed _ _ Jubjub.laws.provingBaseSubgroup.1

theorem nullifierKeyPoint_mod (nsk : ScalarBits) :
    Coordinates.group.scale (Int.ofNat nsk.val % Int.ofNat jubjubR) Coordinates.group.provingBase =
      nullifierKeyPoint nsk :=
  Jubjub.laws.subgroupScaleMod _ _ Jubjub.laws.provingBaseSubgroup

theorem nullifierKeyPoint_zero : nullifierKeyPoint 0 = Coordinates.group.identity :=
  Jubjub.laws.scaleZero _ Jubjub.laws.provingBaseSubgroup.1

/-- Full-group addition; the commitment input itself is not reduced or
restricted to the subgroup by this operation. -/
def mix (cm : Point) (position : UInt32) : Point := Zcash.Primitives.Pedersen.Protocol.mix cm position

theorem mix_eq (cm : Point) (position : UInt32) : primitives.mix Coordinates.group cm position = mix cm position := rfl

theorem mix_wellFormed {cm : Point} (valid : cm.WellFormed) (position : UInt32) : (mix cm position).WellFormed :=
  Jubjub.laws.addClosed _ _ valid (Jubjub.laws.scaleClosed _ _ domainLaws.positionBaseSubgroup.1)

theorem mix_zero {cm : Point} (valid : cm.WellFormed) : mix cm 0 = cm := by
  change Coordinates.group.add cm (Coordinates.group.scale 0 primitives.positionBase) = cm
  rw [Jubjub.laws.scaleZero _ domainLaws.positionBaseSubgroup.1, Jubjub.laws.addIdentity _ valid]

theorem ivk_lt_scalarOrder (ivk : SaplingPRF.Ivk) : ivk.val < jubjubR :=
  Nat.lt_trans ivk.isLt (by decide)

structure Derivation where
  position : UInt32
  ak : Point
  nk : Point
  rho : Point
  nullifier : Hash32
  ivk : SaplingPRF.Ivk
  randomizedKey : Point
  diversifiedKey : Point

def Derivation.nfMessage (d : Derivation) : ByteArray :=
  SaplingPRF.message d.nk.representation d.rho.representation

def Derivation.ivkMessage (d : Derivation) : ByteArray :=
  SaplingPRF.message d.ak.representation d.nk.representation

/-- Deterministic readback on supplied witness inputs, not a validation
request, witness finder or recipient-admission check. `g_d` and `ak` retain
their full represented-point domain; only the fixed bases are subgroup bases. -/
def derive (w : SpendWitness) : Derivation :=
  let g := Coordinates.group
  let nk := nullifierKeyPoint w.provingKey
  let rho := mix w.oldCommitment w.path.position
  let ivk := SaplingPRF.crhIvk w.authorizationKey.representation nk.representation
  ⟨w.path.position, w.authorizationKey, nk, rho, SaplingPRF.prfNf nk.representation rho.representation, ivk,
    g.add w.authorizationKey (g.scale (Int.ofNat w.randomizer.val) g.spendBase),
    g.scale (Int.ofNat ivk.val) w.diversifiedBase⟩

theorem derive_position (w : SpendWitness) : (derive w).position = w.path.position := rfl

theorem derive_canonical {w : SpendWitness} (domain : w.Domain) :
    (derive w).nk.Canonical ∧ (derive w).rho.Canonical :=
  ⟨(nullifierKeyPoint_wellFormed w.provingKey).2, (mix_wellFormed domain.2.2.1 w.path.position).2⟩

structure SpendEquations (i : SpendInputs) (w : SpendWitness) : Prop where
  nullifier : i.nullifier = (derive w).nullifier
  authority : i.rk = (derive w).randomizedKey
  address : w.transmissionKey = (derive w).diversifiedKey

theorem spendEquations {i : SpendInputs} {w : SpendWitness}
    (meaning : SpendMeaning Coordinates.group primitives i w) : SpendEquations i w :=
  ⟨meaning.2.2.nullifierIntegrity, meaning.2.2.spendAuthority, meaning.2.2.addressIntegrity⟩

/-- Recover all original wire bytes from the two actual public-instance
fields, including the two high bits in the last element. -/
theorem packedNullifier_wire (i : SpendInputs) :
    Hash32.toWireBytes (BitVec.ofNat 256 (i.instanceValues[5].val + 2^254 * i.instanceValues[6].val)) =
      i.nullifier.toWireBytes := by
  change Hash32.toWireBytes (BitVec.ofNat 256 ((baseOfNat (i.nullifier.value % 2^254)).val +
    2^254 * (baseOfNat (i.nullifier.value / 2^254)).val)) = _
  rw [nullifier_reconstruction]
  apply congrArg Hash32.toWireBytes
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt i.nullifier.isLt

end Zcash.Pools.Sapling.Statement.Concrete
