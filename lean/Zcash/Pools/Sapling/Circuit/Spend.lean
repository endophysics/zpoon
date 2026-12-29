module

public import Zcash.Pools.Sapling.Circuit.Output
public import Zcash.Pools.Sapling.Circuit.SpendPath

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub
open Zcash.Types
open Zcash.Primitives

def represented (p : Affine) : Point := (ofAffine p).val

theorem fixed_scale_iff (base out : Affine) (n width : Nat) (bound : n < 8^width) :
    FixedTrace (fixedDigits n width) base 0 out ↔
      represented out = group.scale (Int.ofNat n) (represented base) := by
  rw [fixedTrace_iff, fixedDigits_value, Nat.mod_eq_of_lt bound, zero_add]
  change _ ↔ (ofAffine out).val = Coordinates.scale (Int.ofNat n) (ofAffine base).val
  rw [scale_refines _ (ofAffine base), toAffine_ofAffine, show (Int.ofNat n) • base = n • base from natCast_zsmul base n]
  exact ⟨congrArg represented, fun h => representation.symm.injective (Subtype.ext h)⟩

/-- The same `EdwardsPoint::add` rows give a total full-group addition. -/
theorem add_point_iff (a b out : Affine) :
    (∃ U A B C, EdwardsGadget.Add a b U A B C out.x out.y) ↔
      represented out = group.add (represented a) (represented b) := by
  rw [EdwardsGadget.add_iff, ← Edwards.Affine.ext_iff]
  change _ ↔ (ofAffine out).val = Coordinates.add (ofAffine a).val (ofAffine b).val
  rw [add_refines, toAffine_ofAffine, toAffine_ofAffine]
  exact ⟨congrArg represented, fun h => representation.symm.injective (Subtype.ext h)⟩

structure SpendWires where
  gd : Affine
  ak : Affine
  nk : Affine
  pkd : Affine
  cv : Affine
  cm : Affine
  arG : Affine
  rk : Affine
  positionG : Affine
  rho : Affine
  ivkDigest : Blake2s256.Digest
  nfDigest : Blake2s256.Digest

def spendBaseAffine : Affine := toAffine ⟨group.spendBase, laws.spendBaseSubgroup.1⟩
def provingBaseAffine : Affine := toAffine ⟨group.provingBase, laws.provingBaseSubgroup.1⟩
def positionBaseAffine : Affine := toAffine ⟨Concrete.primitives.positionBase, Concrete.domainLaws.positionBaseSubgroup.1⟩

@[simp] theorem spendBase_read : represented spendBaseAffine = group.spendBase :=
  congrArg Subtype.val (ofAffine_toAffine ⟨_, laws.spendBaseSubgroup.1⟩)
@[simp] theorem provingBase_read : represented provingBaseAffine = group.provingBase :=
  congrArg Subtype.val (ofAffine_toAffine ⟨_, laws.provingBaseSubgroup.1⟩)
@[simp] theorem positionBase_read : represented positionBaseAffine = Concrete.primitives.positionBase :=
  congrArg Subtype.val (ofAffine_toAffine ⟨_, Concrete.domainLaws.positionBaseSubgroup.1⟩)

/-- Composition layer, after lifting the bit/curve/lookup rows and the
    BLAKE2s round schedule. The full model digest is represented here before
    IVK truncation, and shares the same nk across both PRFs. -/
structure SpendTrace (i : SpendInputs) (w : SpendWitness) (t : SpendWires) : Prop where
  gdLink : w.diversifiedBase = represented t.gd
  akLink : w.authorizationKey = represented t.ak
  pkdLink : w.transmissionKey = represented t.pkd
  cmLink : w.oldCommitment = represented t.cm
  cvLink : i.cv = represented t.cv
  rkLink : i.rk = represented t.rk
  gdCofactor : ∃ inv : Fr, ((8 : Nat) • t.gd).x * inv = 1
  akCofactor : ∃ inv : Fr, ((8 : Nat) • t.ak).x * inv = 1
  nsk : FixedTrace (fixedDigits w.provingKey.val 84) provingBaseAffine 0 t.nk
  ar : FixedTrace (fixedDigits w.randomizer.val 84) spendBaseAffine 0 t.arG
  randomize : ∃ U A B C, EdwardsGadget.Add t.ak t.arG U A B C t.rk.x t.rk.y
  ivk : t.ivkDigest = SaplingPRF.Spec.ivkDigest (SaplingPRF.wire (represented t.ak).representation)
      (SaplingPRF.wire (represented t.nk).representation)
  address : EdwardsGadget.MulTrace (binaryDigits (SaplingPRF.truncateIvk t.ivkDigest).val 251) t.gd 0 t.pkd
  value : ValueTrace w.value w.valueRandomness t.cv
  note : NoteTrace (represented t.gd).representation (represented t.pkd).representation w.value w.noteRandomness t.cm
  path : ∃ currents root, PathTrace 31 w.path.position.toNat (represented t.cm).u w.path.siblings currents root ∧
      (toField root - toField i.anchor) * (w.value.toNat : Fr) = 0
  position : FixedTrace (fixedDigits w.path.position.toNat 11) positionBaseAffine 0 t.positionG
  mix : ∃ U A B C, EdwardsGadget.Add t.cm t.positionG U A B C t.rho.x t.rho.y
  nf : t.nfDigest = SaplingPRF.Spec.prfNf (SaplingPRF.wire (represented t.nk).representation)
      (SaplingPRF.wire (represented t.rho).representation)
  nfLink : i.nullifier.toWireBytes = t.nfDigest.val

theorem spendTrace_meaning {i : SpendInputs} {w : SpendWitness} {t : SpendWires}
    (h : SpendTrace i w t) : SpendMeaning group Concrete.primitives i w := by
  have hn := (fixed_scale_iff _ _ _ _ (show w.provingKey.val < 8^84 from w.provingKey.isLt)).mp h.nsk
  rw [provingBase_read] at hn
  have nk : (represented t.nk).representation = w.nullifierKey group := congrArg Point.representation hn
  have ha := (fixed_scale_iff _ _ _ _ (show w.randomizer.val < 8^84 from w.randomizer.isLt)).mp h.ar
  have hpos := (fixed_scale_iff _ _ _ _ (w.path.position.toBitVec.isLt.trans (by decide))).mp h.position
  have rho := (add_point_iff ..).mp h.mix
  rw [hpos, positionBase_read, ← h.cmLink] at rho
  have iv : SaplingPRF.truncateIvk t.ivkDigest = Concrete.primitives.crhIvk w.authorizationKey.representation
      (w.nullifierKey group) := by
    change SaplingPRF.truncateIvk t.ivkDigest = SaplingPRF.crhIvk _ _
    rw [SaplingPRF.crhIvk, SaplingPRF.ivkDigest_refines, h.ivk, nk, ← h.akLink]
  refine ⟨⟨h.cvLink ▸ (ofAffine t.cv).property, h.rkLink ▸ (ofAffine t.rk).property⟩,
    ⟨h.gdLink ▸ (ofAffine t.gd).property, h.pkdLink ▸ (ofAffine t.pkd).property,
      h.cmLink ▸ (ofAffine t.cm).property, h.akLink ▸ (ofAffine t.ak).property⟩, ?_⟩
  refine ⟨?_, ?_, h.cvLink.trans ((valueTrace_iff ..).mp h.value), ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.cmLink, h.gdLink, h.pkdLink]
    exact (noteTrace_iff ..).mp h.note
  · rw [h.cmLink]
    exact (path_and_anchor_iff ..).mp h.path
  · rw [h.gdLink]
    exact (cofactor_nonSmall _).mpr ((inverse_row _).mp h.gdCofactor)
  · rw [h.akLink]
    exact (cofactor_nonSmall _).mpr ((inverse_row _).mp h.akCofactor)
  · have injective : Function.Injective Hash32.toWireBytes := by
      intro a b equal
      simpa only [Hash32.ofWireBytes_toWireBytes, Option.some.injEq] using congrArg Hash32.ofWireBytes equal
    apply injective
    change _ = (SaplingPRF.prfNf _ _).toWireBytes
    rw [h.nfLink, h.nf, SaplingPRF.prfNf_refines, nk, rho]
    rfl
  · rw [h.rkLink, h.akLink, ← spendBase_read, ← ha]
    exact (add_point_iff ..).mp h.randomize
  · rw [h.pkdLink, h.gdLink, ← iv]
    exact (varTrace_iff _ _ _ _ (SaplingPRF.truncateIvk t.ivkDigest).isLt).mp h.address

theorem read_represented (p : Point) (h : p.WellFormed) : represented (toAffine ⟨p,h⟩) = p :=
  congrArg Subtype.val (ofAffine_toAffine ⟨p,h⟩)

/-- Build the group/PRF/path composition trace from a legitimate semantic
    witness, including zero-value spends with an unrelated anchor. This
    theorem does not allocate Bellman rows. -/
theorem spendTrace_construct {i : SpendInputs} {w : SpendWitness}
    (h : SpendMeaning group Concrete.primitives i w) : ∃ t, SpendTrace i w t := by
  obtain ⟨⟨cvOK, rkOK⟩, ⟨gdOK, pkdOK, cmOK, akOK⟩, r⟩ := h
  let nk := Concrete.nullifierKeyPoint w.provingKey
  let arG := group.scale (Int.ofNat w.randomizer.val) group.spendBase
  let posG := group.scale (Int.ofNat w.path.position.toNat) Concrete.primitives.positionBase
  let rho := Concrete.mix w.oldCommitment w.path.position
  let t : SpendWires :=
    ⟨toAffine ⟨_, gdOK⟩, toAffine ⟨_, akOK⟩, toAffine ⟨nk, Concrete.nullifierKeyPoint_wellFormed _⟩,
      toAffine ⟨_, pkdOK⟩, toAffine ⟨_, cvOK⟩, toAffine ⟨_, cmOK⟩,
      toAffine ⟨arG, laws.scaleClosed _ _ laws.spendBaseSubgroup.1⟩, toAffine ⟨_, rkOK⟩,
      toAffine ⟨posG, laws.scaleClosed _ _ Concrete.domainLaws.positionBaseSubgroup.1⟩,
      toAffine ⟨rho, Concrete.mix_wellFormed cmOK _⟩,
      SaplingPRF.ivkDigest w.authorizationKey.representation nk.representation,
      SaplingPRF.Spec.prfNf (SaplingPRF.wire nk.representation) (SaplingPRF.wire rho.representation)⟩
  have gd : represented t.gd = w.diversifiedBase := read_represented _ gdOK
  have ak : represented t.ak = w.authorizationKey := read_represented _ akOK
  have pkd : represented t.pkd = w.transmissionKey := read_represented _ pkdOK
  have cm : represented t.cm = w.oldCommitment := read_represented _ cmOK
  have cv : represented t.cv = i.cv := read_represented _ cvOK
  have rk : represented t.rk = i.rk := read_represented _ rkOK
  have hnk : represented t.nk = nk := read_represented _ _
  have har : represented t.arG = arG := read_represented _ _
  have hpos : represented t.positionG = posG := read_represented _ _
  have hrho : represented t.rho = rho := read_represented _ _
  refine ⟨t, ⟨gd.symm, ak.symm, pkd.symm, cm.symm, cv.symm, rk.symm, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply (inverse_row _).mpr ((cofactor_nonSmall _).mp ?_)
    change group.nonSmall (represented t.gd) = true
    rw [gd]
    exact r.baseNonSmall
  · apply (inverse_row _).mpr ((cofactor_nonSmall _).mp ?_)
    change group.nonSmall (represented t.ak) = true
    rw [ak]
    exact r.authorizationNonSmall
  · apply (fixed_scale_iff _ _ _ _ (show w.provingKey.val < 8^84 from w.provingKey.isLt)).mpr
    rw [hnk, provingBase_read]
    rfl
  · apply (fixed_scale_iff _ _ _ _ (show w.randomizer.val < 8^84 from w.randomizer.isLt)).mpr
    rw [har, spendBase_read]
  · apply (add_point_iff ..).mpr
    rw [rk, ak, har]
    exact r.spendAuthority
  · rw [hnk, ak]
    exact SaplingPRF.ivkDigest_refines _ _
  · apply (varTrace_iff _ _ _ _ (SaplingPRF.truncateIvk t.ivkDigest).isLt).mpr
    change represented t.pkd = group.scale _ (represented t.gd)
    rw [pkd, gd]
    exact r.addressIntegrity
  · exact (valueTrace_iff ..).mpr (cv.trans r.valueCommitment)
  · apply (noteTrace_iff ..).mpr
    rw [gd, pkd]
    exact cm.trans r.noteCommitment
  · rw [cm]
    exact (path_and_anchor_iff ..).mpr r.pathValidity
  · apply (fixed_scale_iff _ _ _ _ (w.path.position.toBitVec.isLt.trans (by decide))).mpr
    rw [hpos, positionBase_read]
    rfl
  · apply (add_point_iff ..).mpr
    rw [cm, hpos, hrho]
    rfl
  · rw [hnk, hrho]
  · rw [r.nullifierIntegrity]
    exact SaplingPRF.prfNf_refines _ _

theorem spendTrace_iff (i : SpendInputs) (w : SpendWitness) :
    (∃ t, SpendTrace i w t) ↔ SpendMeaning group Concrete.primitives i w :=
  ⟨fun ⟨_, h⟩ => spendTrace_meaning h, spendTrace_construct⟩

end Zcash.Pools.Sapling.Circuit
