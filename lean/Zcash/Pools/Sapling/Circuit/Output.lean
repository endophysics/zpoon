module

public import Zcash.Pools.Sapling.Circuit.GadgetWindows
public import Zcash.Pools.Sapling.Statement.Concrete
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub
open Zcash.Types
open Zcash.Primitives.Pedersen (affine segmentCount)
open Zcash.Primitives.Pedersen.Protocol (noteBits noteCommit_refines noteRandomness segmentMeaning)

/-- Wires lifted from group gadgets to their affine values, separately from
    the public serialization and Boolean- and table-row checks. -/
def fixedDigits (n : Nat) : Nat → List (Fin 8)
  | 0 => []
  | width+1 => Fin.ofNat 8 n :: fixedDigits (n / 8) width

theorem fixedDigits_value (n width : Nat) : windowValue (fixedDigits n width) = n % 8^width := by
  induction width generalizing n with
  | zero => simp [fixedDigits, windowValue, Nat.mod_one]
  | succ width ih =>
    rw [fixedDigits, windowValue, ih, pow_succ', Fin.val_ofNat, Nat.mod_mul]

def binaryDigits (n : Nat) : Nat → List Bool
  | 0 => []
  | width+1 => (n % 2 == 1) :: binaryDigits (n / 2) width

theorem binaryDigits_value (n width : Nat) : bitsNat (binaryDigits n width) = n % 2^width := by
  induction width generalizing n with
  | zero => simp [binaryDigits, bitsNat, Nat.mod_one]
  | succ width ih =>
    rw [binaryDigits, bitsNat, ih, pow_succ']
    have hb : (n % 2 == 1).toNat = n % 2 := by
      by_cases h : n % 2 = 1
      · simp [h, Bool.toNat]
      · have hz : n % 2 = 0 := by omega
        simp [hz, Bool.toNat]
    rw [hb]
    exact Nat.mod_mul.symm

/-- `expose_value_commitment`: the 64-bit opening is shared with the note; the
    randomness is exactly 252 bits, with no modulus-r range condition. -/
def ValueTrace (value : UInt64) (randomness : ScalarBits) (cv : Affine) : Prop :=
  ∃ (x r : Affine),
    FixedTrace (fixedDigits value.toNat 22)
      (toAffine ⟨group.valueBase, laws.valueBaseSubgroup.1⟩) 0 x ∧
    FixedTrace (fixedDigits randomness.val 84)
      (toAffine ⟨group.randomnessBase, laws.randomnessBaseSubgroup.1⟩) 0 r ∧
    (∃ U A B C, EdwardsGadget.Add x r U A B C cv.x cv.y)

theorem valueTrace_iff (value : UInt64) (randomness : ScalarBits) (cv : Affine) :
    ValueTrace value randomness cv ↔ (ofAffine cv).val = group.valueCommit value randomness := by
  have hv : value.toNat < 8^22 := value.toBitVec.isLt.trans (by decide)
  have hr : randomness.val < 8^84 := randomness.isLt
  simp only [ValueTrace, fixedTrace_iff, fixedDigits_value, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hr,
    zero_add, EdwardsGadget.add_iff]
  simp only [← Edwards.Affine.ext_iff]
  let a : Represented := ⟨group.valueBase, laws.valueBaseSubgroup.1⟩
  let b : Represented := ⟨group.randomnessBase, laws.randomnessBaseSubgroup.1⟩
  change _ ↔ (ofAffine cv).val = Coordinates.add (Coordinates.scale (Int.ofNat value.toNat) a.val)
      (Coordinates.scale (Int.ofNat randomness.val) b.val)
  rw [scale_refines _ a, scale_refines _ b, add_refines, toAffine_ofAffine, toAffine_ofAffine]
  change _ ↔ (ofAffine cv).val = (ofAffine (((value.toNat : Int) • toAffine a) +
    ((randomness.val : Int) • toAffine b))).val
  rw [natCast_zsmul, natCast_zsmul]
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact congrArg (fun p => (ofAffine p).val) h
  · intro h
    exact ⟨_, _, rfl, rfl, representation.symm.injective (Subtype.ext h)⟩

/-- Composition at the group layer: signed Pedersen windows followed by
    fixed-base randomness and the final Edwards addition. -/
def NoteTrace (gd pkd : Hash32) (value : UInt64) (randomness : ScalarBits) (cm : Affine) : Prop :=
  ∃ r : Affine, FixedTrace (fixedDigits randomness.val 84) (affine noteRandomness) 0 r ∧
    ∃ U A B C, EdwardsGadget.Add
      (groupSegments (noteBits gd pkd value) segmentMeaning (segmentCount 582)) r U A B C cm.x cm.y

theorem noteTrace_iff (gd pkd : Hash32) (value : UInt64) (randomness : ScalarBits) (cm : Affine) :
    NoteTrace gd pkd value randomness cm ↔ (ofAffine cm).val = Concrete.primitives.noteCommit randomness gd pkd value := by
  have hr : randomness.val < 8^84 := randomness.isLt
  simp only [NoteTrace, fixedTrace_iff, fixedDigits_value, Nat.mod_eq_of_lt hr, zero_add,
    exists_eq_left, EdwardsGadget.add_iff, groupPedersen, ← Edwards.Affine.ext_iff]
  change _ ↔ (ofAffine cm).val = Zcash.Primitives.Pedersen.Protocol.noteCommit randomness gd pkd value
  rw [noteCommit_refines]
  unfold Zcash.Primitives.Pedersen.commitSpec
  rw [show (Int.ofNat randomness.val) • affine noteRandomness = randomness.val • affine noteRandomness from
    natCast_zsmul _ randomness.val]
  exact ⟨congrArg (fun p => (ofAffine p).val), fun h => representation.symm.injective (Subtype.ext h)⟩

theorem cofactor_nonSmall (p : Affine) : group.nonSmall (ofAffine p).val = true ↔ ((8 : Nat) • p).x ≠ 0 := by
  unfold GroupOps.nonSmall
  rw [decide_eq_true_eq, EdwardsGadget.scale8_x_ne_zero]
  change Coordinates.scale 8 (ofAffine p).val ≠ group.identity ↔ _
  rw [scale_refines _ (ofAffine p), toAffine_ofAffine, identity_refines,
    show (8 : Int) • p = (8 : Nat) • p from natCast_zsmul p 8]
  exact not_congr ⟨fun h => representation.symm.injective (Subtype.ext h), congrArg (fun p => (ofAffine p).val)⟩

theorem varTrace_iff (base out : Affine) (n width : Nat) (bound : n < 2^width) :
    EdwardsGadget.MulTrace (binaryDigits n width) base 0 out ↔
      (ofAffine out).val = group.scale (Int.ofNat n) (ofAffine base).val := by
  rw [EdwardsGadget.mulTrace_iff, binaryDigits_value, Nat.mod_eq_of_lt bound, zero_add]
  change _ ↔ (ofAffine out).val = Coordinates.scale (Int.ofNat n) (ofAffine base).val
  rw [scale_refines _ (ofAffine base), toAffine_ofAffine, show (Int.ofNat n) • base = n • base from natCast_zsmul base n]
  exact ⟨congrArg (fun p => (ofAffine p).val), fun h => representation.symm.injective (Subtype.ext h)⟩

/-- Output composition after lifting exact gadget rows to affine wires. The
    recipient stays a raw word throughout; only g_d has a curve witness and
    a cofactor check. -/
structure OutputTrace (i : OutputInputs) (w : OutputWitness) : Prop where
  run : ∃ gd cv epk cm : Affine,
    w.diversifiedBase = (ofAffine gd).val ∧
    (∃ inv : Fr, ((8 : Nat) • gd).x * inv = 1) ∧
    ValueTrace w.value w.valueRandomness cv ∧
    EdwardsGadget.MulTrace (binaryDigits w.ephemeralSecret.val 252) gd 0 epk ∧
    NoteTrace w.diversifiedBase.representation w.transmissionKey w.value w.noteRandomness cm ∧
    i.cv = (ofAffine cv).val ∧ i.ephemeralKey = (ofAffine epk).val ∧ i.cmu = (ofAffine cm).val.u

/-- Both directions are over the independent concrete relations, not a
    second statement with a reinterpreted point or hash type. This is the
    composition layer, not a claim that a captured R1CS has been decomposed. -/
theorem outputTrace_iff (i : OutputInputs) (w : OutputWitness) :
    OutputTrace i w ↔ OutputMeaning group Concrete.primitives i w := by
  constructor
  · rintro ⟨gd, cv, epk, cm, hg, hn, hv, he, hc, hcv, hep, hcm⟩
    have hv' := (valueTrace_iff ..).mp hv
    have he' := (varTrace_iff _ _ _ _ w.ephemeralSecret.isLt).mp he
    have hc' := (noteTrace_iff ..).mp hc
    refine ⟨⟨hcv ▸ (ofAffine cv).property, hep ▸ (ofAffine epk).property⟩,
      (show w.diversifiedBase.WellFormed from hg ▸ (ofAffine gd).property),
      ⟨hcm.trans (congrArg Point.u hc'), hcv.trans hv', ?_, ?_⟩⟩
    · rw [hg]
      exact (cofactor_nonSmall gd).mpr ((inverse_row _).mp hn)
    · rw [hg]
      exact hep.trans he'
  · rintro ⟨hi, hw, h⟩
    let gd := toAffine ⟨w.diversifiedBase, hw⟩
    let cv := toAffine ⟨i.cv, hi.1⟩
    let epk := toAffine ⟨i.ephemeralKey, hi.2⟩
    let cmPoint := Concrete.primitives.noteCommit w.noteRandomness w.diversifiedBase.representation w.transmissionKey w.value
    let cm := toAffine ⟨cmPoint, (Concrete.domainLaws.noteCommitSubgroup ..).1⟩
    have hg : (ofAffine gd).val = w.diversifiedBase := congrArg Subtype.val (ofAffine_toAffine ⟨_, hw⟩)
    have hv : (ofAffine cv).val = i.cv := congrArg Subtype.val (ofAffine_toAffine ⟨_, hi.1⟩)
    have he : (ofAffine epk).val = i.ephemeralKey := congrArg Subtype.val (ofAffine_toAffine ⟨_, hi.2⟩)
    have hc : (ofAffine cm).val = cmPoint := congrArg Subtype.val (ofAffine_toAffine ⟨_, (Concrete.domainLaws.noteCommitSubgroup ..).1⟩)
    exact ⟨gd, cv, epk, cm, hg.symm, (inverse_row _).mpr ((cofactor_nonSmall _).mp (hg ▸ h.baseNonSmall)),
      (valueTrace_iff ..).mpr (hv.trans h.valueCommitment),
      (varTrace_iff _ _ _ _ w.ephemeralSecret.isLt).mpr (by rw [he, hg]; exact h.ephemeralIntegrity),
      (noteTrace_iff ..).mpr hc, hv.symm, he.symm, h.noteCommitment.trans (congrArg Point.u hc.symm)⟩

end Zcash.Pools.Sapling.Circuit
