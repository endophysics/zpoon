module

public import Zcash.Primitives.Groth16.ProofWire
import Zcash.Primitives.EthLib.Base.Proofs.Bytes
import Zcash.Primitives.EthLib.Base.Proofs.Except

@[expose] public section

namespace Zcash.Primitives.Groth16.KeyWire

open EthLib.Cryptography.Bls EthLib.Base Wire

/-- The SDK's uncompressed readers admit canonical infinity, unlike the
    additional proof-component and IC checks. Finite points have z = 1. -/
def Affine₁ (p : G1) : Prop :=
  (p = G1.zero ∨ ∃ x y : Fp, p = ⟨x, y, Fp.one⟩ ∧ y * y = x * x * x + Fp.ofNat 4) ∧
  G1.inSubgroup p = true

def Affine₂ (p : G2) : Prop :=
  (p = G2.zero ∨ ∃ x y : Fp2, p = ⟨x, y, Fp2.one⟩ ∧ y * y = x * x * x + G2.bTwist) ∧
  G2.inSubgroup p = true

theorem Affine₁.valid {p : G1} (h : Affine₁ p) : G1.Valid p ∧ G1.inSubgroup p = true := by
  refine ⟨?_, h.2⟩
  rcases h.1 with rfl | ⟨_, _, rfl, eq⟩
  · exact G1.valid_zero
  · exact G1.valid_of_affine_eq eq

theorem Affine₂.valid {p : G2} (h : Affine₂ p) : G2.Valid p ∧ G2.inSubgroup p = true := by
  refine ⟨?_, h.2⟩
  rcases h.1 with rfl | ⟨_, _, rfl, eq⟩
  · exact G2.valid_zero
  · exact G2.valid_of_affine_equation eq

@[simp] theorem infinity_size (n) : (infinity n).size = n := size_bytesOfVector _

@[simp] theorem encodeG1_size (p) : (encodeG1 p).size = 96 := by
  unfold encodeG1; split <;> simp [Fp.size_toBytesBE]

@[simp] theorem encodeG2_size (p) : (encodeG2 p).size = 192 := by
  unfold encodeG2; split <;> simp

private theorem finite_ne_infinity {x tail : ByteArray} (n : Nat) (sz : 0 < x.size)
    (head : (x.get! 0).toNat < 32) (marker : ((infinity n).get! 0).toNat = 64) :
    x ++ tail ≠ infinity n := by
  intro h
  have atHead : (x ++ tail).get! 0 = x.get! 0 := by
    change (x ++ tail).data[0]! = x.data[0]!
    rw [ByteArray.data_append, getElem!_pos _ 0 (by simp; omega),
      getElem!_pos x.data 0 sz, Array.getElem_append_left sz]
  rw [← h, atHead] at marker
  omega

private theorem infinity_head (n : Nat) (h : 0 < n) :
    ((infinity n).get! 0).toNat = 64 := by
  change ((infinity n).data[0]!).toNat = 64
  rw [getElem!_pos _ 0 (by simpa using h)]
  simp [infinity, bytesOfVector]

private theorem read_infinity₁ : readG1 (infinity 96) = .ok G1.zero := by
  rw [readG1, ite_eq_right (by simp), ite_eq_left (by simp)]
  rfl

private theorem read_infinity₂ : readG2 (infinity 192) = .ok G2.zero := by
  rw [readG2, ite_eq_right (by simp), ite_eq_left (by simp)]
  rfl

private theorem halves {a b : ByteArray} {n : Nat} (ha : a.size = n) (hb : b.size = n) :
    (a ++ b).extract 0 n = a ∧ (a ++ b).extract n (n+n) = b :=
  ⟨ByteArray.extract_append_eq_left ha.symm, ByteArray.extract_append_eq_right ha.symm (by rw [ha, hb])⟩

theorem readFp2_iff {raw : ByteArray} {x : Fp2} :
    readFp2 raw = .ok x ↔ G2.fp2ToBytes x = raw := by
  simp only [readFp2, throw_eq_error, error_bind, proceed, bne_iff_ne, not_not, bind_ok,
    Wire.map_ok, pure_eq_ok, Except.ok.injEq]
  constructor
  · rintro ⟨len, c1, h1, c0, h0, rfl⟩
    exact (join (Fp.toBytesBE_fromBytesBE h1) (Fp.toBytesBE_fromBytesBE h0)
      (by decide) (by decide)).trans (whole len)
  · rintro rfl
    exact ⟨G2.size_fp2ToBytes _, _, G2.fromBytesBE_fp2ToBytes_c1 _, _, G2.fromBytesBE_fp2ToBytes_c0 _, rfl⟩

theorem readG1_iff {raw : ByteArray} {p : G1} :
    readG1 raw = .ok p ↔ Affine₁ p ∧ encodeG1 p = raw := by
  constructor
  · intro h
    by_cases id : raw = infinity 96
    · subst raw
      cases Except.ok.inj (h.symm.trans read_infinity₁)
      refine ⟨⟨.inl rfl, ?_⟩, ?_⟩
      · rw [G1.inSubgroup, ite_eq_left G1.isInfinity_zero]
      · rw [encodeG1, ite_eq_left G1.isInfinity_zero]
    simp only [readG1, throw_eq_error, error_bind, proceed, bne_iff_ne, not_not, beq_iff_eq,
      id, ↓reduceIte, bind_ok, Wire.map_ok, pure_eq_ok, success, Bool.not_eq_true',
      Bool.not_eq_false, Fp.beq_iff] at h
    obtain ⟨len, x, hx, y, hy, eq, sub, rfl⟩ := h
    have curve : y * y = x * x * x + Fp.ofNat 4 := by simpa [Fp.beq_iff] using eq
    refine ⟨⟨.inr ⟨x, y, rfl, curve⟩, sub⟩, ?_⟩
    have f : (⟨x,y,Fp.one⟩ : G1).isInfinity = false := Fp.one_isZero
    rw [encodeG1, ite_eq_right (by rw [f]; decide), G1.toAffine_of_z_one]
    exact (join (Fp.toBytesBE_fromBytesBE hx) (Fp.toBytesBE_fromBytesBE hy)
      (by decide) (by decide)).trans (whole len)
  · rintro ⟨⟨aff, sub⟩, rfl⟩
    rcases aff with rfl | ⟨x, y, rfl, curve⟩
    · rw [encodeG1, ite_eq_left G1.isInfinity_zero, read_infinity₁]
    have f : (⟨x,y,Fp.one⟩ : G1).isInfinity = false := Fp.one_isZero
    have nonzero : x.toBytesBE ++ y.toBytesBE ≠ infinity 96 :=
      finite_ne_infinity _ (by rw [Fp.size_toBytesBE]; decide) (Fp.toBytesBE_head_lt _) (infinity_head _ (by decide))
    obtain ⟨left, right⟩ := halves (Fp.size_toBytesBE x) (Fp.size_toBytesBE y)
    simp only [show 48 + 48 = 96 from rfl] at right
    rw [encodeG1, ite_eq_right (by rw [f]; decide), G1.toAffine_of_z_one]
    simp only [readG1, throw_eq_error, error_bind, proceed, bne_iff_ne, not_not, beq_iff_eq,
      nonzero, ↓reduceIte, bind_ok, Wire.map_ok, pure_eq_ok, success, Bool.not_eq_true',
      Bool.not_eq_false, left, right]
    exact ⟨by simp [Fp.size_toBytesBE], x, Fp.fromBytesBE_toBytesBE x, y,
      Fp.fromBytesBE_toBytesBE y, by simpa using Fp.beq_iff.mpr curve, sub, rfl⟩

theorem readG2_iff {raw : ByteArray} {p : G2} :
    readG2 raw = .ok p ↔ Affine₂ p ∧ encodeG2 p = raw := by
  constructor
  · intro h
    by_cases id : raw = infinity 192
    · subst raw
      cases Except.ok.inj (h.symm.trans read_infinity₂)
      refine ⟨⟨.inl rfl, ?_⟩, ?_⟩
      · rw [G2.inSubgroup, ite_eq_left G2.isInfinity_zero]
      · rw [encodeG2, ite_eq_left G2.isInfinity_zero]
    simp only [readG2, throw_eq_error, error_bind, proceed, bne_iff_ne, not_not, beq_iff_eq,
      id, ↓reduceIte, bind_ok, readFp2_iff, pure_eq_ok, success, Bool.not_eq_true',
      Bool.not_eq_false, Fp2.beq_iff_eq] at h
    obtain ⟨len, x, hx, y, hy, eq, sub, rfl⟩ := h
    have curve : y * y = x * x * x + G2.bTwist := by simpa [Fp2.beq_iff_eq] using eq
    refine ⟨⟨.inr ⟨x, y, rfl, curve⟩, sub⟩, ?_⟩
    have f : (⟨x,y,Fp2.one⟩ : G2).isInfinity = false := Fp2.one_isZero
    rw [encodeG2, ite_eq_right (by rw [f]; decide), G2.toAffine_of_z_one]
    exact (join hx hy (by decide) (by decide)).trans (whole len)
  · rintro ⟨⟨aff, sub⟩, rfl⟩
    rcases aff with rfl | ⟨x, y, rfl, curve⟩
    · rw [encodeG2, ite_eq_left G2.isInfinity_zero, read_infinity₂]
    have f : (⟨x,y,Fp2.one⟩ : G2).isInfinity = false := Fp2.one_isZero
    have nonzero : G2.fp2ToBytes x ++ G2.fp2ToBytes y ≠ infinity 192 :=
      finite_ne_infinity _ (by simp) (G2.fp2ToBytes_head_lt _) (infinity_head _ (by decide))
    obtain ⟨left, right⟩ := halves (G2.size_fp2ToBytes x) (G2.size_fp2ToBytes y)
    simp only [show 96 + 96 = 192 from rfl] at right
    rw [encodeG2, ite_eq_right (by rw [f]; decide), G2.toAffine_of_z_one]
    simp only [readG2, throw_eq_error, error_bind, proceed, bne_iff_ne, not_not, beq_iff_eq,
      nonzero, ↓reduceIte, bind_ok, readFp2_iff, pure_eq_ok, success, Bool.not_eq_true',
      Bool.not_eq_false, left, right]
    exact ⟨by simp, x, rfl, y, rfl, by simpa using Fp2.beq_iff_eq.mpr curve, sub, rfl⟩

end Zcash.Primitives.Groth16.KeyWire
