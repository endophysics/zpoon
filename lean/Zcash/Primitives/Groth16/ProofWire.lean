module

public import Zcash.Primitives.Groth16.Codec
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Compress
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1SubgroupSpan
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Subgroup
import Zcash.Primitives.EthLib.Base.Proofs.Bytes
import Zcash.Primitives.EthLib.Base.Proofs.Except

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls EthLib.Base

/-- The SDK proof is affine. Normalization makes equality below equality of
    the decoded records, not just of their projective equivalence classes. -/
structure Proof.Valid (p : Proof) : Prop where
  a : G1.Valid p.a ∧ G1.inSubgroup p.a = true
  b : G2.Valid p.b ∧ G2.inSubgroup p.b = true
  c : G1.Valid p.c ∧ G1.inSubgroup p.c = true
  aFinite : p.a.isInfinity = false
  bFinite : p.b.isInfinity = false
  cFinite : p.c.isInfinity = false
  aAffine : p.a.z = Fp.one
  bAffine : p.b.z = Fp2.one
  cAffine : p.c.z = Fp.one
  twist : G2.isOnTwist p.b = true

theorem Proof.Valid.order {p : Proof} (h : p.Valid) :
    Fr.modulus • G1.toPoint p.a = 0 ∧ Fr.modulus • G2.toPoint p.b = 0 ∧
      Fr.modulus • G1.toPoint p.c = 0 :=
  ⟨(G1.inSubgroup_iff_modulus_smul_eq_zero h.a.1).mp h.a.2,
   (G2.inSubgroup_iff_modulus_smul_eq_zero h.b.1).mp h.b.2,
   (G1.inSubgroup_iff_modulus_smul_eq_zero h.c.1).mp h.c.2⟩

namespace Wire

theorem bind_ok {α β} {m : Except DecodeError α} {k : α → Except DecodeError β} {b : β} :
    m >>= k = .ok b ↔ ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m <;> simp [bind, Except.bind]

theorem map_ok {α} {m : Except BlsError α} {f : BlsError → DecodeError} {b : α} :
    m.mapError f = .ok b ↔ m = .ok b := by cases m <;> simp [Except.mapError]

theorem success {α} {condition : Prop} [Decidable condition] {a b : α} {e : DecodeError} :
    (if condition then Except.ok a else .error e) = .ok b ↔ condition ∧ a = b := by
  split <;> simp_all

theorem proceed {α} {c : Prop} [Decidable c] {x : Except DecodeError α} {e} {a} :
    (if c then Except.error e else x) = .ok a ↔ ¬c ∧ x = .ok a := by
  split <;> simp_all

theorem compressed₁ {raw : ByteArray} {p : G1} :
    compressedG1 raw = .ok p ↔ ∃ bytes, bytesOfVector bytes = raw ∧
      G1.uncompress bytes = .ok p ∧ G1.inSubgroup p = true := by
  simp only [compressedG1, bind_ok, exactBytes_eq_ok_iff, Wire.map_ok, pure_eq_ok,
    throw_eq_error, success]
  constructor
  · rintro ⟨v, h, q, d, g, rfl⟩
    exact ⟨v, ByteArray.ext h, d, g⟩
  · rintro ⟨v, rfl, d, g⟩
    exact ⟨v, rfl, p, d, g, rfl⟩

theorem compressed₂ {raw : ByteArray} {p : G2} :
    compressedG2 raw = .ok p ↔ ∃ bytes, bytesOfVector bytes = raw ∧
      G2.uncompress bytes = .ok p ∧ G2.inSubgroup p = true := by
  simp only [compressedG2, bind_ok, exactBytes_eq_ok_iff, Wire.map_ok, pure_eq_ok,
    throw_eq_error, success]
  constructor
  · rintro ⟨v, h, q, d, g, rfl⟩
    exact ⟨v, ByteArray.ext h, d, g⟩
  · rintro ⟨v, rfl, d, g⟩
    exact ⟨v, rfl, p, d, g, rfl⟩

theorem g1_affine {p : G1} {v} (h : G1.uncompress v = .ok p) (fin : p.isInfinity = false) :
    p.z = Fp.one := by
  rcases G1.uncompress_eq_zero_or h with rfl | ⟨_, _, _, _, rfl⟩
  · simp [G1.isInfinity_zero] at fin
  · rfl

theorem g1_complete {p : G1} (valid : G1.Valid p) (hz : p.z = Fp.one)
    (fin : p.isInfinity = false) : G1.uncompress (G1.compress p) = .ok p := by
  obtain ⟨q, h, e⟩ := G1.uncompress_compress valid
  obtain ⟨inf, xy⟩ := G1.toAffine_congr (G1.uncompress_valid h) valid e
  have z := g1_affine h (inf.trans fin)
  suffices q = p by rwa [this] at h
  cases q with | mk x y w =>
    cases p with | mk u v t =>
      dsimp only at z hz
      subst w; subst t
      rw [G1.toAffine_of_z_one, G1.toAffine_of_z_one] at xy
      cases xy; rfl

theorem proof_parts {raw : ByteArray} {p : Proof} :
    decodeProof raw = .ok p ↔ raw.size = 192 ∧
      compressedG1 (raw.extract 0 48) = .ok p.a ∧ p.a.isInfinity = false ∧
      compressedG2 (raw.extract 48 144) = .ok p.b ∧ p.b.isInfinity = false ∧
      compressedG1 (raw.extract 144 192) = .ok p.c ∧ p.c.isInfinity = false := by
  simp only [decodeProof, throw_eq_error, error_bind, proceed, bind_ok, pure_eq_ok,
    Except.ok.injEq, bne_iff_ne, not_not, Bool.not_eq_true]
  constructor
  · rintro ⟨h, a, ha, fa, b, hb, fb, c, hc, fc, rfl⟩
    exact ⟨h, ha, fa, hb, fb, hc, fc⟩
  · rintro ⟨h, ha, fa, hb, fb, hc, fc⟩
    exact ⟨h, _, ha, fa, _, hb, fb, _, hc, fc, rfl⟩

theorem join {b : ByteArray} {i j k : Nat} {left right : ByteArray}
    (l : left = b.extract i j) (r : right = b.extract j k) (ij : i ≤ j) (jk : j ≤ k) :
    left ++ right = b.extract i k := by
  rw [l, r, ← ByteArray.extract_eq_extract_append_extract j ij jk]

theorem whole {b : ByteArray} {n : Nat} (h : b.size = n) : b.extract 0 n = b :=
  h ▸ ByteArray.extract_zero_size (b := b)

end Wire

open Wire

theorem decodeProof_sound {raw : ByteArray} {p : Proof} (h : decodeProof raw = .ok p) :
    p.Valid ∧ p.encode = raw := by
  obtain ⟨size, ha, fa, hb, fb, hc, fc⟩ := proof_parts.mp h
  obtain ⟨a, aBytes, da, ga⟩ := compressed₁.mp ha
  obtain ⟨b, bBytes, db, gb⟩ := compressed₂.mp hb
  obtain ⟨c, cBytes, dc, gc⟩ := compressed₁.mp hc
  have bz := (G2.uncompress_valid db).resolve_left (by
    intro eq
    rw [eq, G2.isInfinity_zero] at fb
    contradiction)
  refine ⟨⟨⟨G1.uncompress_valid da, ga⟩, ⟨G2.valid_of_isOnTwist_of_z_one bz.1 bz.2, gb⟩,
    ⟨G1.uncompress_valid dc, gc⟩, fa, fb, fc, g1_affine da fa, bz.1, g1_affine dc fc, bz.2⟩, ?_⟩
  rw [Proof.encode, G1.compress_uncompress da, G2.compress_uncompress db, G1.compress_uncompress dc]
  exact (join (join aBytes bBytes (by decide) (by decide)) cBytes (by decide) (by decide)).trans
    (whole size)

theorem Proof.Valid.roundTrip {p : Proof} (v : p.Valid) : decodeProof p.encode = .ok p := by
  let a := bytesOfVector (G1.compress p.a)
  let b := bytesOfVector (G2.compress p.b)
  let c := bytesOfVector (G1.compress p.c)
  have ab : (a ++ b).size = 144 := by simp [a, b]
  have first : p.encode.extract 0 48 = a := by
    change ((a ++ b) ++ c).extract 0 48 = a
    rw [ByteArray.append_assoc]; exact ByteArray.extract_append_eq_left (size_bytesOfVector _).symm
  have second : p.encode.extract 48 144 = b := by
    simpa only [a, b, c, size_bytesOfVector, ByteArray.append_assoc, Proof.encode] using
      byteArray_extract_append_append_size a b c
  have third : p.encode.extract 144 192 = c :=
    ByteArray.extract_append_eq_right (a := a ++ b) (b := c) ab.symm (by rw [ab, show c.size = 48 from size_bytesOfVector _])
  rw [proof_parts, first, second, third]
  refine ⟨by simp [Proof.encode], compressed₁.mpr ⟨_, rfl, g1_complete v.a.1 v.aAffine v.aFinite, v.a.2⟩,
    v.aFinite, compressed₂.mpr ⟨_, rfl, G2.uncompress_compress_of_z_one v.bAffine v.twist, v.b.2⟩,
    v.bFinite, compressed₁.mpr ⟨_, rfl, g1_complete v.c.1 v.cAffine v.cFinite, v.c.2⟩, v.cFinite⟩

theorem decodeProof_iff {raw : ByteArray} {p : Proof} :
    decodeProof raw = .ok p ↔ p.Valid ∧ p.encode = raw :=
  ⟨decodeProof_sound, fun ⟨h, e⟩ => e ▸ h.roundTrip⟩

end Zcash.Primitives.Groth16
