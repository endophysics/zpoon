module

public import Zcash.Primitives.Groth16.CodecProofs
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1Endomorphism
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.HashToCurveMap
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Order
import Zcash.Primitives.EthLib.Cryptography.Proofs.Montgomery

namespace Zcash.Primitives.Groth16.KeyCertificate

open EthLib.Base
open EthLib.Cryptography (BaseField FieldOps Montgomery)
open EthLib.Cryptography.Bls KeyWire

private def fieldBytes (n : Nat) : ByteArray := bytesOfVector (ByteOrder.toBE 48 n)

private theorem fieldBytes_eq {n : Nat} (h : n < Fp.modulus) :
    (Fp.ofNat n).toBytesBE = fieldBytes n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have hv := Fp.val_ofNat_of_lt h
  unfold Fp.val at hv
  exact (Montgomery.toBytesBE_eq (M := Fp.params) (Fp.ofNat n)).trans
    (congrArg (fun x => (ByteOrder.toBE 48 x).toList) hv)

structure G1Words where
  x : Nat
  y : Nat

private def G1Words.point (w : G1Words) : G1 := ⟨Fp.ofNat w.x, Fp.ofNat w.y, Fp.one⟩

private def G1Words.model (w : G1Words) : G1 Fp.Model :=
  ⟨BaseField.ofNat w.x, BaseField.ofNat w.y, FieldOps.one⟩

private theorem G1Words.model_eq (w : G1Words) :
    G1.map Fp.toModel.toHom w.point = w.model := by
  simp only [point, model, G1.map_mk, Fp.toModel_ofNat, Fp.toModel_one]

private def G1Words.curve (w : G1Words) : Bool :=
  let p := w.model
  FieldOps.beq (p.y * p.y) (p.x * p.x * p.x + BaseField.ofNat 4)

private def G1Words.subgroup (w : G1Words) : Bool :=
  let p := w.model
  G1.projectiveEq (G1.sigma p) (G1.neg ((p.mulNat blsX).mulNat blsX))

private def G1Words.check (w : G1Words) : Bool :=
  decide (w.x < Fp.modulus) && decide (w.y < Fp.modulus) && w.curve && w.subgroup

private def G1Words.bytes (w : G1Words) : ByteArray := fieldBytes w.x ++ fieldBytes w.y

private theorem G1Words.finite (w : G1Words) : w.point.isInfinity = false := Fp.one_isZero

private theorem G1Words.sound (w : G1Words) (ok : w.check = true) :
    (Affine₁ w.point ∧ w.point.isInfinity = false) ∧ encodeG1 w.point = w.bytes := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx, hy⟩, curveOk⟩, subOk⟩ := ok
  have curveEq : let p := w.point; p.y * p.y = p.x * p.x * p.x + Fp.ofNat 4 := by
    apply Fp.eq_of_model
    simpa only [curve, ← model_eq, G1.map, Fp.toModel_add, Fp.toModel_mul, Fp.toModel_ofNat] using curveOk
  have sub : G1.inSubgroup w.point = true := by
    rw [G1.inSubgroup, ite_eq_right (by rw [w.finite]; decide), ← G1.map_projectiveEq Fp.toModel.toHom,
      G1.map_sigma, G1.map_neg_fn, G1.map_mulNat, G1.map_mulNat, w.model_eq]
    exact subOk
  refine ⟨⟨⟨.inr ⟨_, _, rfl, curveEq⟩, sub⟩, w.finite⟩, ?_⟩
  rw [encodeG1, ite_eq_right (by rw [w.finite]; decide), point, G1.toAffine_of_z_one]
  exact congrArg₂ (· ++ ·) (fieldBytes_eq hx) (fieldBytes_eq hy)

-- The wire order is c1 before c0, unlike the coordinate constructor.
structure G2Words where
  x1 : Nat
  x0 : Nat
  y1 : Nat
  y0 : Nat

private def G2Words.point (w : G2Words) : G2 :=
  ⟨⟨Fp.ofNat w.x0, Fp.ofNat w.x1⟩, ⟨Fp.ofNat w.y0, Fp.ofNat w.y1⟩, Fp2.one⟩

private def G2Words.model (w : G2Words) : G2 Fp.Model :=
  ⟨⟨BaseField.ofNat w.x0, BaseField.ofNat w.x1⟩, ⟨BaseField.ofNat w.y0, BaseField.ofNat w.y1⟩, Fp2.one⟩

private theorem G2Words.model_eq (w : G2Words) :
    G2.map Fp.toModel w.point = w.model := by
  simp only [point, model, G2.map_mk, Fp2.map_mk, Fp2.map_one, Fp.toModel_ofNat]

private def G2Words.curve (w : G2Words) : Bool :=
  let p := w.model
  (p.y * p.y).beq (p.x * p.x * p.x + G2.bTwist)

private def G2Words.subgroup (w : G2Words) : Bool :=
  let p := w.model
  (G2.psi p).projectiveEq (G2.neg (p.mulNat blsX))

private def G2Words.check (w : G2Words) : Bool :=
  decide (w.x1 < Fp.modulus) && decide (w.x0 < Fp.modulus) &&
    decide (w.y1 < Fp.modulus) && decide (w.y0 < Fp.modulus) && w.curve && w.subgroup

private def G2Words.bytes (w : G2Words) : ByteArray :=
  (fieldBytes w.x1 ++ fieldBytes w.x0) ++ (fieldBytes w.y1 ++ fieldBytes w.y0)

private theorem G2Words.finite (w : G2Words) : w.point.isInfinity = false := Fp2.one_isZero

private theorem G2Words.sound (w : G2Words) (ok : w.check = true) :
    Affine₂ w.point ∧ encodeG2 w.point = w.bytes := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hx1, hx0⟩, hy1⟩, hy0⟩, curveOk⟩, subOk⟩ := ok
  have curveEq : let p := w.point; p.y * p.y = p.x * p.x * p.x + G2.bTwist := by
    apply Fp2.beq_iff_eq.mp
    simpa only [curve, ← model_eq, G2.map, G1.map, Fp2.hom, ← G2.map_bTwist Fp.toModel,
      ← Fp2.map_mul, ← Fp2.map_add, Fp2.map_beq] using curveOk
  have sub : G2.inSubgroup w.point = true := by
    rw [G2.inSubgroup, ite_eq_right (by rw [w.finite]; decide), G2.projectiveEq_model, HashToCurve.map_psi,
      G2.map_neg_fn, G2.map_mulNat, w.model_eq]
    exact subOk
  refine ⟨⟨.inr ⟨_, _, rfl, curveEq⟩, sub⟩, ?_⟩
  rw [encodeG2, ite_eq_right (by rw [w.finite]; decide), point, G2.toAffine_of_z_one]
  change ((Fp.ofNat w.x1).toBytesBE ++ (Fp.ofNat w.x0).toBytesBE) ++
    ((Fp.ofNat w.y1).toBytesBE ++ (Fp.ofNat w.y0).toBytesBE) = _
  exact congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (fieldBytes_eq hx1) (fieldBytes_eq hx0))
    (congrArg₂ (· ++ ·) (fieldBytes_eq hy1) (fieldBytes_eq hy0))

structure Coordinates where
  alpha : G1Words
  betaG1 : G1Words
  beta : G2Words
  gamma : G2Words
  deltaG1 : G1Words
  delta : G2Words
  ic : List G1Words

def Coordinates.key (w : Coordinates) : VerifyingKey :=
  ⟨w.alpha.point, w.betaG1.point, w.beta.point, w.gamma.point, w.deltaG1.point,
    w.delta.point, w.ic.map G1Words.point⟩

def Coordinates.check (w : Coordinates) : Bool :=
  w.alpha.check && w.betaG1.check && w.beta.check && w.gamma.check && w.deltaG1.check &&
    w.delta.check && w.ic.all G1Words.check

def Coordinates.bytes (w : Coordinates) : ByteArray :=
  w.ic.foldl (fun out p => out ++ p.bytes)
    (w.alpha.bytes ++ w.betaG1.bytes ++ w.beta.bytes ++ w.gamma.bytes ++ w.deltaG1.bytes ++
      w.delta.bytes ++ countBytes w.ic.length)

theorem Coordinates.arity (w : Coordinates) : w.key.ic.length = w.ic.length := by simp [key]

private theorem ic_encode (ps : List G1Words) (ok : ps.all G1Words.check = true) (init : ByteArray) :
    (ps.map G1Words.point).foldl (fun out p => out ++ encodeG1 p) init =
      ps.foldl (fun out (p : G1Words) => out ++ p.bytes) init := by
  induction ps generalizing init with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.map_cons, List.foldl_cons, (p.sound ok.1).2, ih ok.2]

/-- The arithmetic checks establish the production codec's validity and
encoding relation. It remains to compare the certificate bytes with the artifact. -/
theorem Coordinates.sound (w : Coordinates) (ok : w.check = true) (count : w.key.ic.length < 2^32) :
    w.key.Valid ∧ w.key.encode = w.bytes := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha, hb1⟩, hb⟩, hg⟩, hd1⟩, hd⟩, hi⟩ := ok
  have a := w.alpha.sound ha
  have b1 := w.betaG1.sound hb1
  have b := w.beta.sound hb
  have g := w.gamma.sound hg
  have d1 := w.deltaG1.sound hd1
  have d := w.delta.sound hd
  constructor
  · refine ⟨a.1.1, b1.1.1, b.1, g.1, d1.1.1, d.1, ?_, count⟩
    intro p hp
    change p ∈ w.ic.map G1Words.point at hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    exact (u.sound (List.all_eq_true.mp hi u hu)).1
  · simp only [key, VerifyingKey.encode, List.length_map, a.2, b1.2, b.2, g.2, d1.2, d.2, bytes, ic_encode _ hi]

end Zcash.Primitives.Groth16.KeyCertificate
