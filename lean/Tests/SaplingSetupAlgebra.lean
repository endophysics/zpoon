module

import Zcash.Pools.Sapling.Circuit.BellmanParameters
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1SubgroupSpan

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit R1CS
open Zcash.Primitives.Groth16 BellmanParameters
open EthLib.Cryptography.Bls (G1 G2 Fp)
open scoped BigOperators

-- The one synthesized row is x_slot * one = aux0, with its A coefficient
-- supplied separately. Public slots are one, x₁, x₂. The four evaluation
-- nodes include the three mandatory density rows, in that exact order.
private def toy (slot : Nat) (c : Fr) : System :=
  ⟨3, 1, [⟨[⟨.primary slot, c⟩], [⟨.primary 0, 1⟩], [⟨.aux 0, 1⟩]⟩]⟩

-- Only known test scalars; never used with historical parameters.
private def sample : Scalars := ⟨2, 1, 1, 1, 1⟩

private theorem toySize (slot : Nat) (c : Fr) : BellmanQAP.domainSize (toy slot c) = 4 := by
  change 2 ^ Nat.clog 2 4 = 4
  decide

example : sample.NonDegenerate (toy 1 1) := by
  simp [Scalars.NonDegenerate, sample, BellmanQAP.vanishing, toySize]
  decide

private theorem icAtOne (slot : Nat) (c : Fr) :
    icScalar (toy slot c) sample 1 =
      (if slot = 1 then c else 0) * (BellmanQAP.lagrange (toy slot c) 0).eval 2 +
        (BellmanQAP.lagrange (toy slot c) 2).eval 2 := by
  simp only [icScalar, combined, BellmanQAP.columns, BellmanQAP.column_eval, BellmanQAP.indices,
    toySize, Finset.sum_range_succ, Finset.sum_range_zero, sample]
  simp [BellmanQAP.coefficient, BellmanQAP.rowAt, BellmanQAP.densityRow, toy, LC.eval, mul_ite]

-- The constants independently come from ∏_{j≠i}(2−ωʲ)/(ωⁱ−ωʲ), i=0,2.
-- Expand the inverse-DFT specification to field operations, not a native check.
private theorem l0 (slot : Nat) (c : Fr) : (BellmanQAP.lagrange (toy slot c) 0).eval 2 =
    0x1cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffc0000004 := by
  rw [BellmanQAP.lagrange_eval, BellmanQAP.indices, toySize, BellmanQAP.node, pow_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

private theorem l2 (slot : Nat) (c : Fr) : (BellmanQAP.lagrange (toy slot c) 2).eval 2 =
    0x1cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffbfffffff := by
  rw [BellmanQAP.lagrange_eval]
  have node : BellmanQAP.node (toy slot c) 2 = -1 := by
    have hs : BellmanQAP.Supported (toy slot c) := by
      change Nat.clog 2 4 < 32
      decide
    have hp := BellmanQAP.omega_primitive (toy slot c) hs
    rw [toySize] at hp
    have hsquare : (BellmanQAP.omega (toy slot c) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hp.pow_eq_one
    exact (sq_eq_one_iff.mp hsquare).resolve_left (hp.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  rw [node, BellmanQAP.indices, toySize]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

private theorem original : icScalar (toy 1 1) sample 1 =
    0x39f6d3a994cebea4199cec0404d0ec02a9ded2017fff2dff7fffffff80000003 := by
  rw [icAtOne, l0, l2]
  decide

private theorem altered : icScalar (toy 1 2) sample 1 =
    0x56f23d7e5f361df6266b620607396203fece3b023ffec4ff3fffffff40000007 := by
  rw [icAtOne, l0, l2]
  decide

private theorem reordered : icScalar (toy 2 1) sample 1 =
    0x1cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffbfffffff := by
  rw [icAtOne, l0, l2]
  decide

-- Keeping a candidate setup's scalars fixed, the same IC point cannot meet
-- the new obligation for either changed matrix. These are point-level
-- contradictions, not file-digest comparisons.
example {key : VerifyingKey} (h : KeyMatches (toy 1 1) sample key) :
    ¬ KeyMatches (toy 1 2) sample key ∧ ¬ KeyMatches (toy 2 1) sample key := by
  have atSlot : 1 < key.ic.length := by rw [h.ic_length]; decide
  constructor <;> intro wrong
  · have eq := commitG1_injective ((h.ic_at 1 atSlot).symm.trans (wrong.ic_at 1 atSlot))
    rw [original, altered] at eq
    exact (by decide : (0x39f6d3a994cebea4199cec0404d0ec02a9ded2017fff2dff7fffffff80000003 : Fr) ≠
      0x56f23d7e5f361df6266b620607396203fece3b023ffec4ff3fffffff40000007) eq
  · have eq := commitG1_injective ((h.ic_at 1 atSlot).symm.trans (wrong.ic_at 1 atSlot))
    rw [original, reordered] at eq
    exact (by decide : (0x39f6d3a994cebea4199cec0404d0ec02a9ded2017fff2dff7fffffff80000003 : Fr) ≠
      0x1cfb69d4ca675f520cce76020268760154ef6900bfff96ffbfffffffbfffffff) eq

-- Minimal positive complete CRS: one constant, one density row, no padded
-- tail and no auxiliary variables. Only the A query has a serialized point.
private def tiny : System := ⟨1, 0, []⟩
private def tinyKey : VerifyingKey :=
  ⟨G1.generator, G1.generator, G2.generator, G2.generator, G1.generator, G2.generator, [G1.generator]⟩

private theorem g1Wire : KeyWire.Affine₁ G1.generator :=
  ⟨.inr ⟨_, _, rfl, by decide_eq_at_model [G1.generator]⟩,
    (G1.inSubgroup_iff_modulus_smul_eq_zero G1.valid_generator).mpr G1.modulus_smul_generator⟩

private theorem g2Wire : KeyWire.Affine₂ G2.generator :=
  ⟨.inr ⟨_, _, rfl, by decide_eq_at_model [G2.generator, G2.map_bTwist]⟩,
    G2.inSubgroup_generator⟩

private theorem tinySize : BellmanQAP.domainSize tiny = 1 := by decide

private theorem tinyA : aValue tiny sample (.primary 0) = 1 := by
  simp only [aValue, BellmanQAP.columns, BellmanQAP.column_eval, BellmanQAP.lagrange_eval, BellmanQAP.indices,
    tinySize, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [BellmanQAP.coefficient, BellmanQAP.rowAt, BellmanQAP.densityRow, tiny, LC.eval]

private theorem tinyB : bValue tiny sample (.primary 0) = 0 := by
  simp only [bValue, BellmanQAP.columns, BellmanQAP.column_eval, BellmanQAP.indices,
    tinySize, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [BellmanQAP.coefficient, BellmanQAP.rowAt, BellmanQAP.densityRow, tiny, LC.eval]

private theorem tinyIC : icScalars tiny sample = [1] := by
  have hc : (BellmanQAP.columns tiny (.primary 0)).2.2.eval sample.tau = 0 := by
    simp only [BellmanQAP.columns, BellmanQAP.column_eval, BellmanQAP.indices, tinySize,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [BellmanQAP.coefficient, BellmanQAP.rowAt, BellmanQAP.densityRow, tiny, LC.eval]
  have h : icScalar tiny sample 0 = 1 := by
    change (sample.beta * aValue tiny sample (.primary 0) + sample.alpha * bValue tiny sample (.primary 0) +
      (BellmanQAP.columns tiny (.primary 0)).2.2.eval sample.tau) / sample.gamma = 1
    rw [tinyA, tinyB, hc]
    simp [sample]
  simp [icScalars, show tiny.primaryCount = 1 from rfl, h]

private theorem tinyKeyMatches : KeyMatches tiny sample tinyKey := by
  have hg1 : G1.toPoint (commitG1 1) = G1.toPoint G1.generator := by
    rw [commitG1, G1.toPoint_mulNat G1.valid_generator]
    exact one_nsmul _
  have hg2 : G2.toPoint (commitG2 1) = G2.toPoint G2.generator := by
    rw [commitG2, G2.toPoint_mulNat G2.valid_generator]
    exact one_nsmul _
  have valid : tinyKey.Valid :=
    ⟨g1Wire, g1Wire, g2Wire, g2Wire, g1Wire, g2Wire, by
      intro p hp
      have he : p = G1.generator := by simpa [tinyKey] using hp
      subst p
      exact ⟨g1Wire, Fp.one_isZero⟩, by decide⟩
  exact ⟨valid, hg1.symm, hg1.symm, hg2.symm, hg2.symm, hg1.symm, hg2.symm, by
    simp [tinyIC, tinyKey, hg1]⟩

private def counts : ParameterWire.Counts := ⟨0, 0, 1, 0, 0⟩

private def tinyRaw : ByteArray :=
  tinyKey.encode ++ (KeyWire.countBytes 0 ++ (KeyWire.countBytes 0 ++ (KeyWire.countBytes 1 ++
    (KeyWire.encodeG1 (commitG1 1) ++ (KeyWire.countBytes 0 ++ KeyWire.countBytes 0)))))

example : Matches tiny sample tinyKey tinyRaw counts := by
  have keySize' : tinyKey.encode.size = 964 := tinyKey.encode_size
  have hsize : tinyRaw.size = 1080 := by simp [tinyRaw, keySize']
  have skip {a b : ByteArray} {i j : Nat} (h : a.size ≤ i) :
      (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
    rw [ByteArray.extract_append, show a.extract i j = .empty from
      ByteArray.extract_eq_empty_iff.mpr ((Nat.min_le_right _ _).trans h), ByteArray.empty_append]
  have take {a b : ByteArray} : (a ++ b).extract 0 a.size = a := ByteArray.extract_append_eq_left rfl
  have hh : (ParameterWire.layout 1 counts).HasHeaders tinyRaw := by
    constructor
    · refine ⟨by decide, ?_⟩
      change tinyRaw.extract 964 968 = _
      rw [tinyRaw, skip (by simp [keySize']), keySize']
      exact take
    · refine ⟨by decide, ?_⟩
      change tinyRaw.extract 968 972 = _
      rw [tinyRaw, skip (by simp [keySize']), keySize', skip (by simp)]
      exact take
    · refine ⟨by decide, ?_⟩
      change tinyRaw.extract 972 976 = _
      rw [tinyRaw, skip (by simp [keySize']), keySize', skip (by simp), skip (by simp)]
      exact take
    · refine ⟨by decide, ?_⟩
      change tinyRaw.extract 1072 1076 = _
      rw [tinyRaw, skip (by simp [keySize']), keySize', skip (by simp), skip (by simp), skip (by simp), skip (by simp)]
      exact take
    · refine ⟨by decide, ?_⟩
      change tinyRaw.extract 1076 1080 = _
      rw [tinyRaw, skip (by simp [keySize']), keySize', skip (by simp), skip (by simp), skip (by simp), skip (by simp),
        skip (by simp)]
      exact ByteArray.extract_zero_size
    · rw [hsize]; decide
  have domain : BellmanQAP.Supported tiny := by
    change Nat.clog 2 1 < 32
    decide
  refine ⟨domain, ?_, tinyKeyMatches, ?_, hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Scalars.NonDegenerate, sample, BellmanQAP.vanishing, tinySize]
    decide
  · exact ByteArray.extract_append_eq_left keySize'.symm
  · simp [lScalars, tiny]
  · simp [ParameterWire.Query.Binds, ParameterWire.layout, counts, hScalars, tinySize]
  · simp [ParameterWire.Query.Binds, ParameterWire.layout, counts, lScalars, tiny]
  · have ha : aScalars tiny sample = [1] := by
      simp [aScalars, wires, show tiny.auxCount = 0 from rfl, show tiny.primaryCount = 1 from rfl, tinyA]
    rw [ha]
    refine ⟨rfl, ?_⟩
    intro i hi
    have iz : i = 0 := by simpa using hi
    subst i
    change tinyRaw.extract 976 1072 = KeyWire.encodeG1 (commitG1 1)
    rw [tinyRaw, skip (by simp [keySize']), keySize', skip (by simp), skip (by simp), skip (by simp)]
    exact take
  · simp [ParameterWire.Query.Binds, ParameterWire.layout, counts, bScalars, wires,
      show tiny.auxCount = 0 from rfl, show tiny.primaryCount = 1 from rfl, tinyB]
  · simp [ParameterWire.Query.Binds, ParameterWire.layout, counts, bScalars, wires,
      show tiny.auxCount = 0 from rfl, show tiny.primaryCount = 1 from rfl, tinyB]
