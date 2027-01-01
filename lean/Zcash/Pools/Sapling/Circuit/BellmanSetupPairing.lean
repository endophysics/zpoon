module

public import Zcash.Pools.Sapling.Circuit.BellmanParameters
public import Zcash.Primitives.Groth16.SetupKeyChecks
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Equiv

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupPairing

open R1CS BellmanParameters
open Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)
open scoped EthLib.Cryptography.Bls.Fr

def scalarIso : Fr ≃+* EthLib.Cryptography.Bls.Fr :=
  EthLib.Cryptography.Bls.Fr.toZMod.symm

abbrev Rep1 (p : G1) (a : Fr) : Prop := G1.Represents p (scalarIso a)
abbrev Rep2 (p : G2) (a : Fr) : Prop := G2.Represents p (scalarIso a)

theorem scalarIso_val (a : Fr) : (scalarIso a).val = a.val := by
  rw [EthLib.Cryptography.Bls.Fr.val_eq]
  exact congrArg ZMod.val (EthLib.Cryptography.Bls.Fr.toZMod.apply_symm_apply a)

theorem commit1 (a : Fr) : Rep1 (commitG1 a) a := by
  simpa only [commitG1, G1.mul, scalarIso_val] using G1.represents_mul_generator (scalarIso a)

theorem commit2 (a : Fr) : Rep2 (commitG2 a) a := by
  simpa only [commitG2, G1.mul, scalarIso_val] using G2.represents_mul_generator (scalarIso a)

theorem rep1_point {p : G1} {a : Fr} (h : Rep1 p a) :
    p.toPoint = (commitG1 a).toPoint := h.2.trans (commit1 a).2.symm

theorem rep2_point {p : G2} {a : Fr} (h : Rep2 p a) :
    G2.toPoint p = G2.toPoint (commitG2 a) := h.2.trans (commit2 a).2.symm

theorem gen1 : Rep1 G1.generator 1 := by
  change G1.Represents G1.generator (scalarIso 1)
  exact (map_one scalarIso).symm ▸ G1.represents_generator

theorem gen2 : Rep2 G2.generator 1 := by
  change G2.Represents G2.generator (scalarIso 1)
  exact (map_one scalarIso).symm ▸ G2.represents_generator

theorem rep1_exists {p : G1} (h : G1.Valid p ∧ G1.inSubgroup p = true) : ∃ a : Fr, Rep1 p a := by
  obtain ⟨a, ha⟩ := G1.exists_mul_generator_of_inSubgroup h.1 h.2
  refine ⟨scalarIso.symm a, h.1, ?_⟩
  rw [scalarIso.apply_symm_apply]
  exact ha

theorem rep2_exists {p : G2} (h : G2.Valid p ∧ G2.inSubgroup p = true) : ∃ a : Fr, Rep2 p a := by
  obtain ⟨a, ha⟩ := G2.exists_mul_generator_of_inSubgroup h.1 h.2
  refine ⟨scalarIso.symm a, h.1, ?_⟩
  rw [scalarIso.apply_symm_apply]
  exact ha

theorem rep1_mul {p : G1} {a : Fr} (h : Rep1 p a) (b : Fr) :
    Rep1 (p.mulNat b.val) (b * a) := by
  refine ⟨G1.valid_mulNat h.1 _, ?_⟩
  rw [G1.toPoint_mulNat h.1, h.2, G1.toPoint_mul_generator, G1.toPoint_mul_generator,
    map_mul, G1.ofFr_mul, scalarIso_val]

theorem rep1_add {p q : G1} {a b : Fr} (hp : Rep1 p a) (hq : Rep1 q b) :
    Rep1 (p.add q) (a + b) := by
  refine ⟨G1.valid_add hp.1 hq.1, ?_⟩
  rw [G1.toPoint_add hp.1 hq.1, hp.2, hq.2, G1.toPoint_mul_generator,
    G1.toPoint_mul_generator, G1.toPoint_mul_generator, map_add, G1.ofFr_add]

theorem rep1_neg {p : G1} {a : Fr} (h : Rep1 p a) : Rep1 (p.neg) (-a) := by
  change G1.Represents (p.neg) (scalarIso (-a))
  rw [map_neg]
  exact G1.Represents.neg h

theorem rep2_mul {p : G2} {a : Fr} (h : Rep2 p a) (b : Fr) :
    Rep2 (G1.mulNat p b.val) (b * a) := by
  refine ⟨G2.valid_mulNat h.1 _, ?_⟩
  rw [G2.toPoint_mulNat h.1, h.2, G2.toPoint_mul_generator, G2.toPoint_mul_generator,
    map_mul, G2.ofFr_mul, scalarIso_val]

theorem rep2_add {p q : G2} {a b : Fr} (hp : Rep2 p a) (hq : Rep2 q b) :
    Rep2 (G1.add p q) (a + b) := by
  refine ⟨G2.valid_add hp.1 hq.1, ?_⟩
  rw [G2.toPoint_add hp.1 hq.1, hp.2, hq.2, G2.toPoint_mul_generator,
    G2.toPoint_mul_generator, G2.toPoint_mul_generator, map_add, G2.ofFr_add]

theorem rep1_finite {p : G1} {a : Fr} (h : Rep1 p a) (finite : p.isInfinity = false) : a ≠ 0 := by
  rintro rfl
  have hz : p.toPoint = 0 := by rw [h.2, map_zero, G1.toPoint_mul_generator, G1.ofFr_zero]
  exact Bool.noConfusion (finite.symm.trans ((G1.isInfinity_eq_true_iff_toPoint_eq_zero h.1).mpr hz))

theorem rep2_finite {p : G2} {a : Fr} (h : Rep2 p a) (finite : p.isInfinity = false) : a ≠ 0 := by
  rintro rfl
  have hz : G2.toPoint p = 0 := by rw [h.2, map_zero, G2.toPoint_mul_generator, G2.ofFr_zero]
  exact Bool.noConfusion (finite.symm.trans ((G2.isInfinity_eq_true_iff_toPoint_eq_zero h.1).mpr hz))

/-- One exact equation. The two pairings are not compressed with any random weight. -/
def compare (p : G1) (q : G2) (r : G1) (s : G2) : Bool :=
  EthLib.Cryptography.Bls.pairingCheck #[(p, q), (r.neg, s)]

theorem compare_iff {p r : G1} {q s : G2} {a b c d : Fr}
    (hp : Rep1 p a) (hq : Rep2 q b) (hr : Rep1 r c) (hs : Rep2 s d) :
    compare p q r s = true ↔ a * b = c * d := by
  rw [compare, EthLib.Cryptography.Bls.pairingLaws.two_pairs hp hq hr.neg hs,
    neg_mul, ← sub_eq_add_neg, ← map_mul, ← map_mul, sub_eq_zero, scalarIso.injective.eq_iff]

/-- Evaluation choice for this offline checker. The logical operation is the
    exact same two-pair equation regardless of the choice of evaluator. -/
structure Evaluator where
  run : G1 → G2 → G1 → G2 → Bool
  exactCompare : ∀ p q r s, run p q r s = compare p q r s

def Evaluator.lean : Evaluator := ⟨compare, fun _ _ _ _ => rfl⟩

/-- Independent fixed-size tasks; the result is still the conjunction of
    every individual slot, not a weighted or probabilistic batch check. -/
def allSlots (n : Nat) (test : Nat → Bool) : Bool :=
  let work := (List.range ((n + 4095) / 4096)).map fun k =>
    Task.spawn fun _ =>
      (List.range (min 4096 (n - 4096 * k))).all fun j => test (4096 * k + j)
  work.all Task.get

@[simp] theorem allSlots_eq_true {n : Nat} {test : Nat → Bool} :
    allSlots n test = true ↔ ∀ i < n, test i = true := by
  simp only [allSlots, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Task.spawn]
  constructor
  · intro h i hi
    have eq := Nat.div_add_mod i 4096
    have a : i / 4096 < (n + 4095) / 4096 := by omega
    have b : i % 4096 < min 4096 (n - 4096 * (i / 4096)) := by omega
    simpa only [eq] using h (i / 4096) a (i % 4096) b
  · intro h k hk j hj
    exact h _ (by omega)

/-- Fixed native interface for the opt-in external setup evaluator:
    G1(x,y,z), G2(x,y,z), G1(x,y,z), G2(x,y,z). Each Fp limb is
    canonical big endian; each Fp₂ coordinate is `(c1,c0)`. Include z
    explicitly: intermediate checks need not use affine representatives. -/
def pack (p : G1) (q : G2) (r : G1) (s : G2) : ByteArray :=
  let bytes1 (p : G1) := p.x.toBytesBE ++ p.y.toBytesBE ++ p.z.toBytesBE
  let bytes2 (p : G2) := G2.fp2ToBytes p.x ++ G2.fp2ToBytes p.y ++ G2.fp2ToBytes p.z
  bytes1 p ++ bytes2 q ++ bytes1 r ++ bytes2 s

theorem encode1_congr {p q : G1} (hp : G1.Valid p) (hq : G1.Valid q)
    (h : p.toPoint = q.toPoint) : KeyWire.encodeG1 p = KeyWire.encodeG1 q := by
  obtain ⟨hi, ha⟩ := G1.toAffine_congr hp hq h
  simp only [KeyWire.encodeG1, hi, ha]

theorem encode2_congr {p q : G2} (hp : G2.Valid p) (hq : G2.Valid q)
    (h : G2.toPoint p = G2.toPoint q) : KeyWire.encodeG2 p = KeyWire.encodeG2 q := by
  obtain ⟨hi, ha⟩ := G2.toAffine_congr hp hq h
  simp only [KeyWire.encodeG2, hi, ha]

end Zcash.Pools.Sapling.Circuit.BellmanSetupPairing
