import Ironwood.Arithmetic.Domain
import Ironwood.Snark.Keygen.CertificatePermutationRowsReplay
import Ironwood.Snark.Keygen.CertificatePermutationRowsData
import Ironwood.Snark.Keygen.CertificatePermutationRowsCopies

/-! Check the ordered assembly replay and its field labels against the untrusted row witness. -/

namespace Zcash.Snark.Keygen

open Halo2.Layout CompElliptic.Curves.Pasta Zcash.Arithmetic
open PermutationRowsReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem replay_mapping_eq :
    (replay 2048 15 PermutationRowsWitness.copies).mapping.toList =
      PermutationRowsWitness.mapping.entries := by
  decide +kernel

private theorem mapping_ordered : PermutationRowsWitness.mapping.ordered 0 (2048 ^ 2) := by
  decide +kernel

private def checkedImage (p : Address) : Address :=
  (PermutationRowsWitness.mapping.lookup (Nat.pair p.1 p.2)).getD p

private theorem image_eq_checkedImage (p : Address) (hc : p.1 < 15) (hr : p.2 < 2048) :
    Asm.getPair (runAssembly 2048 15 PermutationRowsWitness.copies) p = checkedImage p := by
  rw [← image_eq]
  change (if p.1 < 15 ∧ p.2 < 2048 then
    (replay 2048 15 PermutationRowsWitness.copies).mapping.getD (Nat.pair p.1 p.2) p
    else default) = _
  rw [ite_eq_left ⟨hc, hr⟩, checkedImage,
    PermutationRowsWitness.Tree.lookup_eq_map mapping_ordered _ replay_mapping_eq,
    Std.TreeMap.getD_eq_getD_getElem?]

private def label (p : Address) : Fp :=
  if p.1 < 15 ∧ p.2 < 2048 then powFast deltaFp p.1 * powFast (omegaOf 11) p.2 else 0

private theorem label_eq (p : Address) :
    (deltaPowersArr (FieldDomainParams.delta : Fp) 15)[p.1]! *
      (omegaPowersArr (FieldDomainParams.omega 11 : Fp) 2048)[p.2]! = label p := by
  by_cases hc : p.1 < 15
  · by_cases hr : p.2 < 2048
    · rw [deltaPowersArr_getElem! _ hc, omegaPowersArr_getElem! _ hr,
        pastaDomain_delta_eq, pastaDomain_omega_eq]
      simp [label, hc, hr, powFast_eq_pow]
    · have hsize : ¬p.2 < (omegaPowersArr (FieldDomainParams.omega 11 : Fp) 2048).size := by
        simpa [omegaPowersArr] using hr
      rw [getElem!_neg (omegaPowersArr (FieldDomainParams.omega 11 : Fp) 2048) p.2 hsize]
      change _ * (0 : Fp) = _
      simp [label, hr]
  · have hsize : ¬p.1 < (deltaPowersArr (FieldDomainParams.delta : Fp) 15).size := by
      simpa [deltaPowersArr] using hc
    rw [getElem!_neg (deltaPowersArr (FieldDomainParams.delta : Fp) 15) p.1 hsize]
    change (0 : Fp) * _ = _
    simp [label, hc]

private def labelRow (column : ℕ) : List Fp :=
  (List.range 2048).map fun row => label (checkedImage (column, row))

section ExactLabels

set_option maxRecDepth 30000

private theorem row0_eq : (labelRow 0).map ZMod.val = permutationScalarRow0 := by decide +kernel
private theorem row1_eq : (labelRow 1).map ZMod.val = permutationScalarRow1 := by decide +kernel
private theorem row2_eq : (labelRow 2).map ZMod.val = permutationScalarRow2 := by decide +kernel
private theorem row3_eq : (labelRow 3).map ZMod.val = permutationScalarRow3 := by decide +kernel
private theorem row4_eq : (labelRow 4).map ZMod.val = permutationScalarRow4 := by decide +kernel
private theorem row5_eq : (labelRow 5).map ZMod.val = permutationScalarRow5 := by decide +kernel
private theorem row6_eq : (labelRow 6).map ZMod.val = permutationScalarRow6 := by decide +kernel
private theorem row7_eq : (labelRow 7).map ZMod.val = permutationScalarRow7 := by decide +kernel
private theorem row8_eq : (labelRow 8).map ZMod.val = permutationScalarRow8 := by decide +kernel
private theorem row9_eq : (labelRow 9).map ZMod.val = permutationScalarRow9 := by decide +kernel
private theorem row10_eq : (labelRow 10).map ZMod.val = permutationScalarRow10 := by decide +kernel
private theorem row11_eq : (labelRow 11).map ZMod.val = permutationScalarRow11 := by decide +kernel
private theorem row12_eq : (labelRow 12).map ZMod.val = permutationScalarRow12 := by decide +kernel
private theorem row13_eq : (labelRow 13).map ZMod.val = permutationScalarRow13 := by decide +kernel
private theorem row14_eq : (labelRow 14).map ZMod.val = permutationScalarRow14 := by decide +kernel

private theorem checkedRow_eq (i : Fin 15) :
    (labelRow i.val).map ZMod.val = permutationScalarRows[i.val]! := by
  fin_cases i
  · exact row0_eq
  · exact row1_eq
  · exact row2_eq
  · exact row3_eq
  · exact row4_eq
  · exact row5_eq
  · exact row6_eq
  · exact row7_eq
  · exact row8_eq
  · exact row9_eq
  · exact row10_eq
  · exact row11_eq
  · exact row12_eq
  · exact row13_eq
  · exact row14_eq

end ExactLabels

/-- The compiler's evaluation of the verified ordered copy list is the literal field row witness. -/
theorem permutationRowsWitness_eq :
    ((List.range 15).map fun i => (List.range 2048).map fun j =>
      let p := Asm.getPair (runAssembly 2048 15 PermutationRowsWitness.copies) (i, j)
      (deltaPowersArr (FieldDomainParams.delta : Fp) 15)[p.1]! *
        (omegaPowersArr (FieldDomainParams.omega 11 : Fp) 2048)[p.2]!) =
      permutationScalarRows.map (List.map fun n : ℕ => (n : Fp)) := by
  refine List.ext_getElem (by simp [permutationScalarRows]) fun i hi hi' => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hic : i < 15 := by simpa using hi
  have hw : i < permutationScalarRows.length := by simpa using hi'
  have heq : labelRow i = permutationScalarRows[i].map fun n : ℕ => (n : Fp) := by
    have h := checkedRow_eq ⟨i, hic⟩
    rw [getElem!_pos permutationScalarRows i hw] at h
    rw [← h, List.map_map]
    exact (List.map_id'' ZMod.natCast_zmod_val _).symm
  rw [← heq, labelRow]
  apply List.map_congr_left
  intro j hj
  rw [label_eq, image_eq_checkedImage (i, j) hic (List.mem_range.mp hj)]

end Zcash.Snark.Keygen
