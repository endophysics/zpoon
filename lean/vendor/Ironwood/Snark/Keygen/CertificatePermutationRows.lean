import Ironwood.Snark.Keygen.CertificateConstantRows
import Ironwood.Snark.Keygen.CertificatePermutationRowsEval
import Ironwood.Snark.Keygen.CertificatePermutationRowsSourceMerkle
import Ironwood.Snark.Keygen.CertificatePermutationRowsSourceChecks
import Ironwood.Snark.Keygen.CertificatePermutationRowsSourceTail

/-! Bind the checked scalar rows to the real Action compiler input. -/

namespace Zcash.Snark.Keygen

open Halo2 Halo2.Layout Zcash.Circuits.Action
open Zcash.Arithmetic (Fp)
open PermutationRowsSource

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem actionOperations_partition :
    actionReducedOperations.take 75 ++
      (actionReducedOperations.drop 75).take 64 ++
      (actionReducedOperations.drop 139).take 64 ++
      (actionReducedOperations.drop 203).take 66 ++
      (actionReducedOperations.drop 269).take 2 ++
      (actionReducedOperations.drop 271).take 9 ++
      (actionReducedOperations.drop 280).take 6 ++
      (actionReducedOperations.drop 286).take 12 ++
      (actionReducedOperations.drop 298).take 38 ++
      (actionReducedOperations.drop 336).take 47 ++
      (actionReducedOperations.drop 383).take 21 = actionReducedOperations := by
  calc
    _ = actionReducedOperations.take
        (75 + (64 + (64 + (66 + (2 + (9 + (6 + (12 + (38 + (47 + 21)))))))))) := by
      simp only [List.take_add, List.drop_drop]
      simp only [List.append_assoc, Nat.reduceAdd]
    _ = _ := List.take_of_length_le (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem actionStreams_eq :
    copyStreams actionPermutationColumns actionReducedRegionStarts actionReducedOperations =
      (PermutationRowsWitness.copies.take 2822, copyWitnessTargets) := by
  rw [← actionOperations_partition]
  simp only [List.append_assoc, copyStreams_append]
  change joinStreams (sourceBlock 0 75) (joinStreams (sourceBlock 75 64)
    (joinStreams (sourceBlock 139 64) (joinStreams (sourceBlock 203 66)
    (joinStreams (sourceBlock 269 2) (joinStreams (sourceBlock 271 9)
    (joinStreams (sourceBlock 280 6) (joinStreams (sourceBlock 286 12)
    (joinStreams (sourceBlock 298 38) (joinStreams (sourceBlock 336 47) (sourceBlock 383 21)))))))))) = _
  rw [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10]
  exact beq_iff_eq.mp (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem actionCopyWitness_eq :
    V1.copyList (permColsOf (TopLevelCompilation.constraintSystem actionFormalCircuit))
      (TopLevelCompilation.regionStarts actionFormalCircuit) actionOperations
      (constantCopyEntries (TopLevelCompilation.constraintSystem actionFormalCircuit) actionOperations) =
      PermutationRowsWitness.copies := by
  rw [actionPermutationColumns_eq, actionRegionStarts_eq_reduced]
  change V1.copyList _ _ actionOperations
    (constantCopyEntries (TopLevelCompilation.constraintSystem actionFormalCircuit)
      (TopLevelCompilation.operations actionFormalCircuit)) = _
  rw [copyList_eq_copiesFromPositions, actionConstantCopyEntries_positions, actionOperations_eq_reduced]
  unfold copiesFromPositions
  rw [actionStreams_eq]
  exact beq_iff_eq.mp (by decide +kernel)

set_option maxRecDepth 10000 in
/-- The compiler's exact Action permutation rows, in verifying-key column order. -/
theorem actionPermutationRows_eq_witness :
    Halo2.Layout.permutationRows actionCircuit.domainExponent actionCircuit.constraintSystem
      actionCircuit.operations = permutationScalarRows.map (List.map fun n : ℕ => (n : Fp)) := by
  have hk : actionCircuit.domainExponent = 11 := by
    rw [TopLevelCircuit.domainExponent, actionCircuit_shape_eq]
    rfl
  have hcopy :
      V1.copyList (permColsOf (TopLevelCompilation.constraintSystem actionFormalCircuit))
        (FloorPlanner.V1.starts (TopLevelCompilation.operations actionFormalCircuit))
        (TopLevelCompilation.operations actionFormalCircuit)
        (constantCopyEntries (TopLevelCompilation.constraintSystem actionFormalCircuit)
          (TopLevelCompilation.operations actionFormalCircuit)) = PermutationRowsWitness.copies :=
    actionCopyWitness_eq
  simp only [hk, TopLevelCircuit.constraintSystem, TopLevelCircuit.operations, actionCircuit_formalCircuit_eq]
  unfold Halo2.Layout.permutationRows
  dsimp only
  rw [hcopy, actionPermutationColumns_eq]
  exact permutationRowsWitness_eq

end Zcash.Snark.Keygen
