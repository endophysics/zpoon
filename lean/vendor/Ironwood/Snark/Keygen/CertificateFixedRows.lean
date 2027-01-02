import Ironwood.Snark.Keygen.CertificateFixedRowsSplit
import Ironwood.Snark.Keygen.CertificateFixedRowsBounds
import Ironwood.Snark.Keygen.CertificateFixedRowsMiddle
import Ironwood.Snark.Keygen.CertificateFixedRowsOuter
import Ironwood.Snark.Keygen.CertificateConstantRowsExact
import Ironwood.Snark.Keygen.CertificateRegionWrites

namespace Zcash.Snark.Keygen

open Halo2 Layout FloorPlanner Zcash.Circuits Zcash.Circuits.Action

private theorem actionN_eq : actionCircuit.n = 2048 := by
  rw [TopLevelCircuit.n, TopLevelCircuit.domainExponent, actionCircuit_shape_eq]
  rfl

private theorem actionFixedCount_eq : actionCircuit.fixedColumnCount = 29 := by
  rw [TopLevelCircuit.fixedColumnCount_eq, actionCircuit_numFixedColumns_eq,
    actionSelectorMap_eq_reduced]
  decide +kernel

private theorem actionUsableRows_eq :
    actionCircuit.usableRowsAt actionCircuit.domainExponent = 2042 := by
  rw [TopLevelCircuit.usableRowsAt, ← TopLevelCircuit.n, actionN_eq]
  have h := actionCircuit_blindingFactors_eq
  change actionCircuit.blindingFactors = 5 at h
  rw [h]

private def reducedActionRawFixed : List (FixedAssignment Fp) :=
  tableAssignments 2042 actionReducedOperations
  ++ Layout.constantAssignments
    (V1.constantAssignments actionOperations
      ((TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index)))
  ++ selectorAssignments actionReducedSelectorMap actionReducedSelectorActivations
  ++ regionAssignments actionReducedRegionStarts (indexedRegions actionReducedOperations 0).1

private theorem actionRawFixed_eq_reduced : actionRawFixed = reducedActionRawFixed := by
  unfold actionRawFixed reducedActionRawFixed rawAssignments
  rw [actionUsableRows_eq, actionSelectorMap_eq_reduced]
  simp only [TopLevelCircuit.operations, TopLevelCircuit.constraintSystem,
    actionCircuit_formalCircuit_eq]
  change tableAssignments 2042 actionOperations
    ++ Layout.constantAssignments _
    ++ selectorAssignments actionReducedSelectorMap
        (TopLevelCompilation.selectorActivations actionFormalCircuit)
    ++ regionAssignments (TopLevelCompilation.regionStarts actionFormalCircuit)
        (indexedRegions actionOperations 0).1 = _
  rw [actionRegionStarts_eq_reduced, actionSelectorActivations_eq_reduced]
  have htable := congrArg (tableAssignments 2042) actionOperations_eq_reduced
  have hregion := congrArg
    (fun ops => regionAssignments actionReducedRegionStarts (indexedRegions ops 0).1)
    actionOperations_eq_reduced
  rw [htable, hregion]
  rfl

private theorem append_bands {α : Type} (rows : List α) :
    rows.take 3 ++ (rows.drop 3).take 11 ++ rows.drop 14 = rows := by
  rw [List.append_assoc, show rows.drop 14 = (rows.drop 3).drop 11 by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

/-- Every domain row comes from the compiled fixed assignments. Tables,
deferred constants, selector activations and region writes retain their
original placement and order even where a column has multiple owners. -/
theorem actionFixedRows_eq_witness :
    actionCircuit.fixedRows = fixedScalarRows.map (List.map fun n : ℕ => (n : Fp)) := by
  rw [actionFixedRows_eq_replay, actionN_eq, actionFixedCount_eq, actionRawFixed_eq_reduced]
  unfold reducedActionRawFixed actionOperations
  have constants : actionReducedConstantAssignments =
      actionReducedConstantCopyEntries.map (fun (v,c,r) => ((v : Fp),c,r)) := by
    apply List.map_congr_left
    rintro ⟨v,c,r⟩ _
    rfl
  rw [actionConstantAssignments_eq_reduced, constants]
  have bounds := actionRegionAssignments_columns actionReducedRegionStarts
  rw [actionOperations_eq_reduced] at bounds
  rw [replayFixedRows_split _ _ _ _ _ _ actionTableAssignments_columns
    actionConstantAssignments_columns (fun a ha => (actionSelectorAssignments_columns a ha).1) bounds,
    actionTableAssignments_replay, actionSelectorAssignments_replay,
    actionRegionAssignments_eq_reduced, actionMiddleAssignments_replay,
    ← List.map_append, ← List.map_append, append_bands]

end Zcash.Snark.Keygen
