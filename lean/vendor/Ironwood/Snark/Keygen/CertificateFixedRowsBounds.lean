import Ironwood.Circuits.Action.Shape.Compilation
import Ironwood.Snark.Keygen.CertificateConstantRowsData

namespace Zcash.Snark.Keygen

open Halo2 Layout FloorPlanner Zcash.Circuits Zcash.Circuits.Action

private def middleColumn : RegionColumn → Bool
  | .column .fixed index => decide (3 ≤ index ∧ index < 14)
  | _ => true

set_option maxRecDepth 10000 in
private theorem summaryColumns : actionSynthesisSummary.columns.all middleColumn = true := by
  unfold actionSynthesisSummary Circuit.mainPostSynthesisSummary
    Circuit.synthesizeBaseSynthesisSummary Circuit.synthWitnessSynthesisSummary
    Circuit.synthChecksSynthesisSummary Circuit.synthNotesSynthesisSummary
    Circuit.synthCrossAddressChecksSynthesisSummary
  decide +kernel

/-- The compiler's synthesis footprint bounds every fixed write independently
of how the layouter placed the regions or how the field values were computed. -/
theorem actionRegionAssignments_columns (starts : List ℕ) (a : FixedAssignment Fp)
    (ha : a ∈ regionAssignments starts (indexedRegions actionOperations 0).1) :
    3 ≤ a.1 ∧ a.1 < 14 := by
  obtain ⟨⟨index,body⟩,region,member⟩ := List.mem_flatMap.mp ha
  obtain ⟨name,source⟩ := exists_region_mem_of_mem_indexedRegions _ _ region
  obtain ⟨op,inside,mapped⟩ := List.mem_filterMap.mp member
  cases op <;> cases mapped
  rename_i col row value
  have used : col ∈ actionOperations.regionFixedColumns := by
    rw [Operations.regionFixedColumns, List.mem_flatMap]
    refine ⟨.region name body,source,?_⟩
    exact List.mem_filterMap.mpr ⟨.assignFixed col row value,inside,rfl⟩
  have measured := Operations.mem_synthesisSummary_columns_of_mem_regionFixedColumns used
  rw [← actionSynthesisSummary_eq_operations] at measured
  exact of_decide_eq_true (List.all_eq_true.mp summaryColumns _ measured)

/-- The V1 allocator fills the configured constant column, not any of the
lookup-table or selector columns. -/
theorem actionConstantAssignments_columns (a : FixedAssignment Fp)
    (ha : a ∈ Layout.constantAssignments
      (actionReducedConstantCopyEntries.map fun (v, column, row) => ((v : Fp), column, row))) :
    3 ≤ a.1 ∧ a.1 < 14 := by
  have columns : actionReducedConstantCopyEntries.all (fun e => e.2.1 == 3) = true := by decide +kernel
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨_,_,_⟩,mem,rfl⟩ := List.mem_map.mp member
  have same := beq_iff_eq.mp (List.all_eq_true.mp columns _ mem)
  change 3 ≤ _ ∧ _ < 14
  simp only at same ⊢
  omega

end Zcash.Snark.Keygen
