import Ironwood.Snark.Keygen.CertificateConstantRowsOperations
import Ironwood.Snark.Keygen.CertificateFixedRowsData
import Ironwood.Snark.Keygen.CertificateFixedRowsReplay

namespace Zcash.Snark.Keygen

open Halo2 Layout Std Zcash.Circuits Zcash.Circuits.Action Zcash.Circuits.Action.Circuit
open Zcash.Circuits.Specs.Sinsemilla (Generators)

private theorem tableAssignments_append {F : Type} (usable : ℕ)
    (left right : Operations F) :
    tableAssignments usable (left ++ right) =
      tableAssignments usable left ++ tableAssignments usable right := by
  induction left with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [tableAssignments, ih, List.append_assoc]

private theorem tableAssignments_eq_nil {F : Type} (usable : ℕ) {ops : Operations F}
    (h : ops.loadedTableColumns = []) : tableAssignments usable ops = [] := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | region name body => exact ih h
    | constrainInstance cell col row => exact ih h
    | loadTable table values =>
      cases values with
      | nil => exact ih h
      | cons first tail => simp [Operations.loadedTableColumns] at h

private theorem tableAssignments_eq_nil_of_tableRowExtent_eq_zero (usable : ℕ)
    {ops : Operations Fp}
    (h : (FloorPlanner.synthesisSummary ops).tableRowExtent = 0) :
    tableAssignments usable ops = [] :=
  tableAssignments_eq_nil usable (Operations.loadedTableColumns_eq_nil_of_tableRowExtent_eq_zero h)

private theorem witness_tableAssignments (usable : ℕ) (G : Generators) (W : Witnesses Fp)
    (cfg : Config) (i : RegionIndex) :
    tableAssignments usable ((synthWitness G W cfg).operations i) =
      tableAssignments usable ((Sinsemilla.load G cfg.sinsemilla1.generatorTable).operations i) := by
  have hpoint : ∀ input j, tableAssignments usable
      ((Ecc.WitnessPoint.pointFormal.call cfg.eccConfig.witnessPoint input).operations j) = [] := by
    intro input j
    apply tableAssignments_eq_nil_of_tableRowExtent_eq_zero
    rw [Ecc.WitnessPoint.pointFormal.call_synthesisSummary]
    simp [Ecc.WitnessPoint.pointSynthesisSummary, synthesis_summary_norm]
  have hpointNonId : ∀ input j, tableAssignments usable
      ((Ecc.WitnessPoint.pointNonIdFormal.call cfg.eccConfig.witnessPoint input).operations j) = [] := by
    intro input j
    apply tableAssignments_eq_nil_of_tableRowExtent_eq_zero
    rw [Ecc.WitnessPoint.pointNonIdFormal.call_synthesisSummary]
    simp [Ecc.WitnessPoint.pointNonIdSynthesisSummary, synthesis_summary_norm]
  simp only [synthWitness, loadPrivate, hpoint, hpointNonId, circuit_norm,
    tableAssignments_append, tableAssignments, List.append_nil, List.nil_append]

private theorem mainPost_tableAssignments (usable : ℕ) (G : Generators) (B : Bases)
    (cfg : Config) (i : RegionIndex) :
    tableAssignments usable ((mainPost G B cfg ()).operations i) =
      tableAssignments usable ((Sinsemilla.load G cfg.sinsemilla1.generatorTable).operations i) := by
  have hchecks : ∀ wc j, tableAssignments usable
      ((synthChecks G B hintWitnesses cfg wc).operations j) = [] := by
    intro wc j
    apply tableAssignments_eq_nil_of_tableRowExtent_eq_zero
    rw [synthChecks_synthesisSummary_eq, synthChecksSynthesisSummary_tableRowExtent_eq]
  have hnotes : ∀ wc cc j, tableAssignments usable
      ((synthNotes G B hintWitnesses cfg wc cc).operations j) = [] := by
    intro wc cc j
    apply tableAssignments_eq_nil_of_tableRowExtent_eq_zero
    rw [synthNotes_synthesisSummary_eq, synthNotesSynthesisSummary_tableRowExtent_eq]
  have hcross : ∀ out j, tableAssignments usable
      ((synthCrossAddressChecks cfg out).operations j) = [] := by
    intro out j
    apply tableAssignments_eq_nil_of_tableRowExtent_eq_zero
    rw [synthCrossAddressChecks_synthesisSummary_eq,
      synthCrossAddressChecksSynthesisSummary_tableRowExtent_eq]
  simp only [mainPost, Circuit.operations_bind, Circuit.operations_pure, List.append_nil,
    FormalCircuit.call_operations, baseCircuit, main, CircuitPreNU63.synthesize, synthesizeBase,
    tableAssignments_append, hchecks, hnotes, hcross, witness_tableAssignments]

private def tableValues : ℕ → List Fp
  | 0 => (List.range 1024).map (Nat.cast : ℕ → Fp)
  | 1 => (List.range 1024).map fun i => (Specs.Sinsemilla.orchardGenerators.S i).x
  | _ => (List.range 1024).map fun i => (Specs.Sinsemilla.orchardGenerators.S i).y

private def tableWrites : List (FixedAssignment Fp) :=
  (List.range 3).flatMap fun col => tableColumnAssignments 2042 col (tableValues col)

private theorem actionTableAssignments_eq :
    tableAssignments 2042 actionReducedOperations = tableWrites := by
  rw [← actionOperations_eq_reduced]
  change tableAssignments 2042 ((mainPost Specs.Sinsemilla.orchardGenerators
    orchardBases actionConfig ()).operations 0) = _
  rw [mainPost_tableAssignments, Sinsemilla.load_operations]
  rfl

private def tableBlock (usable : ℕ) (values : List Fp) : List Fp :=
  values ++ List.replicate (usable - values.length) (values.headD 0)

private theorem tableValues_length (col : ℕ) : (tableValues col).length = 1024 := by
  cases col with
  | zero => exact (List.length_map _).trans List.length_range
  | succ col => cases col <;> exact (List.length_map _).trans List.length_range

private theorem tableColumnAssignments_eq_zipIdx (usable col : ℕ)
    (values : List Fp) (hne : values ≠ []) :
    tableColumnAssignments usable col values =
      (tableBlock usable values).zipIdx.map (fun (v, r) => (col, r, v)) := by
  cases values with
  | nil => exact (hne rfl).elim
  | cons first rest =>
    simp only [tableColumnAssignments, tableBlock, List.zipIdx_append, List.map_append,
      List.headD_cons]
    congr 1
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx,
      List.getElem_replicate, Nat.zero_add, Nat.add_comm]

private theorem mem_tableWrites (a : FixedAssignment Fp) :
    a ∈ tableWrites ↔ a.1 < 3 ∧ (tableBlock 2042 (tableValues a.1))[a.2.1]? = some a.2.2 := by
  rcases a with ⟨col, row, value⟩
  have hn (i : ℕ) : tableValues i ≠ [] := by
    intro h
    simpa [h] using tableValues_length i
  simp only [tableWrites, List.mem_flatMap, List.mem_range, tableColumnAssignments_eq_zipIdx _ _ _ (hn _),
    List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨c, hc, ⟨v, r⟩, hget, h⟩
    cases h
    exact ⟨hc, hget⟩
  · rintro ⟨hc, hget⟩
    exact ⟨col, hc, (value, row), hget, rfl⟩

theorem actionTableAssignments_columns (a : FixedAssignment Fp)
    (h : a ∈ tableAssignments 2042 actionReducedOperations) : a.1 < 3 := by
  rw [actionTableAssignments_eq] at h
  exact ((mem_tableWrites a).mp h).1

private theorem tableLookup_eq {F : Type} (writes : List (FixedAssignment F))
    (col row : ℕ) (value : Option F)
    (hvalue : ∀ v, (col, row, v) ∈ writes ↔ value = some v) :
    (fixedWriteTree writes)[toLex (col, row)]? = value := by
  have h := fixedWriteTree_spec writes (col, row)
  cases htree : (fixedWriteTree writes)[toLex (col, row)]? <;> simp only [htree] at h
  · cases hb : value with
    | none => rfl
    | some v => exact False.elim (h (List.mem_map.mpr
        ⟨(col, row, v), (hvalue v).mpr hb, rfl⟩))
  · exact ((hvalue _).mp h).symm

private theorem tableWrite_lookup (col row : ℕ) (hc : col < 3) :
    (fixedWriteTree tableWrites)[toLex (col, row)]? = (tableBlock 2042 (tableValues col))[row]? :=
  tableLookup_eq tableWrites col row _ fun v =>
    (mem_tableWrites (col, row, v)).trans (and_iff_right hc)

private def paddedTable (col : ℕ) : List Fp :=
  tableBlock 2042 (tableValues col) ++ List.replicate 6 0

private theorem paddedTable_length (col : ℕ) : (paddedTable col).length = 2048 := by
  simp only [paddedTable, tableBlock, List.length_append, List.length_replicate, tableValues_length]

private theorem replayTableColumns_eq_padded :
    (replayFixedRows 2048 29 (fixedWriteTree tableWrites)).take 3 =
      (List.range 3).map paddedTable := by
  refine List.ext_getElem (by simp [replayFixedRows]) fun col hc hc' => ?_
  have hcol : col < 3 := by simpa [replayFixedRows] using hc
  simp only [List.getElem_take, replayFixedRows, List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp [paddedTable_length]) fun row hr hr' => ?_
  simp only [List.getElem_map, List.getElem_range, tableWrite_lookup col row hcol, paddedTable,
    List.getElem_append]
  split <;> rename_i h
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none, List.getElem_replicate]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem paddedTables_eq_fixedScalarRows :
    (List.range 3).map paddedTable =
      (fixedScalarRows.take 3).map (List.map (Nat.cast : ℕ → Fp)) := by
  decide +kernel

theorem actionTableAssignments_replay :
    (replayFixedRows 2048 29 (fixedWriteTree
      (tableAssignments 2042 actionReducedOperations))).take 3 =
      (fixedScalarRows.take 3).map (List.map (Nat.cast : ℕ → Fp)) := by
  rw [actionTableAssignments_eq, replayTableColumns_eq_padded, paddedTables_eq_fixedScalarRows]

end Zcash.Snark.Keygen
