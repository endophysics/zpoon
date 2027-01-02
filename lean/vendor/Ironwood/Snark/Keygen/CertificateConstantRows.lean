import Ironwood.Circuits.Action.Shape.PlannerTrace
import Clean.Halo2.Compiler.CopyLayout
import Ironwood.Snark.Keygen.CertificateConstantRowsData
import Ironwood.Snark.Keygen.CertificateConstantRowsOperations

namespace Zcash.Snark.Keygen

open Halo2 FloorPlanner Zcash.Circuits Zcash.Circuits.Action

private def occupiedIntervals (column : RegionColumn) (starts : List ℕ)
    (shapes : List RegionShape) : List (ℕ × ℕ) :=
  shapes.filterMap fun shape =>
    if shape.columns.contains column then
      let start := starts.getD shape.index 0
      some (start, start + shape.rowCount)
    else none

private theorem rowOccupiedIn_eq_any (column : RegionColumn) (starts : List ℕ)
    (shapes : List RegionShape) (row : ℕ) :
    V1.rowOccupiedIn shapes starts column row =
      (occupiedIntervals column starts shapes).any fun (start, stop) =>
        decide (start ≤ row) && decide (row < stop) := by
  induction shapes with
  | nil => rfl
  | cons shape rest ih =>
    simp only [V1.rowOccupiedIn, occupiedIntervals, List.filterMap_cons] at ih ⊢
    cases shape.columns.contains column <;> simp [ih]

private def measuredIntervals : List (ℕ × ℕ) :=
  occupiedIntervals (.column .fixed 3) actionReducedRegionStarts
    (indexRegionSummaries 0 actionSynthesisSummary.regionShapes)

set_option maxRecDepth 10000 in
private theorem measuredIntervals_eq : measuredIntervals =
    [(1288, 1341), (1341, 1394), (917, 970), (1500, 1553), (1076, 1129),
     (1553, 1606), (864, 917), (970, 1023), (1129, 1182), (1394, 1447),
     (1235, 1288), (1447, 1500), (1182, 1235), (811, 864), (1023, 1076),
     (758, 811), (1658, 1681), (418, 503), (247, 333), (673, 758), (333, 418),
     (1606, 1658), (503, 588), (137, 247), (588, 673)] := by
  unfold measuredIntervals actionSynthesisSummary Circuit.mainPostSynthesisSummary
    Circuit.synthesizeBaseSynthesisSummary Circuit.synthWitnessSynthesisSummary
    Circuit.synthChecksSynthesisSummary Circuit.synthNotesSynthesisSummary
    Circuit.synthCrossAddressChecksSynthesisSummary
  decide +kernel

private theorem constantColumns_eq :
    (TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index) = [3] := by
  decide +kernel

private def constantRows : List ℕ := actionReducedConstantCopyEntries.map (·.2.2)

set_option maxRecDepth 10000 in
private theorem constantPositions_eq :
    (V1.constantFreeRowsFrom (measureRegions actionOperations)
      (V1.starts actionOperations) (V1.placementEnd actionOperations) 3).take 182 = constantRows := by
  rw [measureRegions_eq_synthesisSummary_regionShapes, ← actionSynthesisSummary_eq_operations,
    show V1.starts actionOperations = actionReducedRegionStarts from actionRegionStarts_eq_reduced,
    actionPlacementEnd_eq_1779]
  simp only [V1.constantFreeRowsFrom, rowOccupiedIn_eq_any]
  change ((List.range 1779).filter fun row =>
    !(measuredIntervals.any fun (start, stop) =>
      decide (start ≤ row) && decide (row < stop))).take 182 = constantRows
  rw [measuredIntervals_eq]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem constantValues_length : (V1.constantValues actionOperations).length = 182 := by
  rw [V1.constantValues_length, ← actionSynthesisSummary_eq_operations]
  unfold actionSynthesisSummary Circuit.mainPostSynthesisSummary
    Circuit.synthesizeBaseSynthesisSummary Circuit.synthWitnessSynthesisSummary
    Circuit.synthChecksSynthesisSummary Circuit.synthNotesSynthesisSummary
    Circuit.synthCrossAddressChecksSynthesisSummary
  decide +kernel

private theorem zip_take_length {α β : Type} (left : List α) (right : List β) :
    (left.take right.length).zip right = left.zip right := by
  induction left generalizing right <;> cases right <;> simp [*]

private theorem actionConstantAssignments_eq_positions :
    V1.constantAssignments actionOperations
      ((TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index)) =
      ((constantRows.map fun row => (3, row)).zip (V1.constantValues actionOperations)).map
        (fun ((column, row), value) => (value, column, row)) := by
  unfold V1.constantAssignments
  simp only [constantColumns_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (((V1.constantFreeRowsFrom (measureRegions actionOperations)
    (V1.starts actionOperations) (V1.placementEnd actionOperations) 3).map
      (fun row => (3, row))).zip (V1.constantValues actionOperations)).map
        (fun ((column, row), value) => (value, column, row)) = _
  rw [← zip_take_length, ← List.map_take, constantValues_length, constantPositions_eq]

/-- Every deferred constant occupies the indicated fixed cell, in synthesis order. -/
theorem actionConstantCopyEntries_positions :
    (Layout.constantCopyEntries (TopLevelCompilation.constraintSystem actionFormalCircuit)
      (TopLevelCompilation.operations actionFormalCircuit)).map Prod.snd =
      actionReducedConstantCopyEntries.map Prod.snd := by
  change (Layout.constantCopyEntries _ actionOperations).map Prod.snd = _
  rw [Layout.constantCopyEntries, actionConstantAssignments_eq_positions]
  simp only [List.map_map]
  change (((constantRows.map fun row => (3, row)).zip
      (V1.constantValues actionOperations)).map Prod.fst) = _
  rw [List.map_fst_zip (by rw [List.length_map, constantValues_length]; decide +kernel)]
  decide +kernel

end Zcash.Snark.Keygen
