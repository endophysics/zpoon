import Ironwood.Circuits.Action.Shape

/-! The Action selector map, including the ordered root assignments, from bitset conflicts. -/

namespace Zcash.Circuits.Action

open Halo2 FloorPlanner SelectorBitsets

/-- The order of packed columns and roots depends only on the ordered selectors
and the conflict oracle, not on how the oracle represents each activation set. -/
private def processWith {α : Type} (selectors : List α) (maxDegree offset : ℕ)
    (index degree : α → ℕ) (conflicts : α → α → Bool) : SelCompressMap :=
  let alone := selectors.filter (degree · = 0)
  let rest := selectors.filter (degree · ≠ 0)
  let combinations := buildCombinationsWith maxDegree degree conflicts rest.length rest
  { newFixedCols := alone.length + combinations.length
    entries := (alone.zipIdx.map fun (s, k) => (index s, ⟨k + offset, 1, 1⟩)) ++
      (combinations.zipIdx.flatMap fun (comb, k) =>
        comb.zipIdx.map fun (s, p) => (index s, ⟨alone.length + k + offset, comb.length, p + 1⟩)) }

private theorem processWith_map {α : Type} (selectors : List α) (maxDegree offset : ℕ)
    (describe : α → SelectorDescription) (degree : α → ℕ) (conflicts : α → α → Bool)
    (hdegree : ∀ s, (describe s).maxDegree = degree s)
    (hconflicts : ∀ s t, (describe s).conflicts (describe t) = conflicts s t) :
    let packed := process (selectors.map describe) maxDegree
    { packed with entries := packed.entries.map fun (s, sc) =>
          (s, { sc with packedCol := sc.packedCol + offset }) } =
      processWith selectors maxDegree offset (fun s => (describe s).selector) degree conflicts := by
  have hzero : (fun s => decide ((describe s).maxDegree = 0)) =
      fun s => decide (degree s = 0) := by funext s; rw [hdegree]
  have hnonzero : (fun s => decide ((describe s).maxDegree ≠ 0)) =
      fun s => decide (degree s ≠ 0) := by funext s; rw [hdegree]
  simp only [process, processWith, List.filter_map, Function.comp_def, hzero, hnonzero,
    List.length_map, ← buildCombinationsWith_selectorDescription]
  rw [buildCombinationsWith_map maxDegree _ degree SelectorDescription.maxDegree conflicts
    SelectorDescription.conflicts describe hdegree hconflicts]
  simp only [List.length_map, List.map_append, List.map_flatMap, List.map_map, List.zipIdx_map,
    Function.comp_def, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq]

private def masks : Array ℕ := placedRowMasks actionReducedRegionStarts 0
  actionSynthesisSummary.regionSelectorActivations 56

private def selectorIndices : List (Fin 56) := List.finRange 56

def actionReducedSelectorMap : SelCompressMap :=
  processWith selectorIndices 9 14 Fin.val (fun i => actionSelectorDegrees[i.val]!)
    (fun s t => masks[s.val]! &&& masks[t.val]! != 0)

/-- The exact Action selector map, not just its column count, is determined by the
proved planner starts and selector masks. -/
theorem actionSelectorMap_eq_reduced : actionCircuit.selectorMap = actionReducedSelectorMap := by
  rw [actionCircuit.selectorMap_eq_derive, actionCircuit.n_eq_two_pow_domainExponent,
    TopLevelCircuit.domainExponent, actionCircuit_shape_eq]
  simp only [TopLevelCircuit.constraintSystem, TopLevelCircuit.selectorActivations,
    actionCircuit_formalCircuit_eq, actionShape]
  rw [actionSelectorActivations_eq_reduced]
  have hcount : (TopLevelCompilation.constraintSystem actionFormalCircuit).numSelectors = 56 := by
    simpa only [← actionCircuit_formalCircuit_eq, TopLevelCircuit.selectorCount,
      TopLevelCircuit.constraintSystem] using actionCircuit_selectorCount_eq
  have hfixed : (TopLevelCompilation.constraintSystem actionFormalCircuit).numFixedColumns = 14 := by
    simpa only [← actionCircuit_formalCircuit_eq, TopLevelCircuit.constraintSystem] using
      actionCircuit_numFixedColumns_eq
  have hdegree : csDegree (TopLevelCompilation.constraintSystem actionFormalCircuit) = 9 := by
    rw [TopLevelCompilation.constraintSystem_csDegree]
    simpa only [← actionCircuit_formalCircuit_eq, TopLevelCircuit.constraintDegree] using
      actionCircuit_constraintDegree_eq
  have hrows : ∀ activation ∈ actionReducedSelectorActivations, activation.2 < 2 ^ 11 := by
    rw [← actionSelectorActivations_eq_reduced]
    exact actionSelectorActivation_row_lt_domain
  let describe (s : Fin 56) : SelectorDescription :=
    ⟨s, (activationTable (2 ^ 11) 56 actionReducedSelectorActivations)[s.val]!,
      actionSelectorDegrees[s.val]!⟩
  have hindices : selectorIndices.map Fin.val = List.range 56 := by decide +kernel
  have hdescs : selectorIndices.map describe =
      (List.range 56).map fun s =>
        SelectorDescription.mk s (activationTable (2 ^ 11) 56 actionReducedSelectorActivations)[s]!
          actionSelectorDegrees[s]! := by
    rw [← hindices, List.map_map]
    rfl
  unfold deriveSelCompressMap actionReducedSelectorMap
  rw [hcount, hfixed, hdegree, actionSelectorMaxDegrees_eq]
  dsimp only
  rw [← hdescs]
  apply processWith_map selectorIndices 9 14 describe
  · intro s; rfl
  · intro s t
    unfold masks
    rw [getElem!_placedRowMasks _ _ _ _ _ s.isLt, getElem!_placedRowMasks _ _ _ _ _ t.isLt,
      ← actionReducedSelectorActivations, ← selectorActivationsConflict_eq]
    exact selectorDescription_conflicts_eq_selectorActivationsConflict
      (2 ^ 11) 56 actionReducedSelectorActivations s t s.isLt t.isLt hrows

end Zcash.Circuits.Action
