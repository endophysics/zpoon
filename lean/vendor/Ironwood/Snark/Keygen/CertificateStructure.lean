import Ironwood.Snark.Keygen.Pipeline
import Ironwood.Circuits.Action.Shape.SelectorMap
import Ironwood.Snark.Fixtures.SingleAction.Honest.Fixture

/-! Kernel-checked structural components of the captured Orchard Action verifying key. -/

namespace Zcash.Snark.Keygen

open Zcash.Snark.Fixture Halo2 Zcash.Circuits.Action Zcash.Arithmetic

/-- The expected selector combination order, excluding the existing fourteen fixed
columns. The bitset packer checks the whole map, including the root order. -/
private def selectorWitness : SelCompressMap :=
  let groups := [[2], [3], [25], [29], [0, 1, 4, 9, 10, 11], [5, 6, 7, 8],
    [12, 13, 14, 15, 16], [17, 20, 21, 22], [18], [19], [23, 24, 26, 27],
    [28, 30, 33, 34, 35, 36], [31, 32, 37, 38, 39, 40, 41],
    [42, 43, 44, 45, 46, 47, 48], [49, 50, 51, 52, 53, 54, 55]]
  { newFixedCols := groups.length
    entries := groups.zipIdx.flatMap fun (group, column) =>
      group.zipIdx.map fun (selector, root) => (selector, ⟨column + 14, group.length, root + 1⟩) }

set_option maxRecDepth 10000 in
/-- Verification of every ordered assignment in the selector witness. -/
private theorem selectorWitness_eq : actionCircuit.selectorMap = selectorWitness := by
  rw [actionSelectorMap_eq_reduced]
  decide +kernel

macro "reduce_action_pinned" : tactic =>
  `(tactic| simp only [TopLevelCircuit.pinnedCS_eq_derive, selectorWitness_eq,
    TopLevelCircuit.constraintSystem, actionCircuit_formalCircuit_eq,
    TopLevelCompilation.constraintSystem, actionFormalCircuit, Circuit.circuit])

/-- Concrete non-commitment domain and permutation scalars. -/
theorem actionKeyScalars_eq :
    (omegaOf actionCircuit.domainExponent, 2 ^ actionCircuit.domainExponent,
      actionCircuit.constraintSystem.blindingFactors, deltaFp,
      actionCircuit.constraintSystem.chunkLen) =
    (vk.omega, vk.n, vk.blindingFactors, vk.delta, vk.chunkLen) := by
  have hblind := actionCircuit_blindingFactors_eq
  change actionCircuit.constraintSystem.blindingFactors = 5 at hblind
  have hchunk : actionCircuit.constraintSystem.chunkLen = 7 := by
    simpa only [TopLevelCircuit.constraintSystem, actionCircuit_formalCircuit_eq] using
      actionConstraintSystem_chunkLen_eq
  rw [TopLevelCircuit.domainExponent, actionCircuit_shape_eq, hblind, hchunk]
  decide +kernel

set_option maxRecDepth 10000 in
/-- The compiled instance, advice, and fixed query layouts agree in their original order. -/
theorem actionKeyQueryLayouts_eq :
    (actionCircuit.pinnedCS.instanceQueryLayout, actionCircuit.pinnedCS.adviceQueryLayout,
      actionCircuit.pinnedCS.fixedQueryLayout) =
    (vk.instanceQueryLayout, vk.adviceQueryLayout, vk.fixedQueryLayout) := by
  reduce_action_pinned
  simp only [PinnedConstraintSystem.derive, projectCS,
    queryWalkInit_inst_toList, queryWalkInit_advice_toList]
  decide +kernel

private def capturedQueryState : QueryState where
  inst := vk.instanceQueryLayout.toArray
  advice := vk.adviceQueryLayout.toArray
  fixed := vk.fixedQueryLayout.toArray

/-- Cache the exact query arrays before reducing the expression erasure. Otherwise
each query in each expression re-runs the full query registration. -/
private theorem compiledQueryState_eq :
    queryWalkInit selectorWitness (TopLevelCompilation.constraintSystem actionFormalCircuit) =
      capturedQueryState := by
  have layouts := actionKeyQueryLayouts_eq
  simp only [TopLevelCircuit.pinnedCS_eq_derive, selectorWitness_eq,
    TopLevelCircuit.constraintSystem, actionCircuit_formalCircuit_eq,
    PinnedConstraintSystem.derive, projectCS, Prod.mk.injEq] at layouts
  rcases layouts with ⟨hi, ha, hf⟩
  apply QueryState.ext
  · simpa only [capturedQueryState, Array.toArray_toList] using congrArg List.toArray ha
  · simpa only [capturedQueryState, Array.toArray_toList] using congrArg List.toArray hf
  · simpa only [capturedQueryState, Array.toArray_toList] using congrArg List.toArray hi

/-- Clean's generic finite-field equality transports through an opaque field
representation theorem. On this concrete field use its direct `ZMod` decider. -/
private theorem pinnedWithConcreteDecider :
    actionCircuit.pinnedCS =
      @PinnedConstraintSystem.derive Fp inferInstance instDecidableEqF
        (TopLevelCompilation.constraintSystem actionFormalCircuit) selectorWitness := by
  simp only [TopLevelCircuit.pinnedCS_eq_derive, selectorWitness_eq,
    TopLevelCircuit.constraintSystem, actionCircuit_formalCircuit_eq]
  exact congrArg (fun eq =>
    @PinnedConstraintSystem.derive Fp inferInstance eq
      (TopLevelCompilation.constraintSystem actionFormalCircuit) selectorWitness)
    (show (fun a b : Fp => FiniteField.instDecidableEq a b) = instDecidableEqF from
      funext fun a => funext fun b => Subsingleton.elim _ _)

set_option maxRecDepth 10000 in
/-- The full flattened compiled gate expression list, including every field constant. -/
theorem actionKeyGates_eq :
    actionCircuit.pinnedCS.gates.map RichExpression.toExpr = vk.gates := by
  simp only [pinnedWithConcreteDecider, PinnedConstraintSystem.derive, projectCS, compiledQueryState_eq]
  decide +kernel

set_option maxRecDepth 10000 in
/-- The original query-relative order and grouping of all fifteen permutation columns. -/
theorem actionKeyPermutationChunks_eq :
    actionCircuit.verifierCS.permutationChunks = vk.permutationChunks := by
  simp only [TopLevelCircuit.verifierCS, TopLevelCircuit.chunkLen, TopLevelCircuit.permutationColumns,
    TopLevelCircuit.constraintSystem, actionCircuit_formalCircuit_eq]
  have hchunk : (TopLevelCompilation.constraintSystem actionFormalCircuit).chunkLen = 7 :=
    actionConstraintSystem_chunkLen_eq
  rw [hchunk]
  reduce_action_pinned
  decide +kernel

set_option maxRecDepth 10000 in
/-- Every input and table expression of all three lookups, in verifier order. -/
theorem actionKeyLookupExprs_eq :
    (List.ofFn fun lookup : Fin shape.numLookups =>
        (actionCircuit.pinnedCS.lookupInputExprs.getD lookup.val []).map RichExpression.toExpr,
     List.ofFn fun lookup : Fin shape.numLookups =>
        (actionCircuit.pinnedCS.lookupTableExprs.getD lookup.val []).map RichExpression.toExpr) =
    (List.ofFn vk.lookupInputExprs, List.ofFn vk.lookupTableExprs) := by
  simp only [pinnedWithConcreteDecider, PinnedConstraintSystem.derive, projectCS, compiledQueryState_eq]
  decide +kernel

end Zcash.Snark.Keygen
