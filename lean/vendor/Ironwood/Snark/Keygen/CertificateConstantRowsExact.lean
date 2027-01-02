import Ironwood.Snark.Keygen.CertificateConstantRows
import Ironwood.Snark.Keygen.CertificateWindowProjectionRunningSum

namespace Zcash.Snark.Keygen

open Halo2 FloorPlanner Zcash.Circuits Zcash.Circuits.Action

/-- Only the region order matters when collecting constant values. -/
private def replayConstantValues : Operations Fp → List Fp
  | [] => []
  | .region _ body :: ops => V1.regionConstantValues body ++ replayConstantValues ops
  | _ :: ops => replayConstantValues ops

private theorem constantValues_eq_replay (ops : Operations Fp) :
    V1.constantValues ops = replayConstantValues ops := by
  have indexed (start : ℕ) :
      (indexedRegions ops start).1.flatMap (V1.regionConstantValues ∘ Prod.snd) =
        replayConstantValues ops := by
    induction ops generalizing start with
    | nil => rfl
    | cons op ops ih =>
      cases op <;> simp only [indexedRegions, List.flatMap_cons, replayConstantValues,
        Function.comp_apply, ih]
  exact indexed 0

set_option maxRecDepth 10000 in
private theorem constantValues_length : (V1.constantValues actionOperations).length = 182 := by
  rw [V1.constantValues_length, ← actionSynthesisSummary_eq_operations]
  unfold actionSynthesisSummary Circuit.mainPostSynthesisSummary
    Circuit.synthesizeBaseSynthesisSummary Circuit.synthWitnessSynthesisSummary
    Circuit.synthChecksSynthesisSummary Circuit.synthNotesSynthesisSummary
    Circuit.synthCrossAddressChecksSynthesisSummary
  decide +kernel

private def selectedConstantValues (mask : ℕ) : Operations Fp → List Fp
  | [] => []
  | .region _ body :: ops =>
    (if mask.testBit 0 then V1.regionConstantValues body else []) ++
      selectedConstantValues (mask >>> 1) ops
  | _ :: ops => selectedConstantValues (mask >>> 1) ops

private theorem selectedConstantValues_sublist (mask : ℕ) (ops : Operations Fp) :
    (selectedConstantValues mask ops).Sublist (replayConstantValues ops) := by
  induction ops generalizing mask with
  | nil => exact List.Sublist.refl _
  | cons op ops ih =>
    cases op with
    | region name body =>
      simp only [selectedConstantValues, replayConstantValues]
      cases mask.testBit 0
      · exact (List.nil_sublist _).append (ih _)
      · exact (List.Sublist.refl _).append (ih _)
    | loadTable table values => exact ih _
    | constrainInstance cell column row => exact ih _

/-- Select only regions containing deferred constants. The checked global count
below proves that this selection did not drop any constants. -/
private def constantSelection : ℕ :=
  20658082279236955358409845964370254452087610819041825255281549367782363660172618652299489862287944812797719443859353001984

private def constantValuesNat : List ℕ := actionReducedConstantCopyEntries.map (·.1)

private theorem selectedConstantValues_split (n mask : ℕ) (ops : Operations Fp) :
    selectedConstantValues mask ops = selectedConstantValues mask (ops.take n) ++
      selectedConstantValues (mask >>> n) (ops.drop n) := by
  induction n generalizing mask ops with
  | zero => rfl
  | succ n ih =>
    cases ops with
    | nil => rfl
    | cons op ops =>
      have h := ih (mask >>> 1) ops
      rw [← Nat.shiftRight_add, Nat.add_comm] at h
      cases op <;> simp only [List.take_succ_cons, List.drop_succ_cons, selectedConstantValues,
        h, List.append_assoc]

private theorem selectedConstantValues_zero (ops : Operations Fp) :
    selectedConstantValues 0 ops = [] := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simpa [selectedConstantValues] using ih

/-- Check consecutive source slices against consecutive pieces of the value witness. -/
private def Checked : List (ℕ × ℕ) → ℕ → Operations Fp → List ℕ → Prop
  | [], mask, _, values => mask = 0 ∧ values = []
  | (n, k) :: slices, mask, ops, values =>
    (selectedConstantValues mask (ops.take n)).map ZMod.val = values.take k ∧
      Checked slices (mask >>> n) (ops.drop n) (values.drop k)

private theorem Checked.eq {slices mask ops values} (h : Checked slices mask ops values) :
    (selectedConstantValues mask ops).map ZMod.val = values := by
  induction slices generalizing mask ops values with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    rw [selectedConstantValues_zero, List.map_nil]
  | cons slice slices ih =>
    obtain ⟨head, tail⟩ := h
    rw [selectedConstantValues_split slice.1, List.map_append, head, ih tail,
      List.take_append_drop]

private def shortBody : RegionOperations Fp :=
  (WindowProjectionRunningSum.shortReplay orchardBases.valueCommitV.toData
    actionConfig.eccConfig.mulFixedShort 0 (.of 264 0 (actionConfig.advices 9))).operations 266

private def baseBody : RegionOperations Fp :=
  (WindowProjectionRunningSum.baseReplay orchardBases.nullifierK.toData
    actionConfig.eccConfig.mulFixedBaseField 0 (.of 274 0 actionConfig.addChipConfig.c)).operations 275

-- Let the kernel check reflexivity directly, without traversing the operation spine twice.
open Lean Meta Elab Tactic in
local elab "check_source_slice" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

set_option maxRecDepth 100000 in
private theorem shortSource_eq :
    (actionReducedOperations.drop 269).take 1 =
      [.region "Short fixed-base mul (incomplete addition)" shortBody] := by
  check_source_slice

set_option maxRecDepth 100000 in
private theorem baseSource_eq :
    (actionReducedOperations.drop 280).take 1 =
      [.region "Base-field elem fixed-base mul (incomplete addition)" baseBody] := by
  check_source_slice

private theorem regionConstantValues_eq_constSites (body : RegionOperations Fp) :
    V1.regionConstantValues body = (constSites body).map Prod.snd := by
  induction body with
  | nil => rfl
  | cons op body ih =>
    cases op <;> simp only [V1.regionConstantValues, constSites, List.map_cons, ih]

private theorem shortBody_constants : V1.regionConstantValues shortBody = [0] := by
  rw [regionConstantValues_eq_constSites, shortBody, WindowProjectionRunningSum.shortReplay_constSites]
  rfl

private theorem baseBody_constants : V1.regionConstantValues baseBody = [0] := by
  rw [regionConstantValues_eq_constSites, baseBody, WindowProjectionRunningSum.baseReplay_constSites]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 250000 in
private theorem selectedConstantValues_eq :
    (selectedConstantValues constantSelection actionReducedOperations).map ZMod.val =
      constantValuesNat := by
  apply Checked.eq (slices := [(269, 128), (1, 1), (10, 3), (1, 1), (135, 49)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [shortSource_eq, selectedConstantValues, shortBody_constants]
    decide +kernel
  · decide +kernel
  · simp only [List.drop_drop, Nat.reduceAdd]
    rw [baseSource_eq, selectedConstantValues, baseBody_constants]
    decide +kernel
  all_goals decide +kernel

private theorem constantValues_eq :
    (V1.constantValues actionOperations).map ZMod.val = constantValuesNat := by
  have hsub := selectedConstantValues_sublist constantSelection actionReducedOperations
  have hlen := congrArg List.length selectedConstantValues_eq
  simp only [List.length_map] at hlen
  have hwitness : constantValuesNat.length = 182 := by decide +kernel
  have hcompiler := constantValues_length
  rw [constantValues_eq_replay, actionOperations_eq_reduced] at hcompiler ⊢
  rw [← hsub.eq_of_length (hlen.trans (hwitness.trans hcompiler.symm))]
  exact selectedConstantValues_eq

/-- Deferred constants in compiler order, interpreted in the scalar field. -/
def actionReducedConstantAssignments : List (Fp × ℕ × ℕ) :=
  actionReducedConstantCopyEntries.map fun entry => (↑entry.1, entry.2)

private theorem list_prod_ext {α β : Type} {xs ys : List (α × β)}
    (hfst : xs.map Prod.fst = ys.map Prod.fst) (hsnd : xs.map Prod.snd = ys.map Prod.snd) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hfst
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hfst hsnd
      exact congrArg₂ List.cons (Prod.ext hfst.1 hsnd.1) (ih hfst.2 hsnd.2)

set_option maxRecDepth 10000 in
theorem actionConstantCopyEntries_eq_reduced :
    Layout.constantCopyEntries (TopLevelCompilation.constraintSystem actionFormalCircuit)
      (TopLevelCompilation.operations actionFormalCircuit) = actionReducedConstantCopyEntries := by
  have hlen := congrArg List.length actionConstantCopyEntries_positions
  simp only [Layout.constantCopyEntries, List.length_map] at hlen
  have hcount : actionReducedConstantCopyEntries.length = 182 := by decide +kernel
  apply list_prod_ext _ actionConstantCopyEntries_positions
  rw [Layout.constantCopyEntries, List.map_map]
  let cols := (TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index)
  change (V1.constantAssignments actionOperations cols).length = _ at hlen
  calc
    _ = ((V1.constantAssignments actionOperations cols).map Prod.fst).map ZMod.val := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨value, column, row⟩ _
      rfl
    _ = _ := by
      rw [V1.constantAssignments_map_fst _ _ (by rw [constantValues_length, hlen, hcount])]
      exact constantValues_eq

set_option maxRecDepth 10000 in
theorem actionConstantAssignments_eq_reduced :
    V1.constantAssignments (TopLevelCompilation.operations actionFormalCircuit)
      ((TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index)) =
      actionReducedConstantAssignments := by
  rw [actionReducedConstantAssignments, ← actionConstantCopyEntries_eq_reduced,
    Layout.constantCopyEntries, List.map_map]
  let assignments := V1.constantAssignments (TopLevelCompilation.operations actionFormalCircuit)
    ((TopLevelCompilation.constraintSystem actionFormalCircuit).constants.map (·.index))
  change assignments = List.map _ assignments
  generalize assignments = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨value, column, row⟩ := x
    change (value, column, row) :: xs = ((↑(ZMod.val value), column, row) : Fp × ℕ × ℕ) :: _
    rw [ZMod.natCast_zmod_val, ← ih]

end Zcash.Snark.Keygen
