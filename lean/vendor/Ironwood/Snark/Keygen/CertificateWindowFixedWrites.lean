import Ironwood.Snark.Keygen.CertificateWindowProjectionRunningSum

namespace Zcash.Snark.Keygen

open Halo2 Layout Zcash.Circuits Zcash.Circuits.Ecc MulFixed
open WindowProjectionRunningSum

/-- Nine ordered fixed assignments per window, with the original
coefficient fields and the actual region start. -/
def windowFixedWrites (B : FixedBaseData) (cfg : MulFixed.Config) (start offset count : ℕ) :
    List (FixedAssignment Fp) :=
  (List.ofFn fun i : Fin count =>
    let p := B.params i.val
    let r := start + (offset + i.val)
    [((cfg.lagrangeCoeffs 0).index, r, p.lagrange0),
     ((cfg.lagrangeCoeffs 1).index, r, p.lagrange1),
     ((cfg.lagrangeCoeffs 2).index, r, p.lagrange2),
     ((cfg.lagrangeCoeffs 3).index, r, p.lagrange3),
     ((cfg.lagrangeCoeffs 4).index, r, p.lagrange4),
     ((cfg.lagrangeCoeffs 5).index, r, p.lagrange5),
     ((cfg.lagrangeCoeffs 6).index, r, p.lagrange6),
     ((cfg.lagrangeCoeffs 7).index, r, p.lagrange7),
     (cfg.fixedZ.index, r, p.z)]).flatten

private def writeAt (start : ℕ) (operation : RegionOperation Fp) : Option (FixedAssignment Fp) :=
  match operation with
  | .assignFixed column row value => some (column.index, start + row, value)
  | _ => none

private theorem noWrites {ops : RegionOperations Fp} (start : ℕ) (h : ops.HasNoFixedAssignments) :
    ops.filterMap (writeAt start) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨op,mem,hit⟩ := List.mem_filterMap.mp ha
  have none := List.forall_iff_forall_mem.mp h _ mem
  cases op <;> cases hit
  exact none

private theorem windowWrites (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : MulFixed.Config) (toggle : Gate Fp) (offset count : ℕ)
    (before after : RegionOperations Fp) (hbefore : before.HasNoFixedAssignments)
    (hafter : after.HasNoFixedAssignments) :
    regionAssignments starts [(index, before ++ (fixedConstantsLoop toggle B cfg offset count).operations index ++ after)] =
      windowFixedWrites B cfg (place starts index) offset count := by
  let start := place starts index
  have project (chunks : List (RegionOperations Fp)) :
      chunks.flatten.filterMap (writeAt start) = (chunks.map (List.filterMap (writeAt start))).flatten := by
    induction chunks with
    | nil => rfl
    | cons h t ih => simp only [List.flatten_cons, List.map_cons, List.filterMap_append, ih]
  simp only [regionAssignments, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine Eq.trans (b := (before ++ (fixedConstantsLoop toggle B cfg offset count).operations index ++
    after).filterMap (writeAt start)) ?_ ?_
  · apply congrArg (fun f => List.filterMap f
      (before ++ (fixedConstantsLoop toggle B cfg offset count).operations index ++ after))
    funext op
    cases op <;> rfl
  rw [List.filterMap_append, List.filterMap_append, noWrites start hbefore, noWrites start hafter,
    List.nil_append, List.append_nil]
  simp only [fixedConstantsLoop, RegionCircuit.forRange'_operations, Nat.mul_one, project, List.map_ofFn]
  rfl

private theorem runningSumWrites (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : MulFixed.Config) (tbl : ℕ → ℕ → Point Fp) (offset count : ℕ) (alpha : AssignedCell Fp) :
    regionAssignments starts [(index,
      ((DecomposeRunningSum.copyDecompose 3 count).call cfg.runningSumConfig offset ⟨alpha⟩).operations index ++
      ((fixedConstantsLoop (coordsGate cfg) B cfg offset count).operations index ++
        (windowChain cfg (processWindow B tbl cfg alpha) offset count).operations index))] =
      windowFixedWrites B cfg (place starts index) offset count := by
  rw [← List.append_assoc]
  apply windowWrites
  · apply FloorPlanner.RegionSynthesisSummary.HasNoFixedColumns.hasNoFixedAssignments
    rw [(DecomposeRunningSum.copyDecompose 3 count).call_synthesisSummary]
    exact DecomposeRunningSum.copyDecompose_synthesisSummary_hasNoFixedColumns 3 count _ offset ⟨alpha⟩ index
  · exact windowChain_hasNoFixedAssignments cfg _ offset count index
      (fun w row => processWindow_synthesisSummary_eq B tbl cfg alpha w row index)

theorem baseReplay_writes (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : BaseFieldElem.Config) (offset : ℕ) (alpha : AssignedCell Fp) :
    regionAssignments starts [(index, (baseReplay B cfg offset alpha).operations index)] =
      windowFixedWrites B cfg.superConfig (place starts index) offset 85 := by
  rw [← baseInnerRegion_eq_replay, BaseFieldElem.innerRegion_operations_eq, List.append_assoc, runningSumWrites]

theorem shortReplay_writes (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : Short.Config) (offset : ℕ) (alpha : AssignedCell Fp) :
    regionAssignments starts [(index, (shortReplay B cfg offset alpha).operations index)] =
      windowFixedWrites B cfg.superConfig (place starts index) offset 22 := by
  rw [← shortInnerRegion_eq_replay]
  simp only [Short.innerRegion, RegionCircuit.operations_bind, RegionCircuit.operations_pure,
    List.append_nil, runningSumWrites]

private theorem fromSummary (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : MulFixed.Config) (toggle : Gate Fp) (offset count : ℕ)
    (before after : RegionOperations Fp) {summary : FloorPlanner.RegionSynthesisSummary}
    (used : FloorPlanner.regionSynthesisSummary before = summary) (empty : summary.HasNoFixedColumns)
    (hafter : after.HasNoFixedAssignments) :
    regionAssignments starts [(index, before ++ (fixedConstantsLoop toggle B cfg offset count).operations index ++ after)] =
      windowFixedWrites B cfg (place starts index) offset count := by
  subst summary
  exact windowWrites starts index B cfg toggle offset count before after empty.hasNoFixedAssignments hafter

private theorem fullSourceWrites (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : FullWidth.Config) (offset : ℕ) (windows : Vector (Witgen.MOver Fp (AssignedCell Fp) (FExpr Fp)) 85) :
    regionAssignments starts [(index, (FullWidth.innerRegion B cfg offset windows).operations index)] =
      windowFixedWrites B cfg.superConfig (place starts index) offset 85 :=
  (congrArg (fun body => regionAssignments starts [(index, body)])
    (FullWidth.innerRegion_operations_eq B cfg offset windows index)).trans
    (fromSummary starts index B cfg.superConfig (FullWidth.fullWidthGate cfg) offset 85
    ((FullWidth.witnessScalarLoop cfg windows offset).operations index)
    ((windowChain cfg.superConfig (FullWidth.processWindowH B cfg windows) offset 85).operations index)
    (FullWidth.witnessScalarLoop_synthesisSummary_eq cfg windows offset index)
    (FullWidth.witnessScalarLoopSynthesisSummary_hasNoFixedColumns cfg offset)
    (windowChain_hasNoFixedAssignments cfg.superConfig (FullWidth.processWindowH B cfg windows)
      offset 85 index (fun w row => FullWidth.processWindowH_synthesisSummary_eq B cfg windows w row index)))

theorem fullReplay_writes (starts : List ℕ) (index : RegionIndex) (B : FixedBaseData)
    (cfg : FullWidth.Config) (offset : ℕ) (windows : Vector (Witgen.MOver Fp (AssignedCell Fp) (FExpr Fp)) 85) :
    regionAssignments starts [(index, (WindowProjection.innerRegionReplay B cfg offset windows).operations index)] =
      windowFixedWrites B cfg.superConfig (place starts index) offset 85 :=
  (congrArg (fun body => regionAssignments starts [(index, RegionCircuit.operations body index)])
    (WindowProjection.innerRegion_eq_replay B cfg offset windows).symm).trans
    (fullSourceWrites starts index B cfg offset windows)

end Zcash.Snark.Keygen
