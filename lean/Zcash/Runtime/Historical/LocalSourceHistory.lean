module

public import Zcash.Runtime.Historical.WorkerCompletionHistorySource
public import Zcash.Validation.Historical.LocalTreesProofs
import all Zcash.Runtime.Historical.WorkerCompletionHistorySource

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical
open Zcash.Validation.Historical.CheckedHistory (PoolRoots candidateLeafForRoots nextPlan)
open Zcash.Validation.Historical.HistoryStaged (Phase PlanGeometry)
open Zcash.Commitments.History
open Zcash.Primitives.Blake2b256 (hash)
open WorkerCompletion (AppendSource RetainedHistory WindowSource sourceWindows)

/-- The selected history transition from the actual parent's source cache.
`completion` supplies the semantic post-pool roots, not an accepted result
or a successful operation. Resets still authenticate the old cache before
using an empty append base in the new epoch. -/
structure HistorySource (prepared : Prepared) (completion : Completion) (after : State) : Prop where
  windows : WindowSource prepared
  stored : completion.history = after.history
  transition : ∃ blocks leaves front,
    RetainedHistory hash prepared blocks (sourceWindows prepared).retained leaves front ∧
    match (sourceWindows prepared).next with
    | none => after.history = none
    | some window =>
      if window.start = prepared.before.height + 1 then
        AppendSource hash prepared completion window Frontier.empty [] after
      else SourceFrontier hash window.epoch leaves front ∧
        AppendSource hash prepared completion window front leaves after

/-- Derive the local tree producer's history slot on the same completion's
named pool roots. Both interpreter calls follow from the independent cache,
leaf, append and bagging relations, including cache authentication at reset. -/
theorem HistorySource.localTree {prepared : Prepared} {completion : Completion} {after : State}
    (source : HistorySource prepared completion after) :
    LocalTrees.HistorySource prepared (PoolRoots.ofCompletion completion) completion.history := by
  obtain ⟨_, leaves, front, parent, edge⟩ := source.transition
  obtain ⟨old, planned, imported⟩ := parent.planned
  let windows := sourceWindows prepared
  have advanced : ∃ candidate,
      candidateLeafForRoots prepared (PoolRoots.ofCompletion completion) windows.next = .ok candidate ∧
      Plan.eval hash (nextPlan (prepared.before.height + 1) front candidate) = .ok after.history := by
    change (match windows.next with | none => _ | some _ => _) at edge
    cases picked : windows.next with
    | none =>
      rw [picked] at edge
      exact ⟨none, rfl, by rw [edge]; rfl⟩
    | some window =>
      rw [picked] at edge
      by_cases reset : window.start = prepared.before.height + 1
      · have first : AppendSource hash prepared completion window Frontier.empty [] after :=
          by simpa only [reset, ↓reduceIte] using edge
        exact first.planned (SourceFrontier.empty hash window.epoch) (by simp [reset])
      · have later : SourceFrontier hash window.epoch leaves front ∧
            AppendSource hash prepared completion window front leaves after :=
          by simpa only [reset, ↓reduceIte] using edge
        exact later.2.planned later.1 (by simp [reset])
  obtain ⟨candidate, made, appended⟩ := advanced
  exact ⟨windows, old, candidate, front, source.windows.checked, planned, imported, made,
    source.stored.symm ▸ appended⟩

private theorem geometryWeaken {phase n m} {plan : Plan α}
    (source : PlanGeometry hash phase n plan) (more : n ≤ m) :
    PlanGeometry hash phase m plan := by
  induction source generalizing m with
  | done => exact .done
  | fail => exact .fail
  | @hash remaining _ _ shape _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .hash shape (ih (Nat.le_of_succ_le_succ more))

private theorem geometryBind {phase n m} {plan : Plan α} {next : α → Plan β}
    (source : PlanGeometry hash phase n plan)
    (tail : ∀ a, Plan.eval hash plan = .ok a → PlanGeometry hash phase m (next a)) :
    PlanGeometry hash phase (n + m) (plan >>= next) := by
  induction source with
  | done => exact geometryWeaken (tail _ rfl) (by omega)
  | fail => exact .fail
  | @hash remaining call resume shape _ ih =>
    rw [show remaining + 1 + m = remaining + m + 1 by omega]
    exact .hash shape (ih fun a ran => tail a ran)

private theorem pureGeometry {phase} (value : Except Zcash.Commitments.History.Error α) :
    PlanGeometry hash phase 0 (Plan.ofExcept value) := by
  cases value with
  | ok => exact .done
  | error => exact .fail

private theorem nodeWidth {epoch : Epoch} {node : Node} {bytes : ByteArray}
    (encoded : Plan.eval hash (nodeBytesPlan epoch node) = .ok bytes) :
    epoch.format.nodeMinBytes ≤ bytes.size ∧ bytes.size ≤ epoch.format.nodeMaxBytes := by
  cases checked : encodeNode epoch.format node with
  | error => simp [nodeBytesPlan, checked, Except.mapError] at encoded
  | ok actual =>
    have eq : actual = bytes := by
      simpa [nodeBytesPlan, checked, Except.mapError] using encoded
    obtain ⟨fits, rfl⟩ := encodeNode_eq_ok_iff.mp (eq ▸ checked)
    exact sourceBytes_width fits

private theorem parentGeometry {phase : Phase} {epoch : Epoch} {role : HashRole}
    {start leaves : Nat} {left right : Node}
    (nonempty : 0 < leaves) (range : start + leaves < 2 ^ 32)
    (pair : role ≠ .root) (allowed : ¬ (phase = .parent ∧ role = .carry)) :
    PlanGeometry hash phase 1 (parentPlan epoch role start leaves left right) := by
  unfold parentPlan
  change PlanGeometry hash phase 1 ((nodeBytesPlan epoch left).bind fun l =>
    (nodeBytesPlan epoch right).bind fun r =>
      (Plan.request ⟨epoch, role, start, leaves, l ++ r⟩).bind _)
  refine geometryBind (m := 1) (pureGeometry _) fun l lOk =>
    geometryBind (m := 1) (pureGeometry _) fun r rOk => .hash ?_ .done
  obtain ⟨lmin, lmax⟩ := nodeWidth lOk
  obtain ⟨rmin, rmax⟩ := nodeWidth rOk
  refine ⟨nonempty, range, ?_, ?_, allowed⟩
  all_goals simp only [pair, ↓reduceIte, ByteArray.size_append]; omega

private theorem bagGeometry {phase : Phase} {epoch : Epoch} {peaks : List Peak} (start : Nat)
    (range : ∀ peak ∈ peaks, start ≤ peak.layout.start ∧ peak.layout.start + peak.layout.leaves < 2 ^ 32)
    (acc : Node) : PlanGeometry hash phase peaks.length (bagPlan epoch start acc peaks) := by
  induction peaks generalizing acc with
  | nil => exact .done
  | cons peak rest ih =>
    obtain ⟨first, last⟩ := range peak (List.mem_cons_self ..)
    have width : 0 < peak.layout.leaves := Nat.two_pow_pos _
    have head := parentGeometry (phase := phase) (epoch := epoch) (role := .bag)
      (start := start) (leaves := peak.layout.start + peak.layout.leaves - start)
      (left := acc) (right := peak.node) (by omega) (by omega) (by decide) (by simp)
    have next := geometryBind (m := rest.length) head fun node _ =>
      ih (fun p member => range p (List.mem_cons_of_mem _ member)) node
    simpa only [bagPlan, List.length_cons, Nat.add_comm] using next

private theorem layoutBounds {start pos layouts leaves count}
    (layout : ExactLayout start pos layouts leaves count) :
    start ≤ leaves ∧ ∀ p ∈ layouts, start ≤ p.start ∧ p.start + p.leaves ≤ leaves := by
  induction layout with
  | nil => simp
  | @cons start level pos rest leaves count _ ih =>
    have more : start ≤ start + 2 ^ level := Nat.le_add_right _ _
    refine ⟨more.trans ih.1, ?_⟩
    intro p member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨Nat.le_refl _, ih.1⟩
    · obtain ⟨lower, upper⟩ := ih.2 p later
      exact ⟨more.trans lower, upper⟩

private theorem cacheLeavesBound {leaves : Nat} (capacity : cacheCapacity leaves = true) :
    leaves < 2 ^ 32 := by
  have := persistentNodes_ge_leaves leaves
  simp only [cacheCapacity, decide_eq_true_eq] at capacity
  omega

private theorem rootGeometry {phase : Phase} {epoch : Epoch} {leaves : List Node} {frontier : Frontier}
    (source : SourceFrontier hash epoch leaves frontier)
    (capacity : cacheCapacity frontier.leafCount = true) :
    PlanGeometry hash phase frontier.peaks.length (rootPlan epoch frontier) := by
  cases peaks : frontier.peaks with
  | nil => rw [rootPlan, peaks]; exact .fail
  | cons first rest =>
    have exactLayout := peakLayout_exact frontier.leafCount
    rw [← source.geometry.1, peaks, List.map_cons] at exactLayout
    have start := exactLayout.first_start
    have fit := (layoutBounds exactLayout).2
    have cap := cacheLeavesBound capacity
    have width : 0 < first.layout.leaves := Nat.two_pow_pos _
    have endFirst := (fit first.layout (List.mem_cons_self ..)).2
    have body := bagGeometry (phase := phase) (epoch := epoch) (peaks := rest) first.layout.start
      (fun p member => by
        have h := fit p.layout (List.mem_cons_of_mem _ (List.mem_map_of_mem member))
        exact ⟨by omega, by omega⟩) first.node
    rw [rootPlan, peaks, List.length_cons]
    refine geometryBind (m := 1) body fun node _ =>
      geometryBind (m := 1) (pureGeometry _) fun bytes encoded => .hash ?_ .done
    obtain ⟨min, max⟩ := nodeWidth encoded
    refine ⟨?_, by simpa only [Nat.zero_add] using cap,
      by simpa using min, by simpa using max, by simp⟩
    exact width.trans_le ((Nat.le_add_left _ _).trans endFirst)

private theorem carryFinishGeometry {epoch : Epoch} {start level count n : Nat}
    {right : Node} {older : List Peak} :
    PlanGeometry hash .next n (carryPlan.finish epoch start level count right older) := by
  unfold carryPlan.finish
  split
  · exact .done
  · exact .fail

private theorem carryGeometry {epoch lower prior count older}
    (source : SourcePeaks hash epoch lower prior count older)
    (range : prior.length + 2 ^ lower < 2 ^ 32) (right : Node) (written : Nat) :
    PlanGeometry hash .next older.length (carryPlan epoch prior.length lower written right older) := by
  induction source generalizing right written with
  | nil => exact carryFinishGeometry
  | @cons lower level newer left prior count older _ tree _ ih =>
    by_cases same : level = lower
    · subst level
      have span : prior.length + 2 ^ (lower + 1) < 2 ^ 32 := by
        simpa [List.length_append, tree.length, Nat.pow_succ, Nat.mul_two, Nat.add_assoc] using range
      have head := parentGeometry (phase := .next) (epoch := epoch) (role := .carry)
        (start := prior.length) (leaves := 2 ^ (lower + 1)) (left := left) (right := right)
        (Nat.two_pow_pos _) span (by decide) (by simp)
      have next := geometryBind (m := older.length) head fun parent _ => ih span parent (written + 1)
      simpa only [carryPlan, ↓reduceIte, List.length_cons, Nat.add_comm] using next
    · simp only [carryPlan, same, ↓reduceIte]
      exact carryFinishGeometry

private theorem appendGeometry {epoch : Epoch} {leaves : List Node} {frontier : Frontier} {leaf : Node}
    (source : SourceFrontier hash epoch leaves frontier)
    (capacity : cacheCapacity (frontier.leafCount + 1) = true) :
    PlanGeometry hash .next frontier.peaks.length (appendPlan epoch frontier leaf) := by
  have range := cacheLeavesBound capacity
  have carry := carryGeometry source.peaks (by simpa only [← source.leafCount, Nat.pow_zero] using range)
    leaf (frontier.nodeCount + 1)
  have tail := geometryBind (m := 0)
    (next := fun (pair : Nat × List Peak) =>
      pure (⟨frontier.leafCount + 1, pair.1, pair.2.reverse⟩ : Frontier)) carry
    (fun _ _ => PlanGeometry.done)
  rw [← source.leafCount] at tail
  simpa only [appendPlan, capacity, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.length_reverse, Nat.add_zero] using tail

private theorem emptyCapacity : cacheCapacity Frontier.empty.leafCount = true := by
  simp [Frontier.empty, cacheCapacity, persistentNodes, occupiedCount]

private theorem retainedCapacity {prepared blocks window leaves front}
    (source : RetainedHistory hash prepared blocks window leaves front) :
    cacheCapacity front.leafCount = true := by
  cases source with
  | empty => exact emptyCapacity
  | active _ _ _ _ cache _ => rw [cache.leaves]; exact cache.capacity

private theorem retainedGeometry {prepared blocks window leaves front old}
    (source : RetainedHistory hash prepared blocks window leaves front)
    (planned : CheckedHistory.retainedPlan prepared.before window = .ok old) :
    PlanGeometry hash .parent 64 old := by
  have capacity := retainedCapacity source
  cases source with
  | empty absent =>
    have same : Plan.done Frontier.empty = old := by
      simpa [CheckedHistory.retainedPlan, absent, pure] using planned
    rw [← same]
    exact .done
  | @active window ys frontier history present _ tree _ cache _ =>
    have same : importPlan window.epoch window.start prepared.before.height history = old := by
      simpa [CheckedHistory.retainedPlan, present] using planned
    have rootFit := geometryWeaken (rootGeometry (phase := .parent) tree capacity)
      ((tree.peakSpace capacity).trans (by decide : 32 ≤ 64))
    rw [← same]
    simp only [importPlan, cache.importPeaks, bind, Plan.ofExcept, Plan.bind]
    refine geometryBind (m := 0) rootFit fun root _ => ?_
    split
    · exact .done
    · exact .fail

private theorem nextGeometry {prepared completion window base leaves after retained candidate}
    (source : AppendSource hash prepared completion window base leaves after)
    (ancestry : SourceFrontier hash window.epoch leaves base)
    (baseCapacity : cacheCapacity base.leafCount = true)
    (baseEq : (if window.start = prepared.before.height + 1 then Frontier.empty else retained) = base)
    (made : candidateLeafForRoots prepared (PoolRoots.ofCompletion completion) (some window) = .ok candidate) :
    PlanGeometry hash .next 64 (nextPlan (prepared.before.height + 1) retained candidate) := by
  obtain ⟨leaf, leafSource, count, capacity, _, _, _⟩ := source.leaf
  have leafMade : makeLeaf window.epoch.format
      (CheckedHistory.leafFields window.epoch.format (prepared.before.height + 1) prepared.block
        (CheckedHistory.sourceCounts CheckedHistory.projectedActivity prepared.block.transactions)
        (PoolRoots.ofCompletion completion)) = .ok leaf :=
    makeLeaf_eq_ok_iff.mpr leafSource
  have pick : some (window, leaf) = candidate := by
    simpa [candidateLeafForRoots, count, CheckedHistory.countActivities_eq_sourceCounts,
      leafMade, require, bind, Except.bind, Except.mapError, pure, Except.pure] using made
  rw [← pick]
  change PlanGeometry hash .next 64 ((appendPlan window.epoch
    (if window.start = prepared.before.height + 1 then Frontier.empty else retained) leaf).bind _)
  rw [baseEq]
  refine geometryBind (n := 32) (m := 32)
    (geometryWeaken (appendGeometry ancestry capacity) (ancestry.peakSpace baseCapacity)) ?_
  intro advanced evaluated
  have tree := appendPlan_sound ancestry evaluated
  have nextCapacity : cacheCapacity advanced.leafCount = true := by
    simpa only [tree.leafCount, List.length_append, List.length_singleton, ancestry.leafCount] using capacity
  refine geometryBind (m := 0)
    (geometryWeaken (rootGeometry (phase := .next) tree nextCapacity) (tree.peakSpace nextCapacity))
    fun root _ => ?_
  exact geometryBind (m := 0) (pureGeometry _) (fun _ _ => PlanGeometry.done)

open Zcash.Primitives.Historical (Receipt) in
/-- Derive the existing staged worker history source without an accepted
output, a prior call transcript, or an extra capacity witness. The retained
phase has at most 32 peak hashes; at the next phase both carry and root
construction fit within their own 32-peak bounds. Canonical encoding and
epoch-relative coordinate bounds supply the guarded call shapes. -/
theorem HistorySource.worker {completion : Completion} {after : State}
    {scope : MixedBlockValidation.Prepared} (source : HistorySource scope.prepared completion after)
    (header : MixedBlockValidation.HeaderChecked) (rows : List Receipt)
    (rules : SourceCompletionRules scope.prepared completion after)
    (combined : ∀ h, header.combined = some h → completion.blockCommitment = some h) :
    WorkerCompletion.HistorySource hash scope ⟨header, rows, completion, after⟩ := by
  obtain ⟨windows, old, candidate, retained, selected, oldOk, oldEval, made, _⟩ := source.localTree
  have chosen : windows = sourceWindows scope.prepared := Except.ok.inj
    (selected.symm.trans source.windows.checked)
  subst windows
  obtain ⟨_, leaves, front, parent, edge⟩ := source.transition
  obtain ⟨prior, priorOk, priorEval⟩ := parent.planned
  have sameOld : prior = old := Except.ok.inj (priorOk.symm.trans oldOk)
  subst prior
  have sameFront : front = retained := Except.ok.inj (priorEval.symm.trans oldEval)
  subst retained
  let p := scope.prepared
  let windows := sourceWindows p
  have nextFit : PlanGeometry hash .next 64 (nextPlan (p.before.height + 1) front candidate) := by
    change (match windows.next with | none => _ | some _ => _) at edge
    change candidateLeafForRoots p (PoolRoots.ofCompletion completion) windows.next = .ok candidate at made
    cases picked : windows.next with
    | none =>
      rw [picked] at made
      have absent : none = candidate := Except.ok.inj made
      rw [← absent]
      exact .done
    | some window =>
      rw [picked] at edge made
      by_cases reset : window.start = scope.prepared.before.height + 1
      · have first : AppendSource hash scope.prepared completion window Frontier.empty [] after := by
          simpa only [reset, ↓reduceIte] using edge
        exact nextGeometry first (SourceFrontier.empty hash window.epoch) emptyCapacity
          (by simp only [p, reset, ↓reduceIte]) made
      · have later : SourceFrontier hash window.epoch leaves front ∧
            AppendSource hash scope.prepared completion window front leaves after := by
          simpa only [reset, ↓reduceIte] using edge
        exact nextGeometry later.2 later.1 (retainedCapacity parent)
          (by simp only [p, reset, ↓reduceIte]) made
  let step (retained : Frontier) : Plan (Except CheckedHistory.Error State) :=
    (nextPlan (p.before.height + 1) retained candidate).bind
      (fun built => .done (CheckedHistory.install p completion built))
  let planned := old.bind (fun retained => .done (step retained))
  have agree : header.combined.all (fun expected => completion.blockCommitment == some expected) = true := by
    cases picked : header.combined with
    | none => rfl
    | some h => simpa only [Option.all_some, beq_iff_eq] using combined h picked
  have commitment := rules.2.2.2.1.checked
  have completed := rules.2.2.2.2.1.checked source.stored
  have planEq : CheckedHistory.planCompleted p windows completion header.combined = .ok planned := by
    simp [CheckedHistory.planCompleted, p, windows, agree, commitment, completed, oldOk,
      CheckedHistory.candidateLeaf, made, require, bind, Except.bind, Except.mapError, pure, Except.pure, planned, step]
  have nextEq : Plan.eval hash planned = .ok (step front) := by
    change Plan.eval hash (old >>= fun retained => .done (step retained)) = _
    rw [Plan.eval_bind, priorEval]
    rfl
  refine ⟨source.windows, rules, source.stored, combined, source.transition, ?_, ?_⟩
  · intro plan supplied
    have same : planned = plan := Except.ok.inj (planEq.symm.trans supplied)
    rw [← same]
    exact geometryBind (m := 0) (retainedGeometry parent oldOk) (fun _ _ => PlanGeometry.done)
  · intro plan next supplied evaluated
    have same : planned = plan := Except.ok.inj (planEq.symm.trans supplied)
    have exactNext : step front = next := Except.ok.inj (nextEq.symm.trans (same.symm ▸ evaluated))
    rw [← exactNext]
    exact geometryBind (m := 0) nextFit (fun _ _ => PlanGeometry.done)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
