module

import all Zcash.Validation.Historical.HistoryExec
public import Zcash.Runtime.NU8HistoricalFinishHistory
public import Zcash.Runtime.NU8HistoricalFinishInstallation
public import Zcash.Validation.Historical.HistoryChainProofs

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalFinish

open Zcash.Validation.Historical Zcash.Validation.Historical.CheckedHistory
open Zcash.Commitments.History Zcash.Primitives.Blake2b256
open Zcash.Types

private theorem evalBind (hash : Interpretation) (plan : Plan α) (next : α → Plan β) :
    Plan.eval hash (Plan.bind plan next) =
      Except.bind (Plan.eval hash plan) (fun a => Plan.eval hash (next a)) :=
  Plan.eval_bind hash plan next

/-- The selected next window must agree with the historical deployment's
required/branch/reset policy. Both windows come from the source selector. -/
def sourceWindows (p : Prepared) : Selection :=
  ⟨sourceWindowAt p.before.profile.consensus p.before.height,
    sourceWindowAt p.before.profile.consensus (p.before.height + 1)⟩

structure WindowSource (p : Prepared) : Prop where
  selected : Zcash.Upgrades.Historical.selectAt p.before.profile.consensus
    ⟨⟨p.before.height⟩, p.before.height + 1⟩ = .selected p.effective
  required : p.effective.history.required = (sourceWindows p).next.isSome
  roles : match (sourceWindows p).next with
    | none => (sourceWindows p).retained = none
    | some w => w.epoch.branch.toNat = p.effective.history.branch ∧
        (p.effective.history.reset = true ↔ w.start = p.before.height + 1) ∧
        (w.start ≠ p.before.height + 1 → (sourceWindows p).retained = some w)

private theorem WindowSource.checked {p} (source : WindowSource p) :
    selectWindows p = .ok (sourceWindows p) := by
  have agree : windowsAgree p (sourceWindows p) = true := by
    change (_ == _ && _) = true
    rw [source.required, beq_self_eq_true, Bool.true_and]
    have roles := source.roles
    cases picked : (sourceWindows p).next with
    | none => rw [picked] at roles; rw [roles]; rfl
    | some w =>
      rw [picked] at roles
      obtain ⟨branch, reset, append⟩ := roles
      by_cases first : w.start = p.before.height + 1
      · have go := reset.mpr first
        simp only [branch, first, go, beq_self_eq_true, Bool.true_and, Bool.true_or]
      · have go : p.effective.history.reset = false := Bool.eq_false_iff.mpr (fun active => first (reset.mp active))
        have different : (w.start == p.before.height + 1) = false :=
          Bool.eq_false_iff.mpr (fun e => first (eq_of_beq e))
        simp only [branch, go, append first, beq_self_eq_true, Bool.true_and, decide_true,
          Bool.or_true, different]
  have same : (⟨windowAt p.before.profile.consensus p.before.height,
      windowAt p.before.profile.consensus (p.before.height + 1)⟩ : Selection) = sourceWindows p := by
    simp [windowAt_eq_source, sourceWindows]
  simp [selectWindows, source.selected, same, agree, require, bind, Except.bind, pure, Except.pure]

private theorem SourceBag.unique {hash epoch input peaks a b}
    (first : SourceBag hash epoch input peaks a) (second : SourceBag hash epoch input peaks b) : a = b := by
  induction first with
  | nil => cases second; rfl
  | cons _ ih => cases second with | cons tail => exact ih tail

private theorem sourceRoot_exact {hash epoch frontier root}
    (source : SourceRoot hash epoch frontier root)
    (fits : ∀ first rest, frontier.peaks = first :: rest → BagFits hash epoch first.node rest) :
    Plan.eval hash (rootPlan epoch frontier) = .ok root := by
  obtain ⟨first, rest, node, peaks, bag, rfl⟩ := source
  obtain ⟨root, ran, first', rest', node', peaks', bag', rfl⟩ := rootPlan_complete peaks (fits first rest peaks)
  obtain ⟨rfl, rfl⟩ := List.cons.inj (peaks.symm.trans peaks')
  rw [SourceBag.unique bag bag']
  exact ran

/-- An empty window uses no cache. An active retained window authenticates
its exact bytes against its chronological source leaves and root. -/
inductive RetainedHistory (p : Prepared) (blocks : List AcceptedOccurrence) :
    Option Window → List Node → Frontier → Prop where
  | empty : p.before.history = none → RetainedHistory p blocks none [] Frontier.empty
  | active {w leaves frontier history} : p.before.history = some history →
      EpochLeaves w.epoch.format (blocks.drop (w.start - 1)) leaves →
      SourceFrontier Model.hash w.epoch leaves frontier →
      SourceRoot Model.hash w.epoch frontier history.root →
      SourceCache w.epoch w.start p.before.height history frontier →
      (∀ first rest, frontier.peaks = first :: rest → BagFits Model.hash w.epoch first.node rest) →
      RetainedHistory p blocks (some w) leaves frontier

/-- Interpret the cache of the actual chronological parent without assuming
success of its import. Geometry covers bagging the retained source peaks. -/
theorem RetainedHistory.ofHistoryOf {p : Prepared} {blocks}
    (parent : HistoryOf Model.hash blocks p.before)
    (fits : ∀ w leaves frontier, (sourceWindows p).retained = some w →
      SourceFrontier Model.hash w.epoch leaves frontier →
      ∀ first rest, frontier.peaks = first :: rest → BagFits Model.hash w.epoch first.node rest) :
    ∃ leaves frontier, RetainedHistory p blocks (sourceWindows p).retained leaves frontier := by
  obtain ⟨_, _, parent⟩ := parent
  change (match (sourceWindows p).retained with | none => _ | some _ => _) at parent
  cases picked : (sourceWindows p).retained with
  | none => exact ⟨[], Frontier.empty, .empty (by simpa only [picked] using parent)⟩
  | some w =>
    rw [picked] at parent
    obtain ⟨history, leaves, present, segment, frontier, tree, root, cache⟩ := parent
    exact ⟨leaves, frontier, .active present segment tree root cache (fits w leaves frontier picked tree)⟩

private theorem RetainedHistory.planned {p blocks w leaves frontier}
    (source : RetainedHistory p blocks w leaves frontier) :
    ∃ program, retainedPlan p.before w = .ok program ∧ Plan.eval Model.hash program = .ok frontier := by
  cases source with
  | empty absent => exact ⟨.done Frontier.empty, by simp [retainedPlan, absent]; rfl, rfl⟩
  | @active w ys fr history present _ _ root cache fits =>
    refine ⟨importPlan w.epoch w.start p.before.height history, by simp [retainedPlan, present], ?_⟩
    exact importPlan_eq_ok_iff.mpr ⟨cache.importPeaks, sourceRoot_exact root fits⟩

/-- A new leaf uses installed pool roots and the exact source occurrence
counts. The source cache supplies exact native bytes and root at the next
height, rather than a successful evaluator result. -/
structure AppendSource (p : Prepared) (completion : Completion) (w : Window)
    (base : Frontier) (leaves : List Node) (after : State) : Prop where
  leaf : ∃ leaf,
    SourceLeaf w.epoch.format (sourceLeafFields w.epoch.format (p.before.height + 1) p.block
      (PoolRoots.ofCompletion completion)) leaf ∧
    cacheCapacity (p.before.height + 1 - w.start + 1) = true ∧
    cacheCapacity (base.leafCount + 1) = true ∧
    (∀ peak ∈ base.peaks, Node.Fits w.epoch.format peak.node) ∧
    AppendFits Model.hash w.epoch leaves leaf ∧
    (∀ extended, SourceFrontier Model.hash w.epoch (leaves ++ [leaf]) extended →
      ∃ history, after.history = some history ∧ SourceRoot Model.hash w.epoch extended history.root ∧
        SourceCache w.epoch w.start (p.before.height + 1) history extended ∧
        ∀ first rest, extended.peaks = first :: rest → BagFits Model.hash w.epoch first.node rest)

private theorem AppendSource.planned {p completion w base leaves after retained}
    (source : AppendSource p completion w base leaves after)
    (prior : SourceFrontier Model.hash w.epoch leaves base)
    (baseEq : (if w.start = p.before.height + 1 then Frontier.empty else retained) = base) :
    ∃ candidate, candidateLeaf p completion (some w) = .ok candidate ∧
      Plan.eval Model.hash (nextPlan (p.before.height + 1) retained candidate) = .ok after.history := by
  obtain ⟨leaf, fields, count, bound, oldFits, appendFits, result⟩ := source.leaf
  obtain ⟨ext, appended, tree⟩ := appendPlan_complete prior bound oldFits appendFits
  obtain ⟨history, same, root, cache, fits⟩ := result ext tree
  have made : makeLeaf w.epoch.format
      (leafFields w.epoch.format (p.before.height + 1) p.block
        (sourceCounts projectedActivity p.block.transactions) (PoolRoots.ofCompletion completion)) = .ok leaf :=
    makeLeaf_eq_ok_iff.mpr fields
  refine ⟨some (w, leaf), ?_, ?_⟩
  · simp [candidateLeaf, candidateLeafForRoots, count, countActivities_eq_sourceCounts,
      made, require, bind, Except.bind, Except.mapError, pure, Except.pure]
  · change Plan.eval Model.hash
      ((appendPlan w.epoch (if w.start = p.before.height + 1 then Frontier.empty else retained) leaf).bind
        (fun advanced => (rootPlan w.epoch advanced).bind (fun root =>
          (Plan.ofExcept (exportHistory w.epoch advanced root)).bind (fun h => .done (some h))))) = _
    rw [baseEq, evalBind, appended]
    change Plan.eval Model.hash ((rootPlan w.epoch ext).bind _) = _
    rw [evalBind, sourceRoot_exact root fits]
    change Plan.eval Model.hash ((Plan.ofExcept (exportHistory w.epoch ext history.root)).bind _) = _
    rw [evalBind, Plan.eval_ofExcept, cache.exportHistory, same]
    rfl

/-- Pure constructive history for one selected edge, including the independent
contextual admission/installation conditions. History geometry never grants a
provider the right to supply the installed cache or choose its epoch. -/
structure HistorySource (scope : MixedBlockValidation.Prepared) (result : MixedBlockValidation.Accepted) : Prop where
  windows : WindowSource scope.prepared
  completion : SourceCompletionRules scope.prepared result.completion result.after
  stored : result.completion.history = result.after.history
  combined : ∀ h, result.checked.combined = some h → result.completion.blockCommitment = some h
  transition : ∃ blocks leaves front,
    RetainedHistory scope.prepared blocks (sourceWindows scope.prepared).retained leaves front ∧
    match (sourceWindows scope.prepared).next with
    | none => result.after.history = none
    | some w =>
      if w.start = scope.prepared.before.height + 1 then
        AppendSource scope.prepared result.completion w Frontier.empty [] result.after
      else SourceFrontier Model.hash w.epoch leaves front ∧
        AppendSource scope.prepared result.completion w front leaves result.after
  parentGeometry : ∀ parent, CheckedHistory.planCompleted scope.prepared (sourceWindows scope.prepared)
      result.completion result.checked.combined = .ok parent →
    HistoryStaged.PlanGeometry Model.hash .parent HistoryStaged.maxRounds parent
  nextGeometry : ∀ parent next, CheckedHistory.planCompleted scope.prepared (sourceWindows scope.prepared)
      result.completion result.checked.combined = .ok parent →
    Plan.eval Model.hash parent = .ok next →
    HistoryStaged.PlanGeometry Model.hash .next HistoryStaged.maxRounds next

set_option maxHeartbeats 1000000 in
/-- Derive both successful plan evaluations and the exact installed poststate.
The last step lowers the independent completion effects to the real installer. -/
theorem HistorySource.plans {scope result} (source : HistorySource scope result) :
    ∃ windows parent next,
      selectWindows scope.prepared = .ok windows ∧
      planCompleted scope.prepared windows result.completion result.checked.combined = .ok parent ∧
      Plan.eval Model.hash parent = .ok next ∧
      Plan.eval Model.hash next = .ok (.ok result.after) ∧
      HistoryStaged.PlanGeometry Model.hash .parent HistoryStaged.maxRounds parent ∧
      HistoryStaged.PlanGeometry Model.hash .next HistoryStaged.maxRounds next := by
  obtain ⟨blocks, leaves, front, old, edge⟩ := source.transition
  obtain ⟨oldPlan, oldMade, oldRun⟩ := old.planned
  let p := scope.prepared
  let completion := result.completion
  let windows := sourceWindows p
  have choose : selectWindows p = .ok windows := source.windows.checked
  have agreement : result.checked.combined.all (fun expected => completion.blockCommitment == some expected) = true := by
    cases picked : result.checked.combined with
    | none => rfl
    | some h => simpa only [Option.all_some, beq_iff_eq] using source.combined h picked
  have commitment := source.completion.2.2.2.1.checked
  have shape := source.completion.2.2.2.2.1.checked source.stored
  have installed := source.completion.checked source.stored
  have advance : ∃ candidate, candidateLeaf p completion windows.next = .ok candidate ∧
      Plan.eval Model.hash (nextPlan (p.before.height + 1) front candidate) = .ok result.after.history := by
    change (match windows.next with | none => _ | some _ => _) at edge
    cases picked : windows.next with
    | none =>
      rw [picked] at edge
      exact ⟨none, by simp [candidateLeaf, candidateLeafForRoots, pure, Except.pure],
        by rw [edge]; rfl⟩
    | some w =>
      rw [picked] at edge
      change (if w.start = p.before.height + 1 then AppendSource p completion w Frontier.empty [] result.after
        else SourceFrontier Model.hash w.epoch leaves front ∧ AppendSource p completion w front leaves result.after) at edge
      by_cases first : w.start = p.before.height + 1
      · have start : AppendSource p completion w Frontier.empty [] result.after := by simpa only [first, ↓reduceIte] using edge
        exact start.planned (SourceFrontier.empty Model.hash w.epoch) (by simp [first])
      · obtain ⟨ancestry, append⟩ := (show SourceFrontier Model.hash w.epoch leaves front ∧
            AppendSource p completion w front leaves result.after by simpa only [first, ↓reduceIte] using edge)
        exact append.planned ancestry (by simp [first])
  obtain ⟨candidate, made, ran⟩ := advance
  let tail (retained : Frontier) : Plan (Except CheckedHistory.Error State) :=
    (nextPlan (p.before.height + 1) retained candidate).bind (fun history => .done (install p completion history))
  let next := tail front
  let parent := oldPlan.bind (fun retained => .done (tail retained))
  have planned : planCompleted p windows completion result.checked.combined = .ok parent := by
    simp [planCompleted, p, completion, windows, agreement, commitment, shape, oldMade, made,
      require, bind, Except.bind, Except.mapError, pure, Except.pure, parent, tail]
  have first : Plan.eval Model.hash parent = .ok next := by
    rw [show parent = oldPlan.bind (fun retained => .done (tail retained)) from rfl, evalBind, oldRun]
    rfl
  have installation : install p completion result.after.history = .ok result.after := by
    have same := source.stored
    change completion.history = result.after.history at same
    have unchanged : {completion with history := result.after.history} = completion := by rw [← same]
    have shape' : completedHistory p completion = .ok result.after.history := shape
    have installed' : acceptPrepared p completion = .ok result.after := installed
    unfold install
    rw [unchanged]
    simp [shape', same, installed', bind, Except.bind, Except.mapError]
  have last : Plan.eval Model.hash next = .ok (.ok result.after) := by
    change Plan.eval Model.hash ((nextPlan (p.before.height + 1) front candidate).bind _) = _
    rw [evalBind, ran]
    change Except.ok (install p completion result.after.history) = _
    rw [installation]
  exact ⟨windows, parent, next, choose, planned, first, last, source.parentGeometry parent planned,
    source.nextGeometry parent next planned first⟩

/-- Extend the chronological meaning for an actual reachable mixed-mode
parent, including the first leaf of a reset epoch. No legacy-native execution
history is needed. -/
theorem HistorySource.epochStep {scope result blocks} (source : HistorySource scope result)
    (raw : ByteArray) (prior : HistoryOf Model.hash blocks scope.prepared.before) :
    HistoryOf Model.hash (blocks ++
      [⟨raw, scope.prepared.block, scope.prepared.before.height + 1, PoolRoots.ofState result.after⟩]) result.after := by
  obtain ⟨_, _, _, choice, planned, first, last, _, _⟩ := source.plans
  exact planCompleted_epoch_step raw prior choice planned first last

end Zcash.Runtime.NU8Capacity.HistoricalFinish
