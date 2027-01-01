module

public import Zcash.Experimental.NU8.Resources.History
public import Zcash.Experimental.NU8.Acceptance.HistoryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.HistoryRoute

open Zcash.Commitments.History
open Zcash.Experimental.NU8
open Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical.CheckedHistory (PoolRoots)
open Acceptance.History

abbrev hash := Model.hash

/-- Hash calls in the actual local parent and child plans. Header checking,
leaf materialization, cache reads and serialization are separate work. -/
def calls (s : Acceptance.State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : Nat :=
  match prepare s b rows roots with
  | .error _ => 0
  | .ok p =>
    HistoryCost.calls hash (parentPlan s p) +
      match Plan.eval hash (parentPlan s p) with
      | .error _ => 0
      | .ok retained => HistoryCost.calls hash (childPlan s p retained)

/-- The measured local route preserves every operational or semantic failure
of the production constructor while retaining the reached hash requests. -/
def run (s : Acceptance.State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : Except Acceptance.Failure Zcash.Commitments.Historical.History × Nat :=
  match prepare s b rows roots with
  | .error e => (.error e, 0)
  | .ok p =>
    let parentCalls := HistoryCost.calls hash (parentPlan s p)
    match Plan.eval hash (parentPlan s p) with
    | .error cause => (.error (.operation .association ("parent history cache: " ++ reprStr cause)), parentCalls)
    | .ok retained =>
      let childCalls := HistoryCost.calls hash (childPlan s p retained)
      ((Plan.eval hash (childPlan s p retained)).mapError
        (fun cause => .operation .association ("child history construction: " ++ reprStr cause)), parentCalls + childCalls)

theorem run_erases (s : Acceptance.State) (b : Block.Result)
    (rows : List ShieldedState.Events) (roots : PoolRoots) :
    (run s b rows roots).1 = construct s b rows roots ∧
    (run s b rows roots).2 = calls s b rows roots := by
  simp only [run, calls, construct]
  cases prep : prepare s b rows roots with
  | error e => simp [bind, Except.bind]
  | ok p =>
    cases old : Plan.eval hash (parentPlan s p) <;>
      simp only [hash] at old ⊢ <;>
      simp [old, bind, Except.bind, Except.mapError]

/-- Source geometry rather than a measured execution or an assumed success. -/
def budget (s : Acceptance.State) : Nat :=
  3 * (s.history.elim 0 (fun h => (peakLayout h.leafCount).length)) + 1

theorem parent_calls (s : Acceptance.State) (p : Prepared) :
    HistoryCost.calls hash (parentPlan s p) ≤ (peakLayout p.parent.leafCount).length := by
  simp only [Acceptance.History.parentPlan, HistoryCost.calls_bind, HistoryCost.calls_ofExcept, Nat.zero_add,
    Plan.eval_ofExcept]
  cases imported : importCache p.old.epoch p.old.start s.height p.parent with
  | error e => simp
  | ok frontier =>
    have rep := importCache_representation imported
    have size : frontier.peaks.length = (peakLayout p.parent.leafCount).length := by
      simpa using congrArg List.length rep.layout
    have bound := HistoryCost.root_calls hash p.old.epoch frontier
    rw [size] at bound
    simp at bound
    cases root : Plan.eval hash (rootPlan p.old.epoch frontier) with
    | error e => simpa [root] using bound
    | ok value =>
      simp only [root]
      split <;> simp [HistoryCost.calls, pure, Pure.pure] <;> omega

theorem parent_size (s : Acceptance.State) (p : Prepared) (retained : Frontier)
    (run : Plan.eval hash (parentPlan s p) = .ok retained) :
    retained.peaks.length = (peakLayout p.parent.leafCount).length := by
  simp only [Acceptance.History.parentPlan, Plan.eval_bind, Plan.eval_ofExcept] at run
  cases imported : importCache p.old.epoch p.old.start s.height p.parent with
  | error e => simp [imported, bind, Except.bind] at run
  | ok frontier =>
    simp only [imported, bind, Except.bind] at run
    cases root : Plan.eval hash (rootPlan p.old.epoch frontier) with
    | error e => simp [root] at run
    | ok value =>
      simp only [root] at run
      split at run
      · simp [Plan.eval, pure, Pure.pure] at run
        subst retained
        have rep := importCache_representation imported
        simpa using congrArg List.length rep.layout
      · simp [Plan.eval] at run

theorem child_calls (s : Acceptance.State) (p : Prepared) (retained : Frontier) :
    HistoryCost.calls hash (childPlan s p retained) ≤ 2 * retained.peaks.length + 1 := by
  let base := if p.start = s.height + 1 then Frontier.empty else retained
  have baseBound : base.peaks.length ≤ retained.peaks.length := by
    dsimp [base]
    split <;> simp [Frontier.empty]
  have appendBound := HistoryCost.append_calls hash epoch base p.leaf
  change HistoryCost.calls hash (do
    let next ← appendPlan epoch base p.leaf
    let root ← rootPlan epoch next
    Plan.ofExcept (exportCache epoch next root)) ≤ _
  simp only [HistoryCost.calls_bind]
  cases appended : Plan.eval hash (appendPlan epoch base p.leaf) with
  | error e => dsimp only; omega
  | ok next =>
    have size := HistoryCost.append_peak_count hash epoch base next p.leaf appended
    have rootBound := HistoryCost.root_calls hash epoch next
    dsimp only
    cases rooted : Plan.eval hash (rootPlan epoch next) with
    | error e => simp only [Nat.add_zero]; omega
    | ok root =>
      simp only [HistoryCost.calls_ofExcept, Nat.add_zero]
      omega

theorem bound (s : Acceptance.State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) : calls s b rows roots ≤ budget s := by
  unfold calls
  cases prep : prepare s b rows roots with
  | error e => simp [budget]
  | ok p =>
    have info := prepare_info prep
    have size : (s.history.elim 0 (fun h => (peakLayout h.leafCount).length)) =
        (peakLayout p.parent.leafCount).length := by simp [info.2.2.2.1]
    have pb := parent_calls s p
    cases old : Plan.eval hash (parentPlan s p) with
    | error e => simp only [old, Nat.add_zero, budget, size]; omega
    | ok retained =>
      have count := parent_size s p retained old
      have cb := child_calls s p retained
      simp only [old, budget, size]
      omega

end Zcash.Experimental.NU8.Resources.HistoryRoute
