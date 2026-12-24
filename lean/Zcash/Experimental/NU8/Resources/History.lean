module

public import Zcash.Commitments.History.CacheExec
public import Zcash.Commitments.History.FrontierProofs
public import Zcash.Commitments.History.CacheProofs
public import Zcash.Validation.Historical.HistoryExec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.HistoryCost

open Zcash.Commitments.History
open Zcash.Primitives.Blake2b256

/-- Actual hash requests executed by the existing history plan interpreter.
A plan failure terminates the trace; message bytes and hash implementation
work are separate from this request count. -/
def calls (hash : Interpretation) : Plan α → Nat
  | .done _ | .fail _ => 0
  | .hash call resume => 1 + calls hash (resume (hash call.epoch.personalization call.message))

theorem calls_bind (hash : Interpretation) (plan : Plan α) (next : α → Plan β) :
    calls hash (plan >>= next) = calls hash plan +
      match Plan.eval hash plan with
      | .error _ => 0
      | .ok value => calls hash (next value) := by
  induction plan with
  | done value => simp [bind, Plan.bind, calls, Plan.eval]
  | fail error => simp [bind, Plan.bind, calls, Plan.eval]
  | hash call resume ih =>
    simp only [bind, Plan.bind, calls, Plan.eval]
    simp only [bind] at ih
    rw [ih]
    omega

theorem calls_ofExcept (hash : Interpretation) (result : Except Error α) :
    calls hash (Plan.ofExcept result) = 0 := by
  cases result <;> rfl

theorem parent_calls (hash : Interpretation) (epoch : Epoch) (role : HashRole)
    (start leaves : Nat) (left right : Node) :
    calls hash (parentPlan epoch role start leaves left right) ≤ 1 := by
  unfold parentPlan nodeBytesPlan
  simp only [calls_bind, calls_ofExcept, Nat.zero_add, Plan.eval_ofExcept]
  cases leftResult : (encodeNode epoch.format left).mapError Error.node with
  | error e => simp
  | ok leftBytes =>
    cases rightResult : (encodeNode epoch.format right).mapError Error.node with
    | error e => simp
    | ok rightBytes =>
      simp [Plan.request, calls, Plan.eval, pure, Pure.pure]

theorem bag_calls (hash : Interpretation) (epoch : Epoch) (start : Nat)
    (node : Node) (peaks : List Peak) :
    calls hash (bagPlan epoch start node peaks) ≤ peaks.length := by
  induction peaks generalizing node with
  | nil => simp [bagPlan, calls, pure, Pure.pure]
  | cons peak peaks ih =>
    simp only [bagPlan, calls_bind, List.length_cons]
    have first := parent_calls hash epoch .bag start
      (peak.layout.start + peak.layout.leaves - start) node peak.node
    cases outcome : Plan.eval hash (parentPlan epoch .bag start
        (peak.layout.start + peak.layout.leaves - start) node peak.node) with
    | error e => dsimp only; omega
    | ok parent =>
      have rest := ih parent
      dsimp only
      omega

theorem carry_calls (hash : Interpretation) (epoch : Epoch) (start level count : Nat)
    (node : Node) (peaks : List Peak) :
    calls hash (carryPlan epoch start level count node peaks) ≤ peaks.length := by
  induction peaks generalizing start level count node with
  | nil =>
    simp only [carryPlan, carryPlan.finish]
    split <;> simp [calls, pure, Pure.pure]
  | cons peak peaks ih =>
    simp only [carryPlan, List.length_cons]
    split
    · simp only [calls_bind]
      have first := parent_calls hash epoch .carry peak.layout.start (2 ^ (level + 1)) peak.node node
      cases outcome : Plan.eval hash (parentPlan epoch .carry peak.layout.start
          (2 ^ (level + 1)) peak.node node) with
      | error e => dsimp only; omega
      | ok parent =>
        have rest := ih peak.layout.start (level + 1) (count + 1) parent
        dsimp only
        omega
    · simp only [carryPlan.finish]
      split <;> simp [calls, pure, Pure.pure]

/-- Carry work is bounded by the supplied retained frontier peak count, even
if a node encoding fails. Capacity refusal happens before any carry. -/
theorem append_calls (hash : Interpretation) (epoch : Epoch) (frontier : Frontier) (leaf : Node) :
    calls hash (appendPlan epoch frontier leaf) ≤ frontier.peaks.length := by
  simp only [appendPlan]
  split
  · simp [calls]
  · simp only [calls_bind]
    have bound := carry_calls hash epoch frontier.leafCount 0 (frontier.nodeCount + 1)
      leaf frontier.peaks.reverse
    cases outcome : Plan.eval hash (carryPlan epoch frontier.leafCount 0 (frontier.nodeCount + 1)
        leaf frontier.peaks.reverse) with
    | error e => simpa using bound
    | ok value => simpa [pure, Pure.pure, calls] using bound

/-- Empty frontiers fail without a request; nonempty root bagging uses one
request per peak at most, including the final root request. -/
theorem root_calls (hash : Interpretation) (epoch : Epoch) (frontier : Frontier) :
    calls hash (rootPlan epoch frontier) ≤ frontier.peaks.length := by
  cases peaks : frontier.peaks with
  | nil => simp [rootPlan, peaks, calls]
  | cons first rest =>
    simp only [rootPlan, peaks, calls_bind, List.length_cons]
    have bound := bag_calls hash epoch first.layout.start first.node rest
    cases outcome : Plan.eval hash (bagPlan epoch first.layout.start first.node rest) with
    | error e => dsimp only; omega
    | ok node =>
      dsimp only
      simp only [nodeBytesPlan, calls_ofExcept, Nat.zero_add, Plan.eval_ofExcept]
      split <;> simp [calls, Plan.request, Plan.eval, pure, Pure.pure] <;> omega

/-- Checked retained-cache reconstruction reads the canonical layout selected
from the actual retained leaf count. A failed import performs no root hashes;
a locally valid cache has exactly this many peaks. -/
theorem importPlan_calls (hash : Interpretation) (epoch : Epoch) (start parent : Nat)
    (history : Zcash.Commitments.Historical.History) :
    calls hash (importPlan epoch start parent history) ≤ (peakLayout history.leafCount).length := by
  unfold importPlan
  simp only [calls_bind, calls_ofExcept, Nat.zero_add, Plan.eval_ofExcept]
  cases imported : importPeaks epoch start parent history with
  | error e => simp
  | ok frontier =>
    have source := importPeaks_sound imported
    have size : frontier.peaks.length = (peakLayout history.leafCount).length := by
      simpa using congrArg List.length source.layout
    have bound := root_calls hash epoch frontier
    dsimp only
    cases Plan.eval hash (rootPlan epoch frontier) with
    | error e => dsimp only; simp only [Nat.add_zero]; omega
    | ok root =>
      dsimp only
      split <;> simp only [pure, Pure.pure, calls, Nat.add_zero] <;> omega

/-- The append accounting theorem also controls the size used by the
subsequent root reconstruction; this is not a caller-supplied trace bound. -/
theorem append_peak_count (hash : Interpretation) (epoch : Epoch) (before after : Frontier)
    (leaf : Node) (run : Plan.eval hash (appendPlan epoch before leaf) = .ok after) :
    after.peaks.length ≤ before.peaks.length + 1 := by
  obtain ⟨carries, peak, _, _, shape⟩ := appendPlan_accounting run
  rw [shape]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have bound := List.length_take_le (before.peaks.length - carries) before.peaks
  omega

/-- End-to-end request ceiling for the actual next-history plan. The
retained peak cardinality is charged twice, once for carries and once for
bagging the resulting frontier; reset selects zero instead. Serialization and
map/cache traversal are outside this hash-request count. -/
theorem nextPlan_calls (hash : Interpretation) (height : Nat) (retained : Frontier)
    (candidate : Zcash.Validation.Historical.CheckedHistory.Window) (leaf : Node) :
    calls hash (Zcash.Validation.Historical.CheckedHistory.nextPlan height retained (some (candidate, leaf))) ≤
      2 * (if candidate.start = height then 0 else retained.peaks.length) + 1 := by
  let base := if candidate.start = height then Frontier.empty else retained
  have appendBound := append_calls hash candidate.epoch base leaf
  have baseSize : base.peaks.length =
      (if candidate.start = height then 0 else retained.peaks.length) := by
    dsimp [base]
    split <;> rfl
  change calls hash (do
    let advanced ← appendPlan candidate.epoch base leaf
    let root ← rootPlan candidate.epoch advanced
    let history ← Plan.ofExcept (exportHistory candidate.epoch advanced root)
    pure (some history)) ≤ _
  simp only [calls_bind]
  cases advancedRun : Plan.eval hash (appendPlan candidate.epoch base leaf) with
  | error e =>
    dsimp only
    omega
  | ok advanced =>
    have sizeBound := append_peak_count hash candidate.epoch base advanced leaf advancedRun
    have rootBound := root_calls hash candidate.epoch advanced
    dsimp only
    cases rootRun : Plan.eval hash (rootPlan candidate.epoch advanced) with
    | error e => dsimp only; simp only [Nat.add_zero]; omega
    | ok root =>
      dsimp only
      simp only [calls_ofExcept, Nat.zero_add, Plan.eval_ofExcept]
      cases exportHistory candidate.epoch advanced root <;>
        simp [calls, pure, Pure.pure] <;> omega

/-- No next epoch means the history plan makes no hash requests. -/
theorem nextPlan_none (hash : Interpretation) (height : Nat) (retained : Frontier) :
    calls hash (Zcash.Validation.Historical.CheckedHistory.nextPlan height retained none) = 0 := by
  rfl

/-- Activation/reset chooses the empty frontier before appending, hence there
are no carry hashes regardless of the retained pre-reset history. -/
theorem reset_append_calls (hash : Interpretation) (epoch : Epoch) (leaf : Node) :
    calls hash (appendPlan epoch Frontier.empty leaf) = 0 := by
  have bound := append_calls hash epoch Frontier.empty leaf
  simp only [Frontier.empty, List.length_nil, Nat.le_zero] at bound
  exact bound

end Zcash.Experimental.NU8.Resources.HistoryCost
