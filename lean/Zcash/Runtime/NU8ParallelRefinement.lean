module

import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelResults
public import Zcash.Runtime.NU8ExecutionWork
public import Zcash.Experimental.NU8.Acceptance.Proofs
public import Zcash.Experimental.NU8.Acceptance.RetainedProofs
public import Zcash.Experimental.NU8.Selection.Atomic

@[expose] public section
namespace Zcash.Runtime.NU8ParallelRefinement
open Lean Zcash.Experimental.NU8 Acceptance Authorization Resources
open Zcash.Pools.Transparent.Script NU8ParallelResults NU8ParallelPool NU8ParallelVM

/-- The result projection consumed by the orchestrator. Empty recovery is
still interpreted by the original consumer. No ready state is stored here. -/
structure Observations where
  scripts : Except NU8Transparent.CollectFailure (Policy.Answers × OldScript.Transcript)
  bundles : Except String (List MixedShielded.Evidence)
  recovery : Except Failure Economics.Replies

def scriptError : NU8Transparent.CollectFailure → Failure
  | .oldResource e | .operational e => .operational e
  | .provider e => .provider e
  | .oldPlan _ => .provider "old script collection"

def bundleError : String → Failure
  | "limit" => .operational "shielded representation"
  | "timeout" => .operational "shielded timeout"
  | "capability" => .operational "shielded capability"
  | "unsupported" => .unsupported "shielded request"
  | "operational" => .operational "shielded provider"
  | "foreign" => .stale "shielded association"
  | "invalid" => .rejected "shielded input"
  | e => .provider ("shielded: " ++ e)

def replay (build : PQ.Build) (c : Economics.Candidate) (x : Observations)
    (script : Zcash.Validation.Historical.ScriptLocal.Profile := {}) : Except Failure Answers := do
  let (answers,old) ← x.scripts.mapError scriptError
  let _ ← (Transparent.checkLocal script c.prepared build answers old).mapError transparentError
  let es ← x.bundles.mapError bundleError
  return ⟨answers,old,es,← x.recovery⟩

/-- A real demand is indexed by the exact source cut. No premise about a
preflight that never passed or about the outcome of an earlier gate. -/
def AtDemand (q : Scope) (b : Backend Id) (c : Economics.Candidate) (w : Acceptance.Work) :=
  Economics.staged b.send q = .ok c ∧
  beginWithHeader q c (Header.checkM (m := Id) b.header q c.prepared.block) = .ok w

abbrev Collect := Economics.Candidate → MixedShielded.Plan → Except Failure Answers

/-- Equality of the complete public outcome, not just of the child when both
succeed. `Ready` includes the logical charge. Private timing is not compared. -/
theorem validation (b : Backend Id) (q : Scope) (other : Collect)
    (same : ∀ c w, AtDemand q b c w → other c w.plan = b.collect c w.plan) :
    validateM (m := Id) {b with collect := other} q = validateM (m := Id) b q := by
  simp only [validateM,validateWithM,readOrdinary,bind,pure]
  cases h : admit q with
  | error => rfl
  | ok u =>
    cases u
    cases a : Economics.staged b.send q with
    | error => rfl
    | ok c =>
      dsimp only
      cases k : beginWithHeader q c (Header.checkM (m := Id) b.header q c.prepared.block) with
      | error => rfl
      | ok w => simp only [same c w ⟨a,k⟩]

/-- Pure validation interface. `NU8ParallelIO.run_view` discharges this
obligation at the concrete entered collectors, before authorization. -/
structure RunView (b : Backend Id) (q : Scope) (other : Collect) : Prop where
  view : ∀ c w, AtDemand q b c w → other c w.plan = b.collect c w.plan

theorem equivalent {b q other} (h : RunView b q other) :
    validateM (m := Id) {b with collect := other} q = validateM (m := Id) b q :=
  validation b q other h.view

theorem accepted_source {m q b other out} (h : RunView b q other) (prior : Fidelity m q.before)
    (authentic : Faithful m q b)
    (ok : validateM (m := Id) {b with collect := other} q = .ok out) : Source m q out.after :=
  validateM_sound prior authentic ((equivalent h).symm.trans ok)

theorem attempt_budget {m q b other src} (h : RunView b q other) (d : Attempt.Domain m b q src) :
    (Attempt.run m.sha b q).result = validateM (m := Id) {b with collect := other} q ∧
    ∀ axis, (Attempt.run m.sha b q).spent axis ≤ Attempt.budget m.sha q src axis := by
  rw [equivalent h]; exact Attempt.attempt_bound d

/-- Subsequent behavior is by congruence of the *whole* checker, including
fresh generations on each private block, not just by comparing one tip. -/
theorem branch (b : Scope → Backend Id) (other : Scope → Collect)
    (h : ∀ q, RunView (b q) q (other q)) (c keys inputs) :
    let check : Retained.Checker Id := fun q => validateM {(b q) with collect := other q} q
    let out := RetainedCore.switchM check c keys inputs
    out = RetainedCore.switchM (m := Id) (fun q => validateM (b q) q) c keys inputs ∧
    c.generation < out.published.generation ∧ (out.failure ≠ none → out.published.active = c.active) := by
  dsimp only
  refine ⟨?_,RetainedCore.switch_fresh ..,RetainedCore.atomic_failure⟩
  exact congrArg (fun (k : Retained.Checker Id) => RetainedCore.switchM k c keys inputs)
    (funext fun q => equivalent (h q))

/-- The selected suffix is checked against every evolving private parent.
The serial ceiling stays a ceiling on logical costs only; measured speculative
bytes and events have their own ledger in `NU8ParallelResults`. -/
theorem replacement {m} (v : Replacement.Host m) (other : Nat → Scope → Collect)
    (matchesAt : ∀ session q, RunView (v.backend session q) q (other session q))
    {s key parents} (src : Replacement.Sources v s key parents) :
    let validators : Selection.Validators Id :=
      ⟨v.historical,fun session q => validateM {(v.backend session q) with collect := other session q} q⟩
    let out := Selection.publishM validators s key
    (Replacement.execute v s key).1 = out ∧
    (∀ axis, (Replacement.execute v s key).2 axis ≤ Replacement.ceiling v s key parents axis) ∧
    (out.status ≠ .published → out.book.current.active = s.current.active ∧
      out.book.current.session = s.current.session ∧
      (Selection.plan s = .ok key → s.current.generation < out.book.current.generation)) := by
  have validators : (⟨v.historical,fun session q =>
      validateM {(v.backend session q) with collect := other session q} q⟩ : Selection.Validators Id) =
      v.validators := congrArg (Selection.Validators.mk v.historical)
        (funext fun session => funext fun q => equivalent (matchesAt session q))
  dsimp only
  rw [validators]
  exact ⟨(Replacement.replacement_bound src).1,(Replacement.replacement_bound src).2,Selection.Atomic.refused⟩

end Zcash.Runtime.NU8ParallelRefinement
