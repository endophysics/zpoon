module

import Zcash.Experimental.NU8.Parallel.PlanProofs

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Parallel Zcash.Primitives

/-- Even equal job inputs at two logical positions keep independent identities;
there is no serial dependency between the resulting tasks in their family. -/
example (p : Plan) (family : Family) (i k : Nat) (jobs : List family.Input)
    (job : family.Input) (inputs : p.inputs family = .ok jobs)
    (first : jobs[i]? = some job) (second : jobs[k]? = some job) (distinct : i ≠ k) :
    ∃ a b : Task family,
      p.at family i = .ok (some a) ∧ p.at family k = .ok (some b) ∧
      a.input = b.input ∧ a.id ≠ b.id ∧ ¬Stage.Before a.stage b.stage := by
  have a := Plan.slot_lookup inputs first
  have b := Plan.slot_lookup inputs second
  exact ⟨_,_,a,b,rfl,Plan.distinct_slots a b (.inr distinct),
    (Stage.same_family_independent _ _).1⟩

/-- Ordered preflight and the retained generation are preserved when recovery
has no native task. The source of recovery remains the original coinbase. -/
example {sha : Sha256.Interpretation} {q : Scope} {c : Economics.Candidate} {header work tx}
    (prepared : Economics.PreparedFrom sha q c) (begun : beginWithHeader q c header = .ok work)
    (session : Nat) (realization : Realization) (limits : Limits)
    (first : c.prepared.block.view.transactions[0]? = some tx) (empty : c.job.actions = []) :
    let p := Plan.ofPrepared session realization limits c work.plan
    p.owner.session = session ∧ p.owner.generation = q.input.job ∧
      p.recoveryJob.source = tx.source ∧ p.at .recovery 0 = .ok none := by
  let p := Plan.ofPrepared session realization limits c work.plan
  obtain ⟨coverage, _, _⟩ := Plan.coverage_of_begin prepared begun session realization limits
  have absent : p.recovery = [] := coverage.recovery_exact.1.mpr empty
  refine ⟨rfl,coverage.owner.2.2.2.2.1,coverage.recovery_source first,?_⟩
  apply (Plan.at_absent (p := p) (f := .recovery) (i := 0) rfl).mpr
  rw [absent]
  rfl
