module

public import Zcash.Experimental.NU8.Economics.Payouts
public import Zcash.Experimental.NU8.Economics.Recovery
public import Zcash.Experimental.NU8.Policy.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Primitives Zcash.Transaction.V7.Shielded.Laws

/-- The unproved V7 public-gross bound is a capability boundary, not a
consensus rejection. Preflight resource refusals are not invalid blocks. -/
def classify : Policy.Failure → Acceptance.Failure
  | .selection .parent => .rejected "parent"
  | .selection .source => .rejected "source"
  | .selection .overflow => .operational "height"
  | .selection e => .unsupported e.code
  | .preflight x => if x = "treeBudget" ∨ x = "countBudget" ∨ x = "messageBudget" then
      .operational x else .rejected x
  | .header "provider" => .provider "header"
  | .resolver "gross" => .unsupported "gross"
  | .resolver "context" => .provider "context"
  | .resolver "budget" | .resolver "digestWidth" => .operational "representation"
  | .authorization "association" => .provider "association"
  | .authorization "unsupported" => .unsupported "authorization"
  | .header x | .resolver x | .authorization x | .resource x => .rejected x

/-- Only the two entry points below can construct this nonpublishing object.
Neither accepts a prepared DTO, funding record, nor ledger proposal. -/
structure Candidate where private mk ::
  original : Acceptance.Scope
  schedule : Plan
  prepared : Policy.Prepared
  job : RecoveryJob

structure Checked where private mk ::
  candidate : Candidate
  replies : Replies

def Checked.balances (x : Checked) := x.candidate.prepared.proposal.economics.after
def Checked.reserve (x : Checked) := x.candidate.prepared.proposal.economics.change.child

private def prepareWith (s : Acceptance.Scope) (build : Policy.Builder) : Except Acceptance.Failure Candidate := do
  let schedule ← plan s.before
  let p ← (Policy.prepare (s.request schedule.scope) build).mapError classify
  return ⟨s,schedule,p,recoveryJob p⟩

@[no_expose] def prepare (sha : Sha256.Interpretation) (s : Acceptance.Scope) :=
  prepareWith s (Policy.pureBuilder sha s.input)

@[no_expose] def staged (send : Block.Staged.ShaExchange) (s : Acceptance.Scope) :=
  prepareWith s (Policy.stagedBuilder send s.input)

@[no_expose] def finish (c : Candidate) (r : Replies) : Except Acceptance.Failure Checked := do
  checkRecovery c.job r
  if paid c.schedule.required c.prepared.proposal.rows then return ⟨c,r⟩
  else throw (.rejected "payout")

structure PreparedFrom (sha : Sha256.Interpretation) (s : Acceptance.Scope) (c : Candidate) : Prop where
  original : c.original = s
  schedule : Schedule s.before c.schedule
  policy : Policy.PreparedFrom sha (s.request c.schedule.scope) c.prepared
  job : c.job = recoveryJob c.prepared

theorem prepare_sound {sha s c} (ok : prepare sha s = .ok c) : PreparedFrom sha s c := by
  simp only [prepare,prepareWith, bind_ok, map_ok, pure_ok, plan_iff] at ok
  obtain ⟨schedule,ready,p,prepared,rfl⟩ := ok
  exact ⟨rfl,ready,Policy.prepare_pure prepared,rfl⟩

theorem staged_sound {sha send s c}
    (truth : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel s.input.job send))
    (ok : staged send s = .ok c) : PreparedFrom sha s c := by
  simp only [staged,prepareWith, bind_ok, map_ok, pure_ok, plan_iff] at ok
  obtain ⟨schedule,ready,p,prepared,rfl⟩ := ok
  exact ⟨rfl,ready,Policy.prepare_staged truth prepared,rfl⟩

/-- Supported construction at the staged boundary: the independent schedule,
the one policy resolution, and no further authorization are needed. -/
theorem prepare_complete {sha s schedule p} (ready : Schedule s.before schedule)
    (resolved : Policy.prepare (s.request schedule.scope) (Policy.pureBuilder sha s.input) = .ok p) :
    ∃ c, prepare sha s = .ok c ∧ c.schedule = schedule ∧ c.prepared = p := by
  simp only [prepare,prepareWith, bind_ok, map_ok, pure_ok, plan_iff]
  exact ⟨_,⟨_,ready,_,resolved,rfl⟩,rfl,rfl⟩

theorem finish_iff (c r x) : finish c r = .ok x ↔
    checkRecovery c.job r = .ok () ∧ Payouts c.schedule.required c.prepared.proposal.rows ∧
    x.candidate = c ∧ x.replies = r := by
  cases x
  cases e : checkRecovery c.job r with
  | error => simp [finish,e,bind,Except.bind]
  | ok u =>
    cases u
    cases paidEq : paid c.schedule.required c.prepared.proposal.rows <;>
      simp [finish,e,bind,Except.bind,paidEq,← paid_iff,pure,Except.pure,throw,eq_comm]

theorem finish_complete {c r} (recovered : checkRecovery c.job r = .ok ())
    (paidOut : Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ x, finish c r = .ok x :=
  ⟨⟨c,r⟩,(finish_iff ..).mpr ⟨recovered,paidOut,rfl,rfl⟩⟩

/-- Neither success nor failure installs state. In particular a late provider
contradiction discards the whole tentative result. -/
def submit (sha : Sha256.Interpretation) (s : Acceptance.Scope) (r : Replies) :=
  (s.before, prepare sha s >>= fun c => finish c r)

theorem retained (sha s r) : (submit sha s r).1 = s.before := rfl

theorem failed {sha s r e} (failure : (submit sha s r).2 = .error e) :
    submit sha s r = (s.before,.error e) ∧ ¬ ∃ x, (submit sha s r).2 = .ok x := by
  exact ⟨Prod.ext rfl failure,by simp [failure]⟩

end Zcash.Experimental.NU8.Economics
