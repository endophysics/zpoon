module

public import Zcash.Experimental.NU8.Authorization.Shielded.Exec
public import Zcash.Experimental.NU8.Authorization.Shielded.ActionCheck
public import Zcash.Experimental.NU8.Authorization.Shielded.SaplingCheck

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Types

/-- `derived` is an output from commitment folding, not a key in the request.
The envelope is recovered only after exact request echo at the IO boundary. -/
structure Answer where
  job : Job
  derived : Hash32
  receipts : List Receipt

def Answer.checked (a : Answer) : Bool :=
  match a.job.bundle with
  | .sapling p => checkSapling a.derived p a.receipts
  | .protocol p => checkAction a.derived p a.receipts

def Answer.accepted (a : Answer) := a.receipts.all Receipt.accepted

/-- An operational mismatch is not a negative cryptographic observation. -/
inductive Failure where
  | association
  | invalid
  deriving DecidableEq

/-- Proposed effects and resolutions only. Neither transparent authorization
branch, an anchor membership check nor an installation is included. -/
structure Coverage where
  plan : Plan
  answers : List Answer

def finish (plan : Plan) (answers : List Answer) : Except Failure Coverage :=
  if answers.map Answer.job = plan.rows.flatten ∧ answers.all Answer.checked = true then
    if answers.all Answer.accepted then .ok ⟨plan, answers⟩ else .error .invalid
  else .error .association

structure Covered (plan : Plan) (answers : List Answer) : Prop where
  order : answers.map Answer.job = plan.rows.flatten
  inputs : ∀ a ∈ answers, a.checked = true
  accepted : ∀ a ∈ answers, ∀ r ∈ a.receipts, r.accepted = true

theorem finish_iff (plan answers out) : finish plan answers = .ok out ↔
    out = ⟨plan, answers⟩ ∧ Covered plan answers := by
  have equivalence : Covered plan answers ↔ (answers.map Answer.job = plan.rows.flatten ∧
      answers.all Answer.checked = true) ∧ answers.all Answer.accepted = true := by
    simp only [List.all_eq_true, Answer.accepted]
    exact ⟨fun h => ⟨⟨h.order,h.inputs⟩,h.accepted⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [equivalence]
  unfold finish
  split <;> rename_i association
  · split
    · rename_i valid
      constructor
      · intro same; cases same; exact ⟨rfl,association,valid⟩
      · rintro ⟨rfl,_⟩; rfl
    · rename_i invalid
      exact ⟨(by intro h; cases h), fun h => False.elim (invalid h.2.2)⟩
  · exact ⟨(by intro h; cases h), fun h => False.elim (association h.2.1)⟩

/-- Same position and full job identity, including on equal-valued rows. -/
theorem Covered.atJob {plan answers} (h : Covered plan answers) {i : Nat} {j}
    (hit : plan.rows.flatten[i]? = some j) :
    ∃ a, answers[i]? = some a ∧ a.job = j ∧ a.checked = true ∧
      ∀ r ∈ a.receipts, r.accepted = true := by
  rw [← h.order, List.getElem?_map] at hit
  obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  have member := List.mem_of_getElem? found
  exact ⟨a, found, rfl, h.inputs a member, h.accepted a member⟩

end Zcash.Experimental.NU8.Authorization.Shielded
