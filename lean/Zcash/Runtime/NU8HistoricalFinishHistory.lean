module
import all Zcash.Validation.Historical.HistoryStaged

public import Zcash.Validation.Historical.ConcreteBlakeProofs

@[expose] public section

namespace Zcash.Validation.Historical.HistoryStaged

open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Blake2b256

/-- Geometry of a history call: its leaf range, epoch node widths, and role.
The job allocation is checked separately, once for the two phases. -/
def CallGeometry (phase : Phase) (call : HashCall) : Prop :=
  let nodes := if call.role = .root then 1 else 2
  0 < call.leaves ∧ call.start + call.leaves < 2 ^ 32 ∧
    nodes * call.epoch.format.nodeMinBytes ≤ call.message.size ∧
    call.message.size ≤ nodes * call.epoch.format.nodeMaxBytes ∧
    ¬ (phase = .parent ∧ call.role = .carry)

/-- Bounds only the calls along pure evaluation. No request, reply, or
successful history value is part of this certificate. -/
inductive PlanGeometry (hash : Interpretation) (phase : Phase) : Nat → Plan α → Prop where
  | done {remaining value} : PlanGeometry hash phase remaining (.done value)
  | fail {remaining error} : PlanGeometry hash phase remaining (.fail error)
  | hash {remaining call resume} : CallGeometry phase call →
      PlanGeometry hash phase remaining (resume (hash call.epoch.personalization call.message)) →
      PlanGeometry hash phase (remaining + 1) (.hash call resume)

private theorem checkedCall {job phase call} (owner : job < jobBound)
    (geometry : CallGeometry phase call) :
    ∃ request, checkedRequest job phase call = .ok request ∧
      request.personalization = call.epoch.personalization ∧ request.input = call.message := by
  have within : withinLimits job phase call = true := by
    cases phase <;> simpa [CallGeometry, withinLimits, Bool.and_eq_true, owner, and_assoc] using geometry
  simp [checkedRequest, within]

private theorem runLoop_concrete {job phase remaining} {plan : Plan α}
    (owner : job < jobBound) (geometry : PlanGeometry Model.hash phase remaining plan) :
    runLoop (m := Id) ConcreteBlake.historyExchange job phase remaining plan =
      (Plan.eval Model.hash plan).mapError Error.history := by
  induction geometry with
  | done => rw [runLoop, Plan.eval]; rfl
  | fail => rw [runLoop, Plan.eval]; rfl
  | @hash remaining call resume bounds _ ih =>
    obtain ⟨request, requestOk, person, input⟩ := checkedCall owner bounds
    have digest := checkReply_truthful (ConcreteBlake.exchange_truth [request])
    rw [person, input] at digest
    simp only [runLoop, requestOk, ConcreteBlake.historyExchange, bind,
      Except.bind, digest, Plan.eval]
    exact ih

/-- The guarded history evaluator agrees with pure evaluation under the
per-call geometry and the actual phase round budget. -/
theorem run_concrete {job phase} {plan : Plan α} (owner : job < jobBound)
    (geometry : PlanGeometry Model.hash phase maxRounds plan) :
    run (m := Id) ConcreteBlake.historyExchange job phase plan =
      (Plan.eval Model.hash plan).mapError Error.history :=
  runLoop_concrete owner geometry

end Zcash.Validation.Historical.HistoryStaged
