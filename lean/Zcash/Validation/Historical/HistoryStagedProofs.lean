module
import all Zcash.Validation.Historical.HistoryStaged

public import Zcash.Validation.Historical.HistoryStaged
public import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.HistoryStaged

open Zcash.Commitments.History (Plan)
open Zcash.Primitives.Blake2b256 (Digest Interpretation)
open Zcash.Primitives.Blake2b256.Batch (Checked Reply Request Truthful)

/-- The runtime's reply gate establishes ordered association and the digest
width, not that the provider evaluated the primitive. -/
theorem checkReply_iff (request : Request) (replies : List Reply) (digest : Digest) :
    checkReply request replies = .ok digest ↔ Checked [request] replies [digest] := by
  rw [← Zcash.Primitives.Blake2b256.Batch.check_iff]
  unfold checkReply
  generalize Zcash.Primitives.Blake2b256.Batch.check [request] replies = result
  cases result with
  | error error => simp [bind, Except.bind, Except.mapError]
  | ok digests =>
    cases digests with
    | nil => simp [bind, Except.bind, Except.mapError, throw]
    | cons hd tl =>
      cases tl <;> simp [bind, Except.bind, Except.mapError, pure, Except.pure, throw]

theorem checkReply_truthful {hash : Interpretation} {request : Request} {replies : List Reply}
    (truth : Truthful hash [request] replies) :
    checkReply request replies = .ok (hash request.personalization request.input) :=
  (checkReply_iff _ _ _).mpr truth

/-- A proof-only certificate over the exact sequence of checked exchanges.
The recursive premise follows the interpreted digest, not a purported node
or resulting cache supplied by the backend. -/
inductive TruthfulTrace (hash : Interpretation) (job : Nat) (phase : Phase) :
    Nat → Plan α → List (List Reply) → Prop where
  | done {remaining value} : TruthfulTrace hash job phase remaining (.done value) []
  | fail {remaining error} : TruthfulTrace hash job phase remaining (.fail error) []
  | round {remaining call resume request replies rest} :
      checkedRequest job phase call = .ok request →
      Truthful hash [request] replies →
      TruthfulTrace hash job phase remaining (resume (hash call.epoch.personalization call.message)) rest →
      TruthfulTrace hash job phase (remaining + 1) (.hash call resume) (replies :: rest)

private theorem checkedRequest_primitive {job : Nat} {phase : Phase} {call : Zcash.Commitments.History.HashCall}
    {request : Request} (checked : checkedRequest job phase call = .ok request) :
    request.personalization = call.epoch.personalization ∧ request.input = call.message := by
  unfold checkedRequest at checked
  split at checked
  · cases checked
    exact ⟨rfl, rfl⟩
  · contradiction

private theorem runLoop_success_eval {hash : Interpretation}
    (exchange : Zcash.Commitments.History.HashCall → Request → Except Error (List Reply))
    (truth : ∀ call request replies, exchange call request = .ok replies →
      Truthful hash [request] replies) (job : Nat) (phase : Phase) (remaining : Nat)
    {plan : Plan α} {value : α}
    (accepted : runLoop (m := Id) exchange job phase remaining plan = .ok value) :
    Plan.eval hash plan = .ok value := by
  have bindId {α β : Type} (value : α) (next : α → Id β) : value >>= next = next value := rfl
  have pureId {α : Type} (value : α) : (pure value : Id α) = value := rfl
  induction remaining generalizing plan with
  | zero =>
    cases plan with
    | done chosen =>
      have same := Except.ok.inj (show (Except.ok chosen : Except Error α) = .ok value from by
        simpa only [runLoop, pureId] using accepted)
      simp [Plan.eval, same]
    | fail => cases accepted
    | hash => cases accepted
  | succ remaining ih =>
    cases plan with
    | done chosen =>
      have same := Except.ok.inj (show (Except.ok chosen : Except Error α) = .ok value from by
        simpa only [runLoop, pureId] using accepted)
      simp [Plan.eval, same]
    | fail => cases accepted
    | hash call resume =>
      cases checked : checkedRequest job phase call with
      | error error => simp [runLoop, checked] at accepted
      | ok request =>
        cases echoed : exchange call request with
        | error error =>
          simp only [runLoop, checked, bindId, echoed] at accepted
          change (.error error : Except Error α) = .ok value at accepted
          cases accepted
        | ok replies =>
          have digest := checkReply_truthful (truth call request replies echoed)
          obtain ⟨domain, bytes⟩ := checkedRequest_primitive checked
          rw [domain, bytes] at digest
          have next : runLoop (m := Id) exchange job phase remaining
              (resume (hash call.epoch.personalization call.message)) = .ok value := by
            simp only [runLoop, checked, bindId, echoed] at accepted
            change (match checkReply request replies with
              | .error error => (Except.error error : Except Error α)
              | .ok digest => runLoop (m := Id) exchange job phase remaining (resume digest)) = .ok value at accepted
            rwa [digest] at accepted
          exact ih (plan := resume (hash call.epoch.personalization call.message)) next

/-- A successful staged phase refines pure evaluation under truthfulness.
Resource failures need not be assumed away for this forward direction. -/
theorem run_success_eval {hash : Interpretation}
    (exchange : Zcash.Commitments.History.HashCall → Request → Except Error (List Reply))
    (truth : ∀ call request replies, exchange call request = .ok replies →
      Truthful hash [request] replies) (job : Nat) (phase : Phase)
    {plan : Plan α} {value : α} (accepted : run (m := Id) exchange job phase plan = .ok value) :
    Plan.eval hash plan = .ok value :=
  runLoop_success_eval exchange truth job phase maxRounds accepted

private theorem runLoop_eq_eval {hash : Interpretation} {job : Nat} {phase : Phase}
    {remaining : Nat} {plan : Plan α} {rounds : List (List Reply)}
    (truthful : TruthfulTrace hash job phase remaining plan rounds) :
    (runLoop traceExchange job phase remaining plan).run rounds =
      ((Plan.eval hash plan).mapError Error.history, []) := by
  induction truthful with
  | done => rw [runLoop, Plan.eval]; rfl
  | fail => rw [runLoop, Plan.eval]; rfl
  | @round remaining call resume request replies rest checked truth _ ih =>
    have reply := checkReply_truthful truth
    obtain ⟨domain, bytes⟩ := checkedRequest_primitive checked
    rw [domain, bytes] at reply
    change (runLoop traceExchange job phase (remaining + 1) (.hash call resume)).run (replies :: rest) = _
    rw [runLoop, checked, Plan.eval]
    change (match checkReply request replies with
      | .error error => (pure (.error error) : StateM (List (List Reply)) (Except Error α))
      | .ok digest => runLoop traceExchange job phase remaining (resume digest)).run rest = _
    rw [reply]
    exact ih

/-- Within the checked operational bounds, an exact truthful trace refines
pure execution. A successful transport/width check alone is not this premise. -/
theorem replay_eq_eval {hash : Interpretation} {job : Nat} {phase : Phase}
    {plan : Plan α} {rounds : List (List Reply)}
    (truthful : TruthfulTrace hash job phase maxRounds plan rounds) :
    replay job phase plan rounds = (Plan.eval hash plan).mapError Error.history := by
  unfold replay run
  rw [runLoop_eq_eval truthful]

end Zcash.Validation.Historical.HistoryStaged
