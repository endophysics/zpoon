module

public import Zcash.Runtime.Historical.LocalOriginalDecision
import all Zcash.Runtime.Historical.WorkerConcreteCompletion
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open WorkerReplay WorkerPreparation WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem transport_lift_at {act : IO α} {next : α → Transport β} {s t a}
    (ok : act s = .ok a t) : (liftM act >>= next : Transport β).run s = (next a).run t := by
  change (liftM act >>= next : Transport β) s = _
  rw [transport_bind_raw]
  simp only [EST.bind, liftIO_at ok, ExceptT.bindCont]
  rfl

private theorem transport_lift_fault {act : IO α} {next : α → Transport β} {s t error}
    (bad : act s = .error error t) : (liftM act >>= next : Transport β).run s = .error error t := by
  change EST.bind (EST.bind act _) (ExceptT.bindCont next) s = _
  simp only [EST.bind, bad]

private theorem liftUnit_ne_refusal {act : IO Unit} {s t f} (bad : (liftM act : Transport Unit).run s = .ok (.error f) t) : False := by
  change EST.bind act _ s = _ at bad
  cases h : act s <;> simp only [EST.bind, h] at bad <;> cases bad

private theorem inspectExchanges_operational {p blake capture rounds noteJob rows result s t f}
    (bad : ((authorizeExchanges p blake capture rounds noteJob rows).inspect result).run s = .ok (.error f) t) :
    f = .provider := by
  have exhausted {u t f} (bad : (do unless ← liftM capture.exhausted do throw Failure.provider : Transport Unit).run u =
      .ok (.error f) t) : f = .provider := by
    cases read : capture.exhausted u with
    | error err v => rw [transport_lift_fault read] at bad; cases bad
    | ok b v =>
      rw [transport_lift_at read] at bad
      cases b <;> cases bad
      rfl
  unfold authorizeExchanges at bad
  change (do
    if ← liftM capture.replayMismatch then throw Failure.provider
    match result with
    | .ok _ | .error (.scriptExecution (.script ..)) => unless ← liftM capture.exhausted do throw Failure.provider
    | .error (.historyTransport e) => liftM (p.history.retireRejectedStream e)
    | _ => pure () : Transport Unit).run s = _ at bad
  cases read : capture.replayMismatch s with
  | error err v => rw [transport_lift_fault read] at bad; cases bad
  | ok b v =>
    rw [transport_lift_at read] at bad
    cases b
    · cases result with
      | ok _ => exact exhausted bad
      | error error =>
        cases error with
        | scriptExecution e => cases e <;> first | exact exhausted bad | cases bad
        | historyTransport => exact (liftUnit_ne_refusal bad).elim
        | _ => cases bad
    · cases bad
      rfl

private theorem coreInspector {p job blake scope rows calls}
    (ran : Returns (authorizeCore p job blake scope rows) calls) :
    ∀ result s t f, (calls.val.inspect result).run s = .ok (.error f) t → f = .provider := by
  unfold authorizeCore at ran
  obtain ⟨_,_,ran⟩ := transport_bind ran
  obtain ⟨note,_,ran⟩ := transport_bind ran
  cases note with
  | error => exact (WorkerPreparation.transport_refused ran).elim
  | ok noteJob =>
    obtain ⟨sapling,_,ran⟩ := transport_bind ran
    cases sapling with
    | error => exact (WorkerPreparation.transport_refused ran).elim
    | ok saplingJob =>
      dsimp only at ran
      split at ran
      · obtain ⟨_,_,ran⟩ := transport_bind ran
        cases challenge : p.scriptChallenge with
        | none =>
          simp only [challenge] at ran
          obtain ⟨_,_,ran⟩ := transport_bind ran
          split at ran
          · obtain ⟨_,refused,_⟩ := transport_bind ran
            exact (WorkerPreparation.transport_refused refused).elim
          · obtain ⟨_,_,ran⟩ := transport_bind ran
            cases pure_returns ran
            exact fun _ _ _ _ => inspectExchanges_operational
        | some challenge =>
          simp only [challenge] at ran
          obtain ⟨_,_,ran⟩ := transport_bind ran
          obtain ⟨_,_,ran⟩ := transport_bind ran
          obtain ⟨_,_,ran⟩ := transport_bind ran
          split at ran
          · obtain ⟨_,refused,_⟩ := transport_bind ran
            exact (WorkerPreparation.transport_refused refused).elim
          · obtain ⟨_,_,ran⟩ := transport_bind ran
            cases pure_returns ran
            exact fun _ _ _ _ => inspectExchanges_operational
      · obtain ⟨_,refused,_⟩ := transport_bind ran
        exact (WorkerPreparation.transport_refused refused).elim

/-- The selected inspector's only typed failure is a replay/provider fault;
an escaping IO fault is not a returned consensus diagnostic either. -/
theorem originalInspection_operational {check sdk p b scope calls}
    (selected : LocalSelection check (.local sdk) p) (issued : Returned (backend p) b)
    (ran : Returns ((configured p false false b).authorize scope []) calls)
    {result s t f} (bad : (calls.inspect result).run s = .ok (.error f) t) : f = .provider := by
  have trees : p.state.trees = true := by rw [selected.state]; rfl
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, trees]
  have owner : p.proofRoute.enabled = true := p.proofRoute.enabled_of_phgr (by
    rw [selected.phgr]; exact fun h => JoinSplitPlan.Groth16Mode.noConfusion h)
  rw [configuredCall] at ran
  obtain ⟨other,rows,returned,rfl⟩ := WorkerPreparation.woven_returned enabled (selectedState_returned ran)
  have verdicts : p.state.verdicts = true := by rw [selected.state]; rfl
  simp only [stateExchanges, trees, verdicts, ite_true] at bad
  obtain ⟨base,route,core⟩ := backend_core issued
  rw [route] at returned
  obtain ⟨_, raw, _, rawAt, sealed⟩ := withSproutGroth16_returned owner returned
  rw [core] at rawAt
  obtain ⟨original,origin,exactCalls⟩ := transport_bind rawAt
  cases pure_returns exactCalls
  rw [sealed] at bad
  unfold sealSproutProofSchedule at bad
  split at bad
  · exact coreInspector origin _ _ _ _ bad
  · cases result
    · exact coreInspector origin _ _ _ _ bad
    · cases bad
      rfl

end Zcash.Runtime.Historical.BranchProbe.LocalSource
