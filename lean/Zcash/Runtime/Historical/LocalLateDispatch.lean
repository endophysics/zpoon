module

public import Zcash.Runtime.Historical.LocalRefusalDispatch
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem transportBind (act : Transport α) (next : α → Transport β) (s : World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

/-- The selected Sapling failure exits before the finisher's staged work or
inspection. The exact prefix is the real prepared, woven authorization. -/
theorem selected_sapling_error_at {p b c x scope ready token calls s t v keys error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true) (hasKeys : p.localSapling = some keys)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run t = .ok (.ok calls) v)
    (script : p.script.check calls.receipts = true)
    (failed : SaplingGroth16.checkLocal keys scope = .error error) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (localSaplingFailure (.authorization error)))) v := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  have finisher : (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
      (some ready)).run v = .ok (.ok (.error (.sapling error))) v := by
    rw [Ironwood.finishPreauthorizedM_eq token]
    simp [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, Ironwood.checkSapling, hasKeys, failed,
      Except.mapError, Except.map]
    rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts t = _ at supplied
  change Ironwood.finishPreauthorizedM (m := Transport) _ _ _ _ _ _ _ _ _ _ _ _ _ v = _ at finisher
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, authorized, supplied, script, Bool.not_true, Bool.false_eq_true, finisher]
  rfl

/-- A reached final state refusal still inspects the exact captured
invocation. It never uses the success diagnostic or installs a child. -/
theorem selected_completion_error_at {p b c x scope ready token calls s t v w z error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run t = .ok (.ok calls) v)
    (script : p.script.check calls.receipts = true)
    (finished : (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
      (some ready)).run v = .ok (.ok (.error (.validation error))) w)
    (inspected : (calls.inspect (.error error)).run w = .ok (.ok ()) z) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (.finish error))) z := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  have mapped : actionFinishFailure p.actionMode p.localSapling.isSome scope calls.receipts error = .finish error := by
    rw [full]
    cases error <;> rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts t = _ at supplied
  change Ironwood.finishPreauthorizedM (m := Transport) _ _ _ _ _ _ _ _ _ _ _ _ _ v = _ at finished
  change calls.inspect (.error error) w = _ at inspected
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, authorized, supplied, script, Bool.not_true, Bool.false_eq_true,
    finished, inspected, mapped]
  rfl

open WorkerScriptReplay WorkerScriptCapture in
/-- A final state-rule refusal checks the actual clean mismatch flag but,
unlike a successful validator or a Script fault, does not ask for a second
replay-cursor read or consume a history-service refusal. -/
theorem completion_inspected {p fallback capture rounds noteJob rows live s reason}
    (cells : HistoricalCaptureCells live) (entry : Indexed cells capture capture.replies.size s) :
    TransportAt ((callsFor p fallback capture rounds noteJob rows).inspect (.error (.completion reason))) () s live := by
  obtain ⟨bad, t, readFlag, rfl, ready, _⟩ := WorkerScriptReplay.inspect cells entry
  refine ⟨t, ?_, ready⟩
  unfold callsFor authorizeExchanges
  refine WorkerScriptReplay.bindTransport (act := liftM capture.replayMismatch) (a := false) (t := t) ?_ ?_
  · exact WorkerAuthorization.liftIO_at readFlag
  · simp only [Bool.false_eq_true, ite_false]
    rfl

namespace LocalSource

/-- The exception-handler entry is determined by the actual dispatch.
In particular, a modeled refusal is a successful IO return, not a fault
requiring cleanup. This relation does not specify any semantic outcome. -/
inductive DispatchFault (p : Providers) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (s : World) : World → Prop where
  | issue {error u} : backend p s = .error error u → DispatchFault p realize c x s u
  | check {b t error u} : backend p s = .ok b t →
      (selectedChecker p (realize b) c x).run t = .error error u → DispatchFault p realize c x s u
  | report {b t v checked error u} : backend p s = .ok b t →
      (selectedChecker p (realize b) c x).run t = .ok (.ok (.ok checked)) v →
      reportAttempt p c checked v = .error error u → DispatchFault p realize c x s u

/-- History cleanup is the only escaping IO operation in the worker's
exception handler. Capacity and other modeled failures remain typed returns.
No successful issue, authorizer, checker, or diagnostic is assumed. -/
def DispatchCleanup (p : Providers) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (s : World) : Prop :=
  ∀ u, DispatchFault p realize c x s u → ∃ v, p.history.stop u = .ok () v

/-- A wholly local history owner can supply cleanup via one empty-session
swap. It need not assume any process operation or worker result succeeds. -/
theorem DispatchCleanup.ofEmptyHistory {p realize c x s}
    (empty : ∀ u, DispatchFault p realize c x s u →
      ∃ v, (p.history.session.swap none : BaseIO (Option History.Session)) u = .mk none v) :
    DispatchCleanup p realize c x s := by
  intro u reached
  obtain ⟨v, swapped⟩ := empty u reached
  have lifted : (p.history.session.swap none : IO (Option History.Session)) u = .ok none v := by
    change BaseIO.toEIO (p.history.session.swap none : BaseIO (Option History.Session)) u = _
    unfold BaseIO.toEIO
    rw [swapped]
  refine ⟨v, ?_⟩
  simp only [History.Backend.stop, bind, instMonadEIO._aux_13, EST.bind, lifted]
  rfl

private theorem treeRetires (p : NoteTree.Backend) (s : World) :
    ∃ t, p.retire s = .ok () t := by
  unfold NoteTree.Backend.retire
  cases h : p.stop s with
  | ok _ t => exact ⟨t, by simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      instMonadExceptOfEIO._aux_3, EST.tryCatch, h]⟩
  | error _ t => exact ⟨t, by simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      instMonadExceptOfEIO._aux_3, EST.tryCatch, h]; rfl⟩

set_option maxHeartbeats 600000 in
/-- Totality of the actual worker dispatch, including typed operational
returns, with only reached exception cleanup as a host premise. The proof
eliminates the returns of the existing worker stages; it runs no substitute
validator and does not assume that any particular stage succeeds. -/
theorem attempt_returns {p limit realize c x s}
    (cleanup : DispatchCleanup p realize c x s) :
    ∃ out t, attemptWith p limit realize c x s = .ok out t := by
  by_cases room : c.generation < limit
  · cases era : p.rejectsNextEra c.active.state with
    | true => exact ⟨_, s, by simp only [attemptWith_unsupportedEra room era]; rfl⟩
    | false =>
      have recovered (u : World) (fault : DispatchFault p realize c x s u) :
          ∃ v w z, p.history.stop u = .ok () v ∧ p.note.retire v = .ok () w ∧
            p.sapling.retire w = .ok () z := by
        obtain ⟨v,a⟩ := cleanup u fault
        obtain ⟨w,b⟩ := treeRetires p.note v
        obtain ⟨z,d⟩ := treeRetires p.sapling w
        exact ⟨v,w,z,a,b,d⟩
      cases issued : backend p s with
      | error e u =>
        obtain ⟨v,w,z,a,b,d⟩ := recovered u (.issue issued)
        exact ⟨.error .provider,z,by
          simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
            bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
            instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, a,b,d, EarlyReturn.runK, EarlyReturnT.return]
          rfl⟩
      | ok backend u =>
        cases checked : (selectedChecker p (realize backend) c x).run u with
        | error e v =>
          obtain ⟨w,y,z,a,b,d⟩ := recovered v (.check issued checked)
          exact ⟨.error .provider,z,by
            simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
              bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
              instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, a,b,d,
              EarlyReturn.runK, EarlyReturnT.return]
            rfl⟩
        | ok result v =>
          cases result with
          | error f =>
            exact ⟨.error f,v,local_refusal_at room era issued (.inl checked)⟩
          | ok result =>
            cases result with
            | error f =>
              exact ⟨.error f,v,local_refusal_at room era issued (.inr checked)⟩
            | ok result =>
              cases reported : reportAttempt p c result v with
              | ok _ w => exact ⟨.ok result,w,attempt_at room era issued checked reported⟩
              | error e w =>
                obtain ⟨y,z,last,a,b,d⟩ := recovered w (.report issued checked reported)
                exact ⟨.error .provider,last,by
                  simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
                    bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
                    instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, reported, a,b,d,
                    EarlyReturn.runK, EarlyReturnT.return]
                  rfl⟩
  · exact ⟨.error .attemptBudget,s,by simp only [attemptWith, Nat.le_of_not_gt room, ↓reduceIte]; rfl⟩

end LocalSource

end Zcash.Runtime.Historical.BranchProbe
