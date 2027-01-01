module

public import Zcash.Runtime.Historical.LocalRefusalDispatch
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerAuthorization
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

end Zcash.Runtime.Historical.BranchProbe
