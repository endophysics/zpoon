module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Validation.Historical.Ironwood.LocalFinishProofs
import all Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import Zcash.Runtime.Historical.BranchStagedIO
public import Zcash.Runtime.Historical.BranchIO
public import Zcash.Validation.Historical.Ironwood.LocalFinishProofs
public import Zcash.Validation.Historical.LocalStateCompletion

public section

namespace Zcash.Runtime.Historical.RedJubjub

open MixedBlockProbe Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation (Accepted SproutReady)
open Zcash.Validation.Historical.Ironwood (Finished ProofMode)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Runtime.Historical.BranchProbe (Returned returned_bind)

private abbrev Returns (step : Transport α) (value : α) : Prop := Returned step.run (.ok value)

private theorem transportBind {x : Transport α} {f : α → Transport β} {b : β}
    (r : Returns (x >>= f) b) : ∃ a, Returns x a ∧ Returns (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind (x := x.run) r
  cases a with
  | error => cases rest
  | ok a => exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

private theorem transportAssoc (x : Transport α) (f : α → Transport β) (g : β → Transport γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  change ((x >>= f) >>= g).run = (x >>= fun a => f a >>= g).run
  funext s
  change EST.bind (EST.bind x.run (ExceptT.bindCont f)) (ExceptT.bindCont g) s =
    EST.bind x.run (ExceptT.bindCont fun a => f a >>= g) s
  unfold EST.bind
  cases x.run s with
  | error => rfl
  | ok a _ => cases a <;> rfl

private theorem transportPure {a b : α} (r : Returns (pure a) b) : a = b := by
  obtain ⟨_,_,r⟩ := r
  exact Except.ok.inj (EST.Out.ok.inj r).1

private theorem transportThrow {e : Refusal} {b : α} (r : Returns (throw e) b) : False := by
  obtain ⟨_,_,r⟩ := r
  cases r

private theorem liftRefusal_return {r : Except Refusal α} {a : α} (run : Returns (liftRefusal r) a) : r = .ok a := by
  obtain ⟨_,_,run⟩ := run
  exact (EST.Out.ok.inj run).1

private theorem mapLiftRefusal_return {r : Except ε α} {f : ε → Refusal} {a : α}
    (run : Returns (liftRefusal (r.mapError f)) a) : r = .ok a := by
  have same := liftRefusal_return run
  cases r with
  | error => cases same
  | ok => exact congrArg Except.ok (Except.ok.inj same)

private theorem stageBind {x : Transport (Except ε α)} {f : α → ExceptT ε Transport β} {b : β}
    (r : Returns ((ExceptT.mk x >>= f).run) (.ok b)) :
    ∃ a, Returns x (.ok a) ∧ Returns (f a).run (.ok b) := by
  obtain ⟨a,issued,resumed⟩ := transportBind r
  cases a with
  | error e => cases transportPure resumed
  | ok a => exact ⟨a,issued,resumed⟩

private theorem stageMap {x : Transport α} {f : α → β} {b : β} (r : Returns (f <$> x) b) :
    ∃ a, Returns x a ∧ f a = b := by
  obtain ⟨a,got,finished⟩ := transportBind (f := fun a => pure (f a)) r
  exact ⟨a,got,transportPure finished⟩

private theorem returnedOfExcept {e : Except String α} {a : α} (r : Returned (IO.ofExcept e) a) : e = .ok a := by
  obtain ⟨_,_,r⟩ := r
  cases e with
  | error => cases r
  | ok v => exact congrArg Except.ok (EST.Out.ok.inj r).1

private theorem returnedPure {a b : α} {s t}
    (r : (pure a : IO α) s = .ok b t) : a = b := (EST.Out.ok.inj r).1

private theorem returnedStep {x : IO α} {f : α → IO β} {b}
    (r : Returned (x >>= f) b) : ∃ a, Returned x a ∧ Returned (f a) b := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨a,w,first,rest⟩ := returned_bind r
  exact ⟨a,⟨s,w,first⟩,⟨w,t,rest⟩⟩

private theorem gate_returned {check mode keys send history notes sapling job noteJob scope receipts sprout}
    {token : Ironwood.Preauthorized check mode scope}
    {out : Finished check}
    (ran : Returns ((useLocal check mode keys).staged send history notes sapling job noteJob scope token receipts sprout)
      (.ok out)) :
    Returns (Ironwood.finishLocalProofsM check mode keys send history notes sapling job noteJob scope receipts sprout)
      (.ok out) := by
  unfold useLocal at ran
  dsimp only at ran
  rw [Ironwood.finishPreauthorizedM_eq] at ran
  obtain ⟨value,run,done⟩ := transportBind ran
  cases value with
  | error e =>
    cases e with
    | validation => cases transportPure done
    | sapling e => cases e <;> exact (transportThrow done).elim
    | action => exact (transportThrow done).elim
  | ok v =>
    cases Except.ok.inj (transportPure done)
    exact run

private theorem stagedChecks {check mode keys send history notes sapling job noteJob scope receipts sprout}
    {out : Finished check}
    (ran : Returns (Ironwood.finishLocalProofsM check mode keys send history notes sapling job noteJob scope receipts sprout)
      (.ok out)) :
    ∃ bound, Returns (MixedBlockValidation.finishBoundM (mode.receiptMode keys.isSome) send history notes sapling
      job noteJob scope receipts sprout) (.ok bound) ∧ bound.val = out.result ∧
      out.result.checked.scope = scope ∧ out.SaplingChecked keys ∧ out.ActionChecked mode := by
  cases s : Ironwood.checkSapling keys scope with
  | error => simp only [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, s] at ran; cases transportPure ran
  | ok si =>
    cases a : Ironwood.checkAction check mode scope with
    | error => simp only [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, s, a] at ran; cases transportPure ran
    | ok ai =>
      cases g : Ironwood.sproutGuard (mode.receiptMode keys.isSome) scope receipts sprout with
      | error => simp only [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, s, a, g] at ran; cases transportPure ran
      | ok u =>
        cases u
        simp only [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, s, a, g] at ran
        obtain ⟨result,issued,joined⟩ := stageMap ran
        cases result with
        | error e => simp [Ironwood.complete, Except.bind, Except.mapError, bind] at joined
        | ok bound =>
          obtain ⟨same,scopeEq,ss,aa⟩ := Ironwood.complete_success s a joined
          exact ⟨bound,issued,Except.ok.inj same,scopeEq,ss,aa⟩

/-- The state installed by the live selected stage has the selected exact
receipt schedule. This is a shape and occurrence association, not a claim
that the process supplying the frame performed every native operation. -/
structure CheckedFinish {check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict}
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (scope : MixedBlockValidation.Prepared)
    (out : Finished check) : Prop where
  scope_eq : out.result.checked.scope = scope
  sapling : out.SaplingChecked keys
  action : out.ActionChecked mode
  receipts : ExactNativeReceiptShapes out.result.prepared
    ((mode.receiptMode keys.isSome).jobs out.result.checked.scope) out.result.receipts

private theorem boundReceipts {mode send history notes sapling job noteJob scope receipts sprout bound}
    (ran : Returns (MixedBlockValidation.finishBoundM mode send history notes sapling job noteJob scope receipts sprout)
      (.ok bound)) :
    bound.val.receipts = receipts ∧ ExactNativeReceiptShapes scope.prepared (mode.jobs scope) receipts := by
  unfold MixedBlockValidation.finishBoundM at ran
  obtain ⟨checked,_,ran⟩ := stageBind ran
  obtain ⟨tree,_,ran⟩ := stageBind ran
  obtain ⟨computed,_,ran⟩ := stageBind ran
  obtain ⟨notes,planned,ran⟩ := stageBind ran
  obtain ⟨modern,_,ran⟩ := stageBind ran
  obtain ⟨scripts,_,ran⟩ := stageBind ran
  obtain ⟨v4,_,ran⟩ := stageBind ran
  obtain ⟨js,_,ran⟩ := stageBind ran
  obtain ⟨built,_,ran⟩ := stageBind ran
  obtain ⟨modern,_,ran⟩ := stageBind ran
  obtain ⟨compared,_,ran⟩ := stageBind ran
  obtain ⟨completed,_,ran⟩ := stageBind ran
  obtain ⟨parent,_,ran⟩ := stageBind ran
  obtain ⟨next,_,ran⟩ := stageBind ran
  obtain ⟨installed,_,ran⟩ := stageBind ran
  obtain ⟨after,_,ran⟩ := stageBind ran
  cases Except.ok.inj (transportPure ran)
  have folded := (MixedBlockValidation.planNotesFor_success (transportPure planned)).2.2.1
  have rows := (CheckedHistory.readCompletionFor_ok folded).2
  exact ⟨rfl, (completeReceipts_success_source_completion _ _ _ _ _ rows).exactShapes⟩

-- These are the individual operations of `finish`. The return trace below
-- identifies them by definitional equality, including the selected Script run.
private def captureScript (trees : TreeBackends) (job : Nat) (scope : MixedBlockValidation.Prepared)
    (jobs : List Job) (rows : List Receipt) (concrete localSha : Bool) (profile : ScriptLocal.Profile) :
    Transport ScriptTrace.Capture := ExceptT.mk do
  try
    return .ok (← ScriptTrace.capture trees.note.path job scope.commitments.projection scope.prepared
      rows concrete localSha profile jobs)
  catch e =>
    let kind := if e.toString.contains "script-backend resource:" then "resource" else "provider"
    return .error (plain (kind, "script-exchange"))

private def selectScript (trees : TreeBackends) (job : Nat) (challenge : Option String)
    (concrete localSha : Bool) (profile : ScriptLocal.Profile) (run : ScriptTrace.Capture) :
    Transport (ScriptTrace.Capture × List Receipt) := do
  match challenge with
  | none => pure (run, run.receipts)
  | some name =>
    if localSha && (name == "sha-event" || name == "sha-signing") then
      pure (run, ← liftM (ScriptTrace.challengeSha name run.receipts))
    else if profile.enabled && !name.startsWith "replay-" then
      pure (run, ← liftM (ScriptTrace.challenge name run.receipts))
    else if concrete then
      pure (← liftM (run.challengeReplay name), run.receipts)
    else if name.startsWith "old-" then
      pure (run, ← liftM (challengeOld trees.note.path job name run.receipts))
    else
      pure (run, ← liftM (ScriptTrace.challenge name run.receipts))

private abbrev NoteCapture := IO.Ref Lean.Json × IO.Ref (List (NoteTreeStaged.Request × NoteTreeStaged.Reply)) ×
  SaplingTreePureReplay.Recorder

private def captureNotes (report : Option (IO.Ref Lean.Json)) (replay : Option SaplingTreePureReplay.Recorder) :
    Transport (Option NoteCapture) :=
  report.mapM fun out => do
    let notes ← IO.mkRef ([] : List (NoteTreeStaged.Request × NoteTreeStaged.Reply))
    let recorder ← match replay with
      | some recorder => pure recorder
      | none => SaplingTreePureReplay.create
    pure (out, notes, recorder)

private def finishBlake (concrete : Bool) (replay : Option SaplingTreePureReplay.Recorder)
    (run : ScriptTrace.Capture)
    (send : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (batch : List Blake2b256.Batch.Request) : Transport (List Blake2b256.Batch.Reply) := do
  let replies ← run.exchange send batch
  if !concrete then
    if let some recorder := replay then
      liftM (SaplingTreePureReplay.recordBlake recorder replies)
  pure replies

private def finishHistory (backend : History.Backend) (rounds : IO.Ref (Array Lean.Json))
    (localNotes : Option LocalNotes)
    (concrete : Bool) (replay : Option SaplingTreePureReplay.Recorder)
    (call : HashCall) (request : Blake2b256.Batch.Request) :
    Transport (Except HistoryStaged.Error (List Blake2b256.Batch.Reply)) := ExceptT.mk do
  let selected := if concrete || localNotes.any (·.localHistory) then History.concreteExchange else backend.exchange
  let response ← selected rounds call request
  if !concrete then
    if let .ok replies := response then
      if let some recorder := replay then SaplingTreePureReplay.recordBlake recorder replies
  return .ok response

private def finishNotes (trees : TreeBackends) (rounds : IO.Ref (Array Lean.Json))
    (localNotes : Option LocalNotes) (replay : Option SaplingTreePureReplay.Recorder)
    (capture : Option NoteCapture)
    (request : NoteTreeStaged.Request) : Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)) := do
  let response ← match localNotes with
    | some route => route.exchange rounds request
    | none => liftM (trees.note.exchange (some rounds) request)
  if let .ok replies := response then
    if localNotes.isNone then
      if let some recorder := replay then
        liftM (SaplingTreePureReplay.recordNote recorder request replies)
    if let some (_, notes, _) := capture then
      if let [reply] := replies then liftM (notes.modify ((request, reply) :: ·) : IO Unit)
  return response

private def finishSapling (trees : TreeBackends)
    (localSapling : Option (LocalSapling × IO.Ref (Array Lean.Json)))
    (replay : Option SaplingTreePureReplay.Recorder) (request : SaplingTreeStaged.Request) :
    Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)) := ExceptT.mk do
  match localSapling with
  | some (route, _) => return .ok (← route.exchange trees.saplingTrace request)
  | none =>
    let response ← SaplingTree.exchange trees.sapling (some trees.saplingTrace) request
    if let .ok replies := response then
      if let some recorder := replay then SaplingTreePureReplay.recordSapling recorder request replies
    return .ok response

set_option maxHeartbeats 1600000 in
private theorem finish_returned {route backend trees rounds noteRounds send job scope jobs rows
    challenge report recorder concrete localSha auth localNotes localSapling recovery profile sprout}
    {token : ReadyFor route scope} {out : FinishedBy (route.map Prod.fst)}
    (ran : Returns (finish backend trees rounds noteRounds send job scope jobs rows challenge report recorder
      concrete localSha auth localNotes localSapling recovery profile sprout route token) out) :
    ∃ capture captured selected noteJob,
      Returns (captureNotes report recorder) capture ∧
      Returns (captureScript trees job scope jobs rows concrete localSha profile) captured ∧
      Returns (selectScript trees job challenge concrete localSha profile captured) selected ∧
      Returns (match auth with | some verify => verify selected.2 | none => pure none) none ∧
      Returns (finishSelected (finishBlake concrete recorder selected.1 send)
        (finishHistory backend rounds localNotes concrete recorder) (finishNotes trees noteRounds localNotes recorder capture)
        (finishSapling trees localSapling (recorder.orElse fun _ => capture.map (·.2.2)))
        job noteJob scope selected.2 sprout route token) (.ok out) := by
  unfold finish at ran
  obtain ⟨_,_,ran⟩ := transportBind ran -- reset the readback
  obtain ⟨capture,captureRan,ran⟩ := transportBind (x := captureNotes report recorder) ran
  obtain ⟨_,_,ran⟩ := transportBind ran -- allocate note-tree job
  obtain ⟨noteJob,_,ran⟩ := transportBind ran
  extract_lets afterScript afterJob at ran
  have synced : Returns (afterJob ()) out := by
    split at ran
    · obtain ⟨_,_,ran⟩ := transportBind ran
      obtain ⟨_,_,ran⟩ := transportBind ran
      split at ran
      · exact ran
      · obtain ⟨_,bad,_⟩ := transportBind ran
        exact (transportThrow bad).elim
    · exact ran
  clear ran
  dsimp (config := { zeta := false }) only [afterJob] at synced
  obtain ⟨captured,capturing,ran⟩ :=
    transportBind (x := captureScript trees job scope jobs rows concrete localSha profile) synced
  have selecting : Returns (selectScript trees job challenge concrete localSha profile captured >>= afterScript) out := by
    cases challenge with
    | none => exact ran
    | some name =>
      by_cases sh : (localSha && (name == "sha-event" || name == "sha-signing")) = true
      · simpa only [selectScript, sh, ↓reduceIte, transportAssoc] using ran
      by_cases p : (profile.enabled && !name.startsWith "replay-") = true
      · simpa only [selectScript, sh, p, Bool.false_eq_true, ↓reduceIte, transportAssoc] using ran
      by_cases c : concrete = true
      · simpa only [selectScript, sh, p, c, Bool.false_eq_true, ↓reduceIte, transportAssoc] using ran
      by_cases old : name.startsWith "old-" = true <;>
        simpa only [selectScript, sh, p, c, old, Bool.false_eq_true, ↓reduceIte, transportAssoc] using ran
  obtain ⟨⟨run,checked⟩,selecting,ran⟩ := transportBind selecting
  clear synced
  dsimp (config := { zeta := false }) only [afterScript] at ran
  extract_lets recorded postflight finishBody detail afterAuth at ran
  have authorized : ∃ later, Returns (match auth with | some verify => verify checked | none => pure none) later ∧
      Returns (afterAuth later) out := by
    cases auth
    all_goals
      obtain ⟨_,entered,ran⟩ := transportBind ran
      exact ⟨_,entered,ran⟩
  have postflight_ok (result) (ran : Returns (postflight result) out) : result = .ok out := by
    cases result <;> dsimp only [postflight] at ran
    all_goals
      repeat' first
        | solve
          | exact mapLiftRefusal_return ran
          | exact (transportThrow ran).elim
        | split at ran
        | obtain ⟨_,_,ran⟩ := transportBind ran
  obtain ⟨later,authorized,ran⟩ := authorized
  dsimp (config := { zeta := false }) only [afterAuth] at ran
  have reached : later = none ∧ Returns (finishBody ()) out := by
    clear_value finishBody postflight
    cases later <;>
      repeat' first
        | solve
          | exact ⟨rfl, ran⟩
          | cases postflight_ok (.error _) ran
          | obtain ⟨_,bad,_⟩ := transportBind ran; exact (transportThrow bad).elim
        | split at ran
        | obtain ⟨_,_,ran⟩ := transportBind ran
        | dsimp only at ran
  obtain ⟨rfl,reached⟩ := reached
  dsimp (config := { zeta := false }) only [finishBody] at reached
  obtain ⟨result,finished,ran⟩ := transportBind reached
  cases postflight_ok result ran
  exact ⟨capture, captured, (run, checked), noteJob, captureRan, capturing, selecting, authorized, finished⟩

private theorem selectedLocal_returned {check mode keys send history notes sapling job noteJob scope rows sprout readback}
    {token : Ironwood.Preauthorized check mode scope} {out : Finished check}
    (ran : Returns (finishSelected send history notes sapling job noteJob scope rows sprout
      (some (useLocal check mode keys, readback)) token) (.ok out)) :
    Returns (Ironwood.finishLocalProofsM check mode keys send history notes sapling job noteJob scope rows sprout)
      (.ok out) := by
  obtain ⟨step,execution,done⟩ := transportBind ran
  cases step with
  | error e => cases transportPure done
  | ok staged =>
    obtain ⟨_,_,done⟩ := transportBind done
    cases Except.ok.inj (transportPure done)
    exact gate_returned execution

private theorem selectedNative_returned {send history notes sapling job noteJob scope rows sprout out}
    (ran : Returns (finishSelected send history notes sapling job noteJob scope rows sprout none ()) (.ok out)) :
    Returns (MixedBlockValidation.finishForM .native send history notes sapling job noteJob scope rows sprout)
      (.ok out) := by
  cases sprout with
  | none => exact ran
  | some ready =>
    simp only [finishSelected, MixedBlockValidation.finishSproutM] at ran
    split at ran
    · cases transportPure ran
    · exact ran

private theorem finish_checked {check mode keys backend trees rounds noteRounds send job scope jobs rows
    challenge report recorder concrete localSha auth localNotes localSapling recovery profile sprout readback token}
    {out : Finished check}
    (ran : Returns (finish backend trees rounds noteRounds send job scope jobs rows challenge report recorder
      concrete localSha auth localNotes localSapling recovery profile sprout (some (useLocal check mode keys, readback)) token)
      out) :
    CheckedFinish mode keys scope out := by
  obtain ⟨_,_,_,_,_,_,_,_,done⟩ := finish_returned ran
  obtain ⟨bound,accepted,same,scopeEq,ss,aa⟩ := stagedChecks (selectedLocal_returned done)
  obtain ⟨returned,shapes⟩ := boundReceipts accepted
  refine ⟨scopeEq,ss,aa,?_⟩
  simpa only [MixedBlockValidation.Accepted.prepared, ← same, bound.property, returned] using shapes

private def ReplayAgrees (staged direct : Accepted) : Prop :=
  sameCompletion direct.completion staged.completion = true ∧
  sameStateFields direct.after staged.after = true ∧ (direct.checked.combined == staged.checked.combined) = true

private theorem compareAccepted_returned {staged direct observation}
    (ran : Returned (compareAccepted staged direct) observation) : ReplayAgrees staged direct := by
  unfold compareAccepted at ran
  obtain ⟨s,t,ran⟩ := ran
  by_cases same : (sameCompletion direct.completion staged.completion &&
      sameStateFields direct.after staged.after && direct.checked.combined == staged.checked.combined) = true
  · simpa only [ReplayAgrees, Bool.and_eq_true, and_assoc] using same
  · simp only [same] at ran
    cases ran

private theorem replay_returned {check mode keys inputs before cursor received a}
    {out direct : Finished check} {observation}
    (ran : Returned (replayLocal (useLocal check mode keys) inputs before cursor received a out)
      (direct,observation)) :
    ReplayAgrees out.result direct.result ∧
    ∃ hash sinsemilla pedersen scope sprout,
      Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen scope out.result.receipts sprout = .ok direct := by
  unfold replayLocal at ran
  cases rec : inputs.recorder with
  | none => obtain ⟨s,t,ran⟩ := ran; simp only [rec] at ran; cases ran
  | some recorder =>
    simp only [rec] at ran
    obtain ⟨_,_,ran⟩ := returnedStep ran
    obtain ⟨⟨observed,sinsemilla,pedersen⟩,_,ran⟩ := returnedStep ran
    let hash := if inputs.concrete then Blake2b256.Model.hash else observed
    have suffix (scope : MixedBlockValidation.Prepared) (sprout : Option (SproutReady scope))
        (ran : Returned (do
          let pureFinished ← IO.ofExcept (((useLocal check mode keys).replay hash sinsemilla pedersen scope
            out.result.receipts sprout).mapError ("pure finish replay: " ++ ·))
          let observation ← compareAccepted out.result pureFinished.result
          pure (pureFinished, observation)) (direct,observation)) :
        ReplayAgrees out.result direct.result ∧
        ∃ (s : MixedBlockValidation.Prepared) (ready : Option (SproutReady s)),
          Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen s out.result.receipts ready = .ok direct := by
      obtain ⟨replayed,checked,ran⟩ := returnedStep ran
      obtain ⟨report,compared,ran⟩ := returnedStep ran
      obtain ⟨_,_,ran⟩ := ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returnedPure ran)
      refine ⟨compareAccepted_returned compared, scope, sprout, ?_⟩
      have ran := returnedOfExcept checked
      unfold useLocal at ran
      cases pureDone : Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen scope out.result.receipts sprout with
      | error e => simp [pureDone, Except.mapError] at ran
      | ok o => exact congrArg Except.ok (Except.ok.inj (by simpa only [pureDone, Except.mapError] using ran))
    have replayed : ReplayAgrees out.result direct.result ∧
        ∃ (s : MixedBlockValidation.Prepared) (ready : Option (SproutReady s)),
          Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen s out.result.receipts ready = .ok direct := by
      by_cases concrete : inputs.concrete = true
      · simp only [concrete, ↓reduceIte] at ran
        have prep : ∃ (scope : MixedBlockValidation.Prepared) (ready : Option (SproutReady scope)),
          Returned (do
            let pureFinished ← IO.ofExcept (((useLocal check mode keys).replay Blake2b256.Model.hash sinsemilla pedersen
              scope out.result.receipts ready).mapError ("pure finish replay: " ++ ·))
            let observation ← compareAccepted out.result pureFinished.result
            pure (pureFinished, observation)) (direct,observation) := by
          cases sha : inputs.localSha <;> simp only [sha, ↓reduceIte] at ran
          · obtain ⟨_,_,ran⟩ := returnedStep ran
            obtain ⟨_,_,ran⟩ := returnedStep ran
            obtain ⟨scope,_,ran⟩ := returnedStep ran
            cases sprout : inputs.localSprout <;> simp only [sprout, ↓reduceIte] at ran
            all_goals
              obtain ⟨ready,_,ran⟩ := returnedStep ran
              exact ⟨scope,ready,ran⟩
          · obtain ⟨_,_,ran⟩ := returnedStep ran
            obtain ⟨scope,_,ran⟩ := returnedStep ran
            cases sprout : inputs.localSprout <;> simp only [sprout, ↓reduceIte] at ran
            all_goals
              obtain ⟨ready,_,ran⟩ := returnedStep ran
              exact ⟨scope,ready,ran⟩
        obtain ⟨scope,ready,ran⟩ := prep
        exact suffix scope ready (by simpa only [hash, concrete, ↓reduceIte] using ran)
      · simp only [concrete, Bool.false_eq_true, ↓reduceIte] at ran
        have hashEq : hash = observed := by simp [hash, concrete]
        rw [hashEq] at suffix ⊢
        exact suffix a.1 a.2.1 ran
    exact ⟨replayed.1, hash, sinsemilla, pedersen, replayed.2⟩

private def StageReturned {route} (admitted : Except Refusal Admission) (finish : Transport (FinishedBy route))
    (staged : Except Refusal (FinishedBy route)) : Prop :=
  match admitted with
  | .error e => staged = .error e
  | .ok _ => Returned finish.run staged

private theorem step_trace {route before cursor received started inputs admitted finish otherReplay step}
    (ran : Returned
      (checkedHistoryStep route before cursor received started inputs admitted finish otherReplay) step) :
    step.published = MixedBlockValidation.publishState before (step.staged.map FinishedBy.accepted) ∧
      StageReturned admitted finish step.staged ∧
      ∀ auth a out, (selection : route = some auth) → admitted = .ok a →
        step.staged = selection.symm ▸ (Except.ok out : Except Refusal (FinishedBy (some auth))) →
        ∃ direct observation, step.replayed = selection.symm ▸ (some direct : Option (FinishedBy (some auth))) ∧
          Returned (replayLocal auth inputs before cursor received a out) (direct, observation) := by
  unfold checkedHistoryStep at ran
  extract_lets afterStage at ran
  obtain ⟨staged,issued,ran⟩ :
      ∃ staged, (match admitted with
        | .error e => staged = .error e
        | .ok _ => Returned finish.run staged) ∧ Returned (afterStage staged) step := by
    cases admitted <;> (obtain ⟨staged,issued,done⟩ := returnedStep ran)
    · obtain ⟨_,_,issued⟩ := issued
      exact ⟨staged,(returnedPure issued).symm,done⟩
    · exact ⟨staged,issued,done⟩
  dsimp (config := { zeta := false }) only [afterStage] at ran
  obtain ⟨clock,_,ran⟩ := returnedStep ran
  extract_lets elapsed result replay publish finishStep at ran
  obtain ⟨direct,observation,total,checked,shape⟩ :
      ∃ direct observation total, Returned replay (direct,observation) ∧
        step = ⟨staged,direct,observation,MixedBlockValidation.publishState before result,elapsed,total⟩ := by
    split at ran
    · obtain ⟨⟨⟨direct,obs⟩,installed,total⟩,timed,ran⟩ := returnedStep ran
      dsimp only [completeTimed, publish] at timed
      obtain ⟨seen,checked,timed⟩ := returnedStep timed
      obtain ⟨posted,value,timed⟩ := returnedStep timed
      obtain ⟨_,_,timed⟩ := returnedStep timed
      obtain ⟨_,_,timed⟩ := timed
      obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj (returnedPure timed)
      obtain ⟨_,_,value⟩ := value
      cases returnedPure value
      obtain ⟨_,_,ran⟩ := ran
      exact ⟨direct,obs,_,checked,(returnedPure ran).symm⟩
    · obtain ⟨⟨direct,obs⟩,checked,ran⟩ := returnedStep ran
      obtain ⟨installed,value,ran⟩ := returnedStep ran
      obtain ⟨_,_,value⟩ := value
      cases returnedPure value
      obtain ⟨_,_,ran⟩ := ran
      exact ⟨direct,obs,_,checked,(returnedPure ran).symm⟩
  subst step
  refine ⟨rfl, ?_, ?_⟩
  · exact issued
  intro auth a out sel admission same
  cases sel
  cases admission
  dsimp only at same
  subst staged
  dsimp only [replay] at checked
  obtain ⟨_,_,checked⟩ := returnedStep checked
  obtain ⟨⟨exactReplay,reported⟩,performed,checked⟩ := returnedStep checked
  obtain ⟨_,_,checked⟩ := checked
  exact ⟨exactReplay,reported,(Prod.mk.inj (returnedPure checked)).1.symm,performed⟩

private structure LiveFrame where
  cursor : Zcash.Encoding.Fields.Cursor
  receivedAt : Nat
  started : Nat
  inputs : ReplayInputs
  preparation : Except Refusal MixedBlockValidation.Prepared
  wire : HistoryWire
  stateMode : LocalState.Mode
  access : HistoryAccess
  backend : History.Backend
  trees : TreeBackends
  rounds : IO.Ref (Array Lean.Json)
  noteRounds : IO.Ref (Array Lean.Json)
  exchange : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)
  job : Nat
  challenge : Option String
  report : Option (IO.Ref Lean.Json)
  localNotes : Option LocalNotes
  localSapling : Option (LocalSapling × IO.Ref (Array Lean.Json))
  recoveryKeys : Option (LocalRecoveryKeys × IO.Ref (Array Lean.Json × Array Lean.Json))
  script : ScriptLocal.Profile
  readback : IO.Ref AuthorizationReadback
  otherReplay : Except Refusal Accepted → IO (Option Lean.Json)

private def LiveFrame.admission (frame : LiveFrame) (route : LocalRoute) :
    Except Refusal (HistoryAdmission route frame.stateMode) :=
  let decoded := frame.wire.decode
  admitHistory frame.wire frame.stateMode frame.inputs.localSprout
    (scheduleHistory route frame.stateMode frame.preparation) decoded
    (frame.wire.equihash frame.preparation decoded)

private def LiveFrame.finish (frame : LiveFrame) {route : LocalRoute}
    (entry : HistoryAdmission route frame.stateMode) : Transport (FinishedBy (route.map Prod.fst)) :=
  let a := entry.admitted
  MixedBlockProbe.finish frame.backend frame.trees frame.rounds frame.noteRounds frame.exchange frame.job
    a.1 a.2.2.1 a.2.2.2 frame.challenge frame.report frame.inputs.recorder frame.inputs.concrete
    frame.inputs.localSha (frame.access.check frame.wire entry) frame.localNotes frame.localSapling
    frame.recoveryKeys frame.script a.2.1 route entry.token

private def LiveFrame.step (frame : LiveFrame) (route : LocalRoute) (before : State) :
    IO (HistoryStep (route.map Prod.fst)) :=
  let admission := frame.admission route
  checkedHistoryStep (route.map Prod.fst) before frame.cursor frame.receivedAt frame.started frame.inputs
    (admission.map HistoryAdmission.admitted)
    (match admission with
     | .error e => throw e
     | .ok entry => frame.finish entry)
    frame.otherReplay

/-- The selected history invocation carries the original cursor and wire
finalize object, its preparation and the actual live transports. Admission,
preauthorization, state production and the signature access guard are computed
by the same functions as the worker, not fields provided by the caller. -/
def HistoricalFrame := LiveFrame

private abbrev LiveResult (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) := HistoryStep (some (useLocal check mode keys))

/-- The state and both typed finisher results returned by the actor step. -/
def HistoricalResult := LiveResult

noncomputable def HistoricalResult.installed {check mode keys} (out : HistoricalResult check mode keys) : State :=
  (show LiveResult check mode keys from out).published

noncomputable def HistoricalResult.finished {check mode keys} (out : HistoricalResult check mode keys) : Option (Finished check) :=
  (show LiveResult check mode keys from out).staged.toOption

noncomputable def HistoricalResult.replay {check mode keys} (out : HistoricalResult check mode keys) : Option (Finished check) :=
  (show LiveResult check mode keys from out).replayed

def HistoricalFrame.original (frame : HistoricalFrame) (raw : ByteArray) : Prop :=
  (show LiveFrame from frame).cursor = ⟨raw, 0, raw.size⟩

/-- Receive time used for this frame's historical preparation. -/
noncomputable def HistoricalFrame.time (frame : HistoricalFrame) : Nat :=
  (show LiveFrame from frame).receivedAt

/-- Scope of the primitive/source contract for the exact preparation realized
by this frame. No local proof verdict, replay verdict or installed state is
assumed. `prepareBlock` is the underlying historical preparation, not a
second proof verifier. -/
def HistoricalFrame.prepared (frame : HistoricalFrame) (sha : Sha256.Interpretation)
    (hash : Blake2b256.Interpretation) (before : State) (scope : MixedBlockValidation.Prepared) : Prop :=
  let frame : LiveFrame := frame
  MixedBlockValidation.PreparedSource sha hash before frame.cursor frame.receivedAt scope ∧
    prepareBlock before scope.commitments.projection.block frame.receivedAt = .ok scope.prepared

/-- The selected specialization of the actual checked-history loop's
`checkedHistoryStep` and its actual `finish` stage. `useLocal` is the same
route value selected by `redjubjub_history`, including `.compare`. -/
noncomputable def historicalStep (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (mode : ProofMode) (keys : Option SaplingGroth16.Keys) (before : State) (frame : HistoricalFrame) :
    IO (HistoricalResult check mode keys) :=
  let f : LiveFrame := frame
  f.step (some (useLocal check mode keys, f.readback)) before

/-- The actual native-authorization step, including the state-only RedPallas
comparison actor. It does not install a dummy local authorization route. -/
def HistoricalStateOnlyResult := HistoryStep none

noncomputable def historicalStateOnlyStep (before : State) (frame : HistoricalFrame) :
    IO HistoricalStateOnlyResult :=
  (show LiveFrame from frame).step none before

noncomputable def HistoricalStateOnlyResult.installed (step : HistoricalStateOnlyResult) : State :=
  (show HistoryStep none from step).published

noncomputable def HistoricalStateOnlyResult.finished (step : HistoricalStateOnlyResult) : Option Accepted :=
  (show HistoryStep none from step).staged.toOption

def HistoricalFrame.admits (frame : HistoricalFrame) (scope : MixedBlockValidation.Prepared) : Prop :=
  (show LiveFrame from frame).preparation = .ok scope

noncomputable def HistoricalFrame.stateMode (frame : HistoricalFrame) : LocalState.Mode :=
  (show LiveFrame from frame).stateMode

/-- The original finalize object consumed by both receipt decoding and the
signature-attachment checks, before any normalization or state placement. -/
noncomputable def HistoricalFrame.finalize (frame : HistoricalFrame) : Lean.Json :=
  (show LiveFrame from frame).wire.finalize

def HistoricalFrame.wireRows (frame : HistoricalFrame) (rows : List Receipt) : Prop :=
  (show LiveFrame from frame).wire.decode = .ok rows

def HistoricalFrame.normalizedRows (frame : HistoricalFrame) (plan : LocalState.Plan)
    (original residual : List Receipt) : Prop :=
  (show LiveFrame from frame).wire.rows plan.scope plan.residualJobs original = .ok residual

/-- Primitive reply laws for the frame's installed path. The BLAKE law
covers the exact Script capture and selected challenge (including retained
signing batches); the tree laws include the frame's note capture for the
Script observer. These laws impose no success or native authorization verdict. -/
def HistoricalFrame.exchanges (frame : HistoricalFrame) (hash : Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) : Prop :=
  let f : LiveFrame := frame
  (∀ route (entry : HistoryAdmission route f.stateMode), f.admission route = .ok entry →
    let a := entry.admitted
    ∀ captured, Returns (captureScript f.trees f.job a.1 a.2.2.1 a.2.2.2
        f.inputs.concrete f.inputs.localSha f.script) captured →
    ∀ selected, Returns (selectScript f.trees f.job f.challenge f.inputs.concrete
        f.inputs.localSha f.script captured) selected →
    BranchStagedIO.BlakeReplies hash (finishBlake f.inputs.concrete f.inputs.recorder selected.1 f.exchange)) ∧
  BranchStagedIO.HistoryReplies hash (finishHistory f.backend f.rounds f.localNotes f.inputs.concrete f.inputs.recorder) ∧
  (∀ capture, Returns (captureNotes f.report f.inputs.recorder) capture →
    BranchStagedIO.NoteReplies sinsemilla (finishNotes f.trees f.noteRounds f.localNotes f.inputs.recorder capture) ∧
    BranchStagedIO.SaplingReplies pedersen
      (finishSapling f.trees f.localSapling (f.inputs.recorder.orElse fun _ => capture.map (·.2.2))))

private theorem schedule_source {route state prep entry}
    (ran : scheduleHistory route state prep = .ok entry) :
    prep = .ok entry.1 ∧ preauthorize entry.1 route = .ok entry.2.1 ∧
      entry.2.2 = (if state.enabled then
        (⟨state, historyReceiptMode route, entry.1⟩ : LocalState.Plan).residualJobs
        else (⟨state, historyReceiptMode route, entry.1⟩ : LocalState.Plan).jobs) := by
  cases ready : prep with
  | error => simp [scheduleHistory, ready, bind, Except.bind] at ran
  | ok scope =>
    cases auth : preauthorize scope route with
    | error => simp [scheduleHistory, ready, auth, bind, Except.bind] at ran
    | ok token =>
      simp only [scheduleHistory, ready, auth, bind, Except.bind, pure, Except.pure] at ran
      cases Except.ok.inj ran
      exact ⟨rfl, auth, rfl⟩

private theorem admission_source {frame : LiveFrame} {route entry} (ran : frame.admission route = .ok entry) :
    frame.preparation = .ok entry.admitted.1 ∧
      (frame.stateMode.enabled = true →
        let plan : LocalState.Plan := ⟨frame.stateMode, historyReceiptMode route, entry.admitted.1⟩
        ∃ (original residual : List Receipt) (packet : LocalState.Materialized plan),
          frame.wire.decode = .ok original ∧ frame.wire.rows plan.scope plan.residualJobs original = .ok residual ∧
          StateOperations.collect plan residual = .ok packet ∧ entry.packet = some packet ∧
          entry.admitted.2.2.2 = packet.receipts ∧
          (frame.stateMode.trees = true → entry.admitted.2.1 = packet.produced.sprout)) := by
  unfold LiveFrame.admission at ran
  cases hs : scheduleHistory route frame.stateMode frame.preparation with
  | error => simp [hs, admitHistory, bind, Except.bind] at ran
  | ok scheduled =>
    obtain ⟨scope, token, jobs⟩ := scheduled
    obtain ⟨prepared, _, schedule⟩ := schedule_source hs
    simp only [hs, admitHistory, bind, Except.bind] at ran
    cases decoded : frame.wire.decode with
    | error => simp [decoded, throw] at ran
    | ok original =>
      simp only [decoded] at ran
      split at ran
      · contradiction
      · generalize prepareHistorySprout frame.inputs.localSprout frame.stateMode scope = readyResult at ran
        cases readyResult with
        | error => contradiction
        | ok ready =>
          cases normalized : frame.wire.rows scope jobs original with
          | error => simp [normalized] at ran
          | ok residual =>
            simp only [normalized] at ran
            by_cases enabled : frame.stateMode.enabled = true
            · simp only [enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
              let plan : LocalState.Plan := ⟨frame.stateMode, historyReceiptMode route, scope⟩
              cases collected : StateOperations.collect plan residual with
              | error => simp [plan, collected, Except.mapError] at ran
              | ok packet =>
                simp only [show StateOperations.collect ⟨frame.stateMode, historyReceiptMode route, scope⟩
                  residual = .ok packet from collected, Except.mapError, pure, Except.pure] at ran
                cases Except.ok.inj ran
                have scheduledJobs : jobs = plan.residualJobs := by simpa [enabled, plan] using schedule
                refine ⟨prepared, fun _ => ⟨original, residual, packet, rfl, ?_, collected, rfl, rfl, ?_⟩⟩
                · exact scheduledJobs ▸ normalized
                · intro trees
                  simp [trees]
            · simp only [Bool.eq_false_iff.mpr enabled, Bool.not_false, ↓reduceIte, pure, Except.pure] at ran
              cases Except.ok.inj ran
              exact ⟨prepared, fun on => (enabled on).elim⟩

private theorem liveStep_returned {frame : LiveFrame} {route before step out}
    (ran : Returned (frame.step route before) step) (success : step.staged = .ok out) :
    step.published = (FinishedBy.accepted out).after ∧
      ∃ entry, frame.admission route = .ok entry ∧ Returns (frame.finish entry) out := by
  obtain ⟨published, issued, _⟩ := step_trace ran
  rw [success] at published issued
  refine ⟨published, ?_⟩
  generalize eq : frame.admission route = admitted at issued
  cases admitted with
  | error e => cases (show Except.ok out = .error e from issued)
  | ok entry => exact ⟨entry, rfl, issued⟩

private theorem staged_ok {check mode keys step out}
    (success : HistoricalResult.finished (check := check) (mode := mode) (keys := keys) step = some out) :
    (step : LiveResult check mode keys).staged = .ok out := by
  change (step : LiveResult check mode keys).staged.toOption = some out at success
  cases staged : (step : LiveResult check mode keys).staged with
  | error => simp [staged, Except.toOption] at success
  | ok accepted =>
    rw [staged] at success
    exact congrArg Except.ok (Option.some.inj success)

private theorem historyTruth (hash : Blake2b256.Interpretation) :
    ∀ call q r, BranchStagedIO.historyExchange hash call q = .ok r → Blake2b256.Batch.Truthful hash [q] r := by
  intro call q r eq
  cases Except.ok.inj eq
  exact Blake2b256.Batch.ideal_truthful _ _

private theorem noteTruth (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) :
    NoteTreeStaged.Truthful sinsemilla (NoteTreeStaged.idealExchange sinsemilla) := by
  intro q replies eq r mem _
  cases Except.ok.inj eq
  cases List.mem_singleton.mp mem
  rfl

private theorem treeTruth (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) :
    SaplingTreeStaged.Truthful pedersen (SaplingTreeStaged.idealExchange pedersen) := by
  intro q replies eq r mem _
  cases Except.ok.inj eq
  cases List.mem_singleton.mp mem
  rfl

private theorem historicalStep_finish_returned {check mode keys before frame step out hash sinsemilla pedersen}
    (ran : Returned (historicalStep check mode keys before frame) step) (success : step.finished = some out)
    (exchanges : frame.exchanges hash sinsemilla pedersen) :
    let f : LiveFrame := frame
    let route : LocalRoute := some (useLocal check mode keys, f.readback)
    step.installed = out.result.after ∧ ∃ entry rows,
      f.admission route = .ok entry ∧
      Returns (match f.access.check f.wire entry with | some verify => verify rows | none => pure none) none ∧
      Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen entry.admitted.1 rows entry.admitted.2.1 = .ok out := by
  let f : LiveFrame := frame
  let route : LocalRoute := some (useLocal check mode keys, f.readback)
  obtain ⟨published, entry, admitted, execution⟩ :=
    liveStep_returned (frame := f) (route := route) ran (staged_ok success)
  refine ⟨published, entry, ?_⟩
  obtain ⟨capture, captured, selected, noteJob, captureRan, capturing, selecting, authorized, actual⟩ :=
    finish_returned execution
  obtain ⟨blake, history, trees⟩ := exchanges
  obtain ⟨note, tree⟩ := trees capture captureRan
  have staged := BranchStagedIO.finishLocalProofs
    (blake route entry admitted captured capturing selected selecting) history note tree check mode keys
    f.job noteJob entry.admitted.1 selected.2 entry.admitted.2.1 out (selectedLocal_returned actual)
  exact ⟨selected.2, admitted, authorized, Ironwood.finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal hash)
    (Blake2b256.Batch.ideal_truthful _) (BranchStagedIO.historyExchange hash) (historyTruth hash)
    _ (noteTruth sinsemilla) _ (treeTruth pedersen) staged⟩

/-- The actual installed state comes from the same staged finisher and
admitted scope as `out`. The interpreted completion concerns that value,
not the separately checked replay result. -/
theorem historicalStep_installed {check mode keys before frame step out sha hash sinsemilla pedersen raw}
    (ran : Returned (historicalStep check mode keys before frame) step)
    (success : step.finished = some out)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (exchanges : frame.exchanges hash sinsemilla pedersen) :
    step.installed = out.result.after ∧
      out.Completed mode keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ frame.time := by
  obtain ⟨installed, entry, rows, admitted, _, done⟩ := historicalStep_finish_returned ran success exchanges
  obtain ⟨source, prepared⟩ := prepare entry.admitted.1 (admission_source admitted).1
  change (show LiveFrame from frame).cursor = ⟨raw, 0, raw.size⟩ at original
  rw [original] at source
  exact ⟨installed, Ironwood.finishLocalProofs_completed source prepared done⟩

/-- Read the original wire rows, deterministic placement, and final installed
packet from the worker. Script enrichment may change only the residual
native rows; no covered state result is supplied by its caller. -/
def HistoricalStatePlacement (frame : HistoricalFrame) (authorization : MixedBlockValidation.ReceiptMode)
    (result : Accepted) : Prop :=
  ∃ (scope : MixedBlockValidation.Prepared),
    let plan : LocalState.Plan := ⟨frame.stateMode, authorization, scope⟩
    ∃ (original residual : List Receipt) (admitted installed : LocalState.Materialized plan),
      frame.wireRows original ∧ frame.normalizedRows plan original residual ∧
      StateOperations.collect plan residual = .ok admitted ∧ installed.produced = admitted.produced ∧
      LocalState.Installed plan installed result

private theorem placed_of_finish {f : LiveFrame} {route entry rows hash sinsemilla pedersen out}
    (admitted : f.admission route = .ok entry) (enabled : f.stateMode.enabled = true)
    (authorized : Returns
      (match f.access.check f.wire entry with | some verify => verify rows | none => pure none) none)
    (done : MixedBlockValidation.finishFor (historyReceiptMode route) hash sinsemilla pedersen
      entry.admitted.1 rows entry.admitted.2.1 = .ok out) :
    HistoricalStatePlacement (show HistoricalFrame from f) (historyReceiptMode route) out := by
  obtain ⟨original, residual, packet, wire, normalized, collected, found, _, selected⟩ :=
    (admission_source admitted).2 enabled
  have passed : packet.checkEnriched rows = true := by
    simp only [HistoryAccess.check, found, Option.map_some] at authorized
    cases h : packet.checkEnriched rows with
    | true => rfl
    | false =>
      simp only [guardStateAuthorization, h, Bool.false_eq_true, ↓reduceIte] at authorized
      cases transportPure authorized
  obtain ⟨revisedResidual, revised, woven, revisedRows⟩ := packet.rebind passed
  let plan : LocalState.Plan := ⟨f.stateMode, historyReceiptMode route, entry.admitted.1⟩
  have made : plan.produce = .ok packet.produced := by
    change StateOperations.collect plan residual = .ok packet at collected
    unfold StateOperations.collect at collected
    cases producedOK : plan.produce with
    | error err => simp [producedOK, bind, Except.bind] at collected
    | ok produced =>
      simp only [producedOK, bind, Except.bind] at collected
      exact congrArg Except.ok (LocalState.Plan.materialize_source collected).1.symm
  refine ⟨entry.admitted.1, original, residual, packet, revised, wire, normalized, collected,
    (LocalState.Plan.materialize_source woven).1, LocalState.install_of_finish (blake := hash) (sinsemilla := sinsemilla)
      (pedersen := pedersen) (sprout := entry.admitted.2.1) made woven ?_ ?_⟩
  · intro tree atTree
    have trees := (LocalState.Plan.produce_source made).trees
    cases on : f.stateMode.trees with
    | false => simp [plan, on, atTree] at trees
    | true => rw [selected on]; simp [LocalState.Produced.sprout, atTree]
  · exact revisedRows ▸ done

/-- A successful joint historical return derives state placement from the
original wire input, including the guard after Script enrichment. -/
theorem historicalState_installed {check mode keys before frame step out sha hash sinsemilla pedersen raw}
    (ran : Returned (historicalStep check mode keys before frame) step) (success : step.finished = some out)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (exchanges : frame.exchanges hash sinsemilla pedersen) (enabled : frame.stateMode.enabled = true) :
    step.installed = out.result.after ∧
      out.Completed mode keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ frame.time ∧
      HistoricalStatePlacement frame (mode.receiptMode keys.isSome) out.result := by
  obtain ⟨installed, entry, rows, admitted, authorized, done⟩ := historicalStep_finish_returned ran success exchanges
  obtain ⟨source, prepared⟩ := prepare entry.admitted.1 (admission_source admitted).1
  change (show LiveFrame from frame).cursor = ⟨raw, 0, raw.size⟩ at original
  rw [original] at source
  exact ⟨installed, Ironwood.finishLocalProofs_completed source prepared done,
    placed_of_finish admitted enabled authorized (Ironwood.finishLocalProofs_success done).1⟩

/-- A state-only comparison uses the unmodified combined native authorization
schedule and the same original-wire placement as the joint worker. A positive
RedPallas attachment is not a local state value and cannot replace one. -/
theorem historicalStateOnly_installed {before frame step out sha hash sinsemilla pedersen raw}
    (ran : Returned (historicalStateOnlyStep before frame) step) (success : step.finished = some out)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (exchanges : frame.exchanges hash sinsemilla pedersen) (enabled : frame.stateMode.enabled = true) :
    step.installed = out.after ∧
      MixedBlockValidation.SourceWith .native sha hash before ⟨raw, 0, raw.size⟩ frame.time out ∧
      HistoricalStatePlacement frame .native out := by
  let f : LiveFrame := frame
  have accepted : (show HistoryStep none from step).staged = .ok out := by
    change (show HistoryStep none from step).staged.toOption = some out at success
    cases h : (show HistoryStep none from step).staged with
    | error => simp [h, Except.toOption] at success
    | ok accepted =>
      rw [h] at success
      exact congrArg Except.ok (Option.some.inj success)
  obtain ⟨installed, entry, admitted, execution⟩ := liveStep_returned (frame := f) (route := none) ran accepted
  obtain ⟨capture, captured, selected, noteJob, captureRan, capturing, selecting, authorized, actual⟩ :=
    finish_returned execution
  obtain ⟨blake, history, trees⟩ := exchanges
  obtain ⟨note, tree⟩ := trees capture captureRan
  have staged := BranchStagedIO.finishFor (blake none entry admitted captured capturing selected selecting)
    history note tree .native f.job noteJob entry.admitted.1 selected.2 entry.admitted.2.1 out
    (selectedNative_returned actual)
  have done := MixedBlockValidation.finishForM_success_truthful .native hash (Blake2b256.Batch.ideal hash)
    (Blake2b256.Batch.ideal_truthful _) (BranchStagedIO.historyExchange hash) (historyTruth hash)
    _ (noteTruth sinsemilla) _ (treeTruth pedersen) _ _ _ _ out staged
  obtain ⟨source, _⟩ := prepare entry.admitted.1 (admission_source admitted).1
  change f.cursor = ⟨raw, 0, raw.size⟩ at original
  rw [original] at source
  exact ⟨installed, MixedBlockValidation.finishFor_success_source .native sha hash before _ _ _ _ out source done,
    placed_of_finish admitted enabled authorized done⟩
/-- The staged/pure comparisons performed before publication, not
mathematical equality of the internal representations of the two states. -/
def HistoricalReplayAgrees := ReplayAgrees

/-- The actual return fixes the installed state, the staged inventories on
the admitted scope, and the evidence produced by rerunning the same mode
on the exact stored receipts. In `.compare` the native combined schedule
and local proof inventory are both required. `.localOnly` uses the
signature-only schedule at covered occurrences; `.fullLocal` requires
local signature evidence and omits the corresponding native jobs. -/
theorem historicalStep_completed {check mode keys before frame step out}
    (ran : Returned (historicalStep check mode keys before frame) step)
    (success : step.finished = some out) :
    step.installed = out.result.after ∧
      (∃ scope, frame.admits scope ∧ CheckedFinish mode keys scope out) ∧
      ∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result ∧
        ∃ hash sinsemilla pedersen scope sprout,
          Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen scope out.result.receipts sprout =
            .ok direct := by
  let f : LiveFrame := frame
  let route : LocalRoute := some (useLocal check mode keys, f.readback)
  have finished := staged_ok success
  obtain ⟨published, entry, admitted, execution⟩ := liveStep_returned (frame := f) (route := route) ran finished
  have mapped : (f.admission route).map HistoryAdmission.admitted = .ok entry.admitted := by
    simp [admitted, Except.map]
  obtain ⟨direct, observation, replayEq, replayRan⟩ :=
    (step_trace ran).2.2 (useLocal check mode keys) entry.admitted out rfl mapped finished
  exact ⟨published, ⟨entry.admitted.1, (admission_source admitted).1, finish_checked execution⟩,
    direct, replayEq, replay_returned replayRan⟩

/-- A returned refusal retains the whole accepted state, independently of
whether the failure happened before or after a successful provider call. -/
theorem historicalStep_refused {check mode keys before frame step}
    (ran : Returned (historicalStep check mode keys before frame) step)
    (refused : step.finished = none) : step.installed = before := by
  have publish := (step_trace ran).1
  change (step : LiveResult check mode keys).staged.toOption = none at refused
  cases stage : (step : LiveResult check mode keys).staged with
  | error => simpa only [HistoricalResult.installed, stage, Except.map, MixedBlockValidation.publishState] using publish
  | ok => simp [stage, Except.toOption] at refused

/-- A successful retry uses the actual state returned by the refused step
and installs its own checked successor. This is not a liveness guarantee
or a claim that the two IO executions had identical provider resources. -/
theorem historicalStep_retry {check mode keys before frame retry stopped next out}
    (ran : Returned (do
      let stopped ← historicalStep check mode keys before frame
      let next ← historicalStep check mode keys stopped.installed retry
      pure (stopped,next)) (stopped,next))
    (refused : stopped.finished = none) (success : next.finished = some out) :
    stopped.installed = before ∧ next.installed = out.result.after ∧
      ∃ scope, retry.admits scope ∧ CheckedFinish mode keys scope out := by
  obtain ⟨first,second⟩ := BranchProbe.returned_then ran
  obtain ⟨installed,checked,_⟩ := historicalStep_completed second success
  exact ⟨historicalStep_refused first refused,installed,checked⟩

/-- Each checked Action entry belongs to the actual published scope,
original candidate bytes and supplied parent. Primitive/source correctness
for the actual preparation and the parent's state invariant remain explicit;
neither condition supplies a proof verdict or replay result. -/
theorem historicalStep_original {check mode keys before frame step out sha hash raw}
    (ran : Returned (historicalStep check mode keys before frame) step)
    (success : step.finished = some out)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (parent : StateInvariant before) :
    ∀ inventory, out.action = some inventory → ∀ site ∈ inventory.val,
      site.source.Original out.result.prepared out.result.commitments.projection raw := by
  obtain ⟨_,⟨scope,admitted,staged⟩,_⟩ := historicalStep_completed ran success
  obtain ⟨originalScope,prepared⟩ := prepare scope admitted
  change (show LiveFrame from frame).cursor = ⟨raw, 0, raw.size⟩ at original
  rw [original] at originalScope
  have source : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩
      (show LiveFrame from frame).receivedAt out.result.checked.scope := staged.scope_eq.symm ▸ originalScope
  have prepared : prepareBlock before out.result.commitments.projection.block
      (show LiveFrame from frame).receivedAt = .ok out.result.prepared := by
    simpa only [MixedBlockValidation.Accepted.prepared, MixedBlockValidation.Accepted.commitments, staged.scope_eq] using prepared
  have fold := (prepareBlock_success_foldInvariant _ _ _ _ parent prepared).1
  intro inventory included site _
  exact site.original source prepared fold

/-- Comparison retains the native combined authorization for each certified
Action site, even when Sapling proof and signature verification is local. -/
theorem CheckedFinish.comparisonReceipt {check keys scope} {out : Finished check}
    (done : CheckedFinish .compare keys scope out) (site : Ironwood.LocalAuthorization.Site check out.result.checked.scope) :
    ∃ receipt, (site.source.job, receipt) ∈
      ((ProofMode.compare.receiptMode keys.isSome).jobs out.result.checked.scope).zip out.result.receipts ∧
      SourceReceiptShape out.result.prepared site.source.job receipt := by
  apply ActionAuthorization.receipt_shape_for_member done.receipts
  cases keys with
  | none => exact site.scheduled
  | some keys =>
    apply Zcash.Validation.Historical.Prepared.mem_residualSaplingJobs.mpr
    refine ⟨site.scheduled, ?_⟩
    rw [site.kind]
    cases site.source.pool <;> decide

end Zcash.Runtime.Historical.RedJubjub
