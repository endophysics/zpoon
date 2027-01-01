module

public import Zcash.Validator.NU8Core
public import Zcash.Runtime.NU8ServeProof
public import Zcash.Experimental.NU8.Selection.LiveBook
import all Zcash.Validator.NU8Core
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Runtime.Report
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Experimental.NU8.Selection.Path
import all Zcash.Experimental.NU8.Selection.Atomic
import all Init.System.IO
import all Init.System.ST
import all Std.Sync.Mutex

@[expose] public section
namespace Zcash.Validator.NU8Worker

open Zcash.Experimental.NU8.Selection
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.NU8Capacity
open Zcash.Runtime.NU8Capacity.Selection (Endpoint AttemptSpoolOpened discardSpool)
open Zcash.Validator.NU8Core
open BranchProbe (returned_bind)

/-- The wrapper either leaves the outgoing world alone or records the single
reached refusal after the unwrapped validator's return. -/
def Annotation (ref : IO.Ref (Option Error)) (before after : World) : Prop :=
  before = after ∨ ∃ e, (ref.set (some e) : IO Unit) before = .ok () after

private theorem noteFailure_return {ref : IO.Ref (Option Error)} {tag : ε → Error}
    {act : IO (Except ε α)} {s t : World} {out : Except ε α}
    (ran : noteFailure ref tag act s = .ok out t) :
    ∃ w, act s = .ok out w ∧
      match out with
      | .ok _ => w = t
      | .error e => (ref.set (some (tag e)) : IO Unit) w = .ok () t := by
  unfold noteFailure at ran
  obtain ⟨step,w,first,tail⟩ := returned_bind ran
  cases step with
  | ok val =>
    cases tail
    exact ⟨_,first,rfl⟩
  | error e =>
    obtain ⟨value,u,wrote,done⟩ := returned_bind tail
    cases value
    cases done
    exact ⟨w,first,wrote⟩

private theorem noteFailure_ok {ref : IO.Ref (Option Error)} {tag : ε → Error}
    {act : IO (Except ε α)} {s t : World} {value : α} (ran : act s = .ok (.ok value) t) :
    noteFailure ref tag act s = .ok (.ok value) t := by
  unfold noteFailure
  exact bind_run ran rfl

private theorem check_return {v : Validators IO} {ref limit c x s t out}
    (ran : checkM (observeFailures v ref limit) c x s = .ok out t) :
    ∃ w, checkM v c x s = .ok out w ∧ (match out with
      | .ok _ => w = t
      | .error _ => Annotation ref w t) := by
  cases lane : route c.active.image with
  | error e =>
    simp only [checkM, lane] at ran ⊢
    cases ran
    exact ⟨s,rfl,Or.inl rfl⟩
  | ok laneName =>
    cases laneName with
    | historical =>
      simp only [checkM, lane] at ran ⊢
      obtain ⟨step,a,checked,done⟩ := returned_bind ran
      obtain ⟨w,plain,note⟩ := noteFailure_return checked
      cases step with
      | ok ready => cases done; exact ⟨w,bind_run plain rfl,note⟩
      | error e => cases done; exact ⟨w,bind_run plain rfl,Or.inr ⟨_,note⟩⟩
    | activation | modern =>
      cases empty : x.block.receipts.isEmpty with
      | false =>
        simp only [checkM,lane,empty] at ran ⊢
        cases ran
        exact ⟨s,rfl,Or.inl rfl⟩
      | true =>
        simp only [checkM,lane,empty,↓reduceIte] at ran ⊢
        obtain ⟨step,a,checked,done⟩ := returned_bind ran
        obtain ⟨w,plain,note⟩ := noteFailure_return checked
        cases step with
        | ok ready => cases done; exact ⟨w,bind_run plain rfl,note⟩
        | error e => cases done; exact ⟨w,bind_run plain rfl,Or.inr ⟨_,note⟩⟩

private theorem check_ok {v : Validators IO} {ref limit c x s t ready}
    (ran : checkM v c x s = .ok (.ok ready) t) :
    checkM (observeFailures v ref limit) c x s = .ok (.ok ready) t := by
  cases lane : route c.active.image with
  | error e => simp only [checkM,lane] at ran; cases ran
  | ok laneName =>
    cases laneName with
    | historical =>
      simp only [checkM,lane] at ran ⊢
      obtain ⟨step,w,checked,done⟩ := returned_bind ran
      cases step with
      | error e => cases done
      | ok cert => exact bind_run (noteFailure_ok checked) done
    | activation | modern =>
      cases empty : x.block.receipts.isEmpty with
      | false => simp only [checkM,lane,empty] at ran; cases ran
      | true =>
        simp only [checkM,lane,empty,↓reduceIte] at ran ⊢
        obtain ⟨step,w,checked,done⟩ := returned_bind ran
        cases step with
        | error e => cases done
        | ok cert => exact bind_run (noteFailure_ok checked) done

private theorem complete_return {v : Validators IO} {ref limit book key x s t result}
    (ran : completeM (observeFailures v ref limit) book key x s = .ok result t) :
    ∃ w, completeM v book key x s = .ok result w ∧ Annotation ref w t := by
  cases admission : checkedAt book key x with
  | error e =>
    simp only [completeM,admission] at ran ⊢
    cases ran
    exact ⟨s,rfl,Or.inl rfl⟩
  | ok parent =>
    simp only [completeM,admission] at ran ⊢
    obtain ⟨step,a,checked,done⟩ := returned_bind ran
    obtain ⟨w,plain,note⟩ := check_return checked
    cases step with
    | ok cert => cases done; exact ⟨w,bind_run plain rfl,Or.inl note⟩
    | error e => cases done; exact ⟨_,bind_run plain rfl,note⟩

private theorem rebuild_return {v : Validators IO} {ref limit c n xs s t out}
    (ran : rebuildM (observeFailures v ref limit) c n xs s = .ok out t) :
    ∃ w, rebuildM v c n xs s = .ok out w ∧ (match out with
      | .ok _ => w = t
      | .error _ => Annotation ref w t) := by
  induction xs generalizing c n s t out with
  | nil =>
    simp only [rebuildM, Zcash.Chain.Retained.rebuildM] at ran ⊢
    cases ran
    exact ⟨s,rfl,rfl⟩
  | cons x xs ih =>
    simp only [rebuildM, Zcash.Chain.Retained.rebuildM] at ran ⊢
    obtain ⟨step,a,checked,done⟩ := returned_bind ran
    obtain ⟨w,plain,note⟩ := check_return checked
    cases step with
    | error e => cases done; exact ⟨_,bind_run plain rfl,note⟩
    | ok ready =>
      cases note
      obtain ⟨u,tail,seen⟩ := ih done
      cases out <;> exact ⟨u,bind_run plain tail,seen⟩

private theorem rebuild_ok {v : Validators IO} {ref limit c n xs s t out}
    (ran : rebuildM v c n xs s = .ok (.ok out) t) :
    rebuildM (observeFailures v ref limit) c n xs s = .ok (.ok out) t := by
  induction xs generalizing c n s t out with
  | nil => exact ran
  | cons x xs ih =>
    simp only [rebuildM,Zcash.Chain.Retained.rebuildM] at ran ⊢
    obtain ⟨step,w,checked,done⟩ := returned_bind ran
    cases step with
    | error e => cases done
    | ok ready => exact bind_run (check_ok checked) (ih done)

private theorem switch_ok {v : Validators IO} {ref limit c keys xs s t result}
    (ran : switchM v c keys xs s = .ok result t) (succeeded : result.failure = none) :
    switchM (observeFailures v ref limit) c keys xs s = .ok result t := by
  unfold switchM Zcash.Chain.Retained.switchM at ran ⊢
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp only [cut] at ran; cases ran; cases succeeded
  | ok base =>
    simp only [cut] at ran ⊢
    obtain ⟨step,a,replayed,done⟩ := returned_bind ran
    cases step with
    | error e => cases done; cases succeeded
    | ok after => exact bind_run (rebuild_ok replayed) done

private theorem publish_ok {v : Validators IO} {ref limit book key result s t}
    (ran : publishM v book key s = .ok result t) (succeeded : result.status = .published) :
    publishM (observeFailures v ref limit) book key s = .ok result t := by
  unfold publishM at ran ⊢
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; cases succeeded
  | ok tip =>
    by_cases valid : key = ticket book tip
    · simp only [picked,valid,↓reduceIte] at ran ⊢
      obtain ⟨step,a,switched,done⟩ := returned_bind ran
      cases done
      have success := (Atomic.finish_success succeeded).1
      exact bind_run (switch_ok switched success) rfl
    · simp only [picked,valid,↓reduceIte] at ran
      cases ran
      cases succeeded

private theorem classify_ne_checked (failure : Refusal) :
    classify failure ≠ .checked := by
  cases failure with
  | historical e =>
    change Zcash.Chain.Historical.Selection.classify e ≠ .checked
    unfold Zcash.Chain.Historical.Selection.classify
    split <;> first | decide | split <;> decide
  | modern e => cases e <;> simp [classify]
  | context => decide

private theorem complete_ok {v : Validators IO} {ref limit book key request out s t}
    (ran : completeM v book key request s = .ok out t) (succeeded : out.2 = .checked) :
    completeM (observeFailures v ref limit) book key request s = .ok out t := by
  unfold completeM at ran ⊢
  cases admitted : checkedAt book key request with
  | error e => simpa only [admitted] using ran
  | ok parent =>
    simp only [admitted] at ran ⊢
    obtain ⟨step,a,checked,done⟩ := returned_bind ran
    cases step with
    | error reason => cases done; exact (classify_ne_checked reason succeeded).elim
    | ok ready => exact bind_run (check_ok checked) done

private theorem switch_return {v : Validators IO} {ref limit c keys xs s t result}
    (ran : switchM (observeFailures v ref limit) c keys xs s = .ok result t) :
    ∃ w, switchM v c keys xs s = .ok result w ∧ Annotation ref w t := by
  unfold switchM Zcash.Chain.Retained.switchM at ran ⊢
  cases cut : rewind c.session c.generation c.active keys with
  | error e => simp only [cut] at ran ⊢; cases ran; exact ⟨s,rfl,Or.inl rfl⟩
  | ok base =>
    simp only [cut] at ran ⊢
    obtain ⟨step,a,replayed,done⟩ := returned_bind ran
    obtain ⟨w,plain,note⟩ := rebuild_return replayed
    cases done
    cases step with
    | error e => exact ⟨w,bind_run plain rfl,note⟩
    | ok after => exact ⟨w,bind_run plain rfl,Or.inl note⟩

private theorem publish_return {v : Validators IO} {ref limit book key s t result}
    (ran : publishM (observeFailures v ref limit) book key s = .ok result t) :
    ∃ w, publishM v book key s = .ok result w ∧ Annotation ref w t := by
  unfold publishM at ran ⊢
  cases picked : nominate book with
  | error e => simp only [picked] at ran ⊢; cases ran; exact ⟨s,rfl,Or.inl rfl⟩
  | ok tip =>
    by_cases valid : key = ticket book tip
    · simp only [picked,valid,↓reduceIte] at ran ⊢
      obtain ⟨step,a,switched,done⟩ := returned_bind ran
      obtain ⟨w,plain,note⟩ := switch_return switched
      cases done
      exact ⟨w,bind_run plain rfl,note⟩
    · simp only [picked,valid,↓reduceIte] at ran ⊢
      cases ran
      exact ⟨s,rfl,Or.inl rfl⟩

private theorem selectedValidators_eq (check : NU8Acceptance.ActionCheck) (live : Live)
    (attempts : Report.Attempts) (quota : Nat) :
    selectedValidators check live attempts quota =
      (Endpoint.mk live.old live.modern (some check) attempts none).validators
        (live.session.book.current.generation + quota) := rfl

/-- The live typed check ran the recorded selector on the same book, owner,
request and quota. The only possible extra effect before reading the typed
error was the final failure-ref write. -/
theorem checkRecorded_return {check live quota attempts ref owner request s t out error}
    (ran : checkRecorded check live quota attempts ref owner request s = .ok (out,error) t) :
    ∃ w u,
      completeM ((Endpoint.mk live.old live.modern (some check) attempts none).validators
        (live.session.book.current.generation + quota)) live.session.book owner request s = .ok out w ∧
      Annotation ref w u ∧ recordedError ref out.2 u = .ok error t := by
  unfold checkRecorded runRecorded at ran
  obtain ⟨step,u,checked,tail⟩ := returned_bind ran
  obtain ⟨why,z,read,done⟩ := returned_bind tail
  cases done
  obtain ⟨w,original,extra⟩ := complete_return checked
  exact ⟨w,u,selectedValidators_eq check live attempts quota ▸ original,extra,read⟩

/-- The private replacement uses the certified publication machinery, not a
second loop. Its exact source sequence and attempted worlds are those of
`publishM` under the original selected validator. -/
theorem publishRecorded_return {check live quota attempts ref key s t out error}
    (ran : publishRecorded check live quota attempts ref key s = .ok (out,error) t) :
    ∃ w u,
      publishM ((Endpoint.mk live.old live.modern (some check) attempts none).validators
        (live.session.book.current.generation + quota)) live.session.book key s = .ok out w ∧
      Annotation ref w u ∧ recordedError ref out.status u = .ok error t := by
  unfold publishRecorded runRecorded at ran
  obtain ⟨step,u,published,tail⟩ := returned_bind ran
  obtain ⟨why,z,read,done⟩ := returned_bind tail
  cases done
  obtain ⟨w,original,extra⟩ := publish_return published
  exact ⟨w,u,selectedValidators_eq check live attempts quota ▸ original,extra,read⟩

/-- The selected successful check needs no failure-reference operation.
A source theorem for the original endpoint can use precisely the same
entry and exit worlds for the recorded check. -/
theorem checkRecorded_success {check live quota attempts ref owner request s t out}
    (selected : completeM ((Endpoint.mk live.old live.modern (some check) attempts none).validators
        (live.session.book.current.generation + quota)) live.session.book owner request s = .ok out t)
    (accepted : out.2 = .checked) :
    checkRecorded check live quota attempts ref owner request s = .ok (out,none) t := by
  unfold checkRecorded runRecorded
  rw [← selectedValidators_eq check live attempts quota] at selected
  refine bind_run (complete_ok selected accepted) ?_
  rw [accepted]
  rfl

/-- The typed metadata does not change a successful replacement or its
post-world, including any previous debits on that same owner. -/
theorem publishRecorded_success {check live quota attempts ref key s t out}
    (selected : publishM ((Endpoint.mk live.old live.modern (some check) attempts none).validators
        (live.session.book.current.generation + quota)) live.session.book key s = .ok out t)
    (published : out.status = .published) :
    publishRecorded check live quota attempts ref key s = .ok (out,none) t := by
  unfold publishRecorded runRecorded
  rw [← selectedValidators_eq check live attempts quota] at selected
  refine bind_run (publish_ok selected published) ?_
  change (recordedError ref out.status >>= fun error => (pure (out,error) : IO _)) t = _
  rw [published]
  rfl

private theorem finally_return {α β} {act : IO α} {dispose : IO β} {s t result}
    (ran : tryFinally act dispose s = .ok result t) :
    ∃ entered out, act s = .ok result entered ∧ dispose entered = .ok out t := by
  change EST.bind (instMonadFinallyEIO._aux_1 act (fun _ => dispose))
    (fun pair => EST.pure pair.1) s = _ at ran
  cases work : act s with
  | error e w =>
    cases cleanup : dispose w <;>
      simp only [instMonadFinallyEIO._aux_1,EST.bind,work,cleanup] at ran <;> cases ran
  | ok r w =>
    cases cleanup : dispose w with
    | error e z =>
      simp only [instMonadFinallyEIO._aux_1,EST.bind,work,cleanup] at ran
      cases ran
    | ok out z =>
      simp only [instMonadFinallyEIO._aux_1,EST.bind,EST.pure,work,cleanup] at ran
      cases ran
      exact ⟨_,_,rfl,cleanup⟩

/-- The spool is the one allocated by `Report.withAttempts`; the added
metadata cell starts empty and does not change the selector owner. -/
def RecordsOpened (spool : Report.Attempts) (reason : IO.Ref (Option Error))
    (start entered : World) : Prop :=
  ∃ w, AttemptSpoolOpened spool start w ∧
    (IO.mkRef (none : Option Error) : IO _) w = .ok reason entered

theorem withRecords_return {α} {act : Report.Attempts → IO.Ref (Option Error) → IO α}
    {s t out} (ran : withRecords act s = .ok out t) :
    ∃ spool reason entered completed, RecordsOpened spool reason s entered ∧
      act spool reason entered = .ok out completed ∧ discardSpool spool completed = .ok () t := by
  unfold withRecords Report.withAttempts at ran
  obtain ⟨file,w,opened,ran⟩ := returned_bind ran
  obtain ⟨completed,disposed,body,cleaned⟩ := finally_return ran
  obtain ⟨stats,u,fresh,rest⟩ := returned_bind body
  obtain ⟨reason,entered,allocated,ran⟩ := returned_bind rest
  let spool : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  cases disposed
  have spoolOpened : AttemptSpoolOpened spool s u :=
    ⟨file,stats,w,opened,fresh,rfl⟩
  exact ⟨spool,reason,entered,completed,⟨u,spoolOpened,allocated⟩,ran,cleaned⟩

/-- `deliver` cannot rerun the selector or alter the publication. Even an
actual failing sink returns the same committed flag, refusal and observation. -/
theorem deliver_return {p : Publication} {sink : Publication → IO Unit} {s t sent}
    (ran : p.deliver sink s = .ok sent t) :
    sent.committed = p.committed ∧ sent.refusal = p.refusal ∧ sent.progress = p.progress ∧
    sent.installed = p.installed ∧
      ((sink p s = .ok () t ∧ sent.delivery = .complete) ∨
       ∃ e, sink p s = .error e t ∧ sent.delivery = .incomplete e) := by
  unfold Publication.deliver at ran
  obtain ⟨out,w,run,done⟩ := returned_bind ran
  cases returned : sink p s with
  | ok output w =>
    cases output
    simp only [BaseIO.toEIO,EIO.toBaseIO,returned] at run
    cases run
    cases done
    exact ⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  | error e w =>
    simp only [BaseIO.toEIO,EIO.toBaseIO,returned] at run
    cases run
    cases done
    exact ⟨rfl,rfl,rfl,rfl,Or.inr ⟨e,rfl,rfl⟩⟩

private theorem snapshot_state {session s t observed}
    (ran : snapshot session s = .ok observed t) :
    observed.state = session.book.current.active.image.phase := by
  unfold snapshot at ran
  obtain ⟨ledger,w,read,done⟩ := returned_bind ran
  cases done
  rfl

private theorem selected_return {live committed refusal progress s t p}
    (ran : selected live committed refusal progress s = .ok p t) :
    p.committed = committed ∧ p.refusal = refusal ∧ p.progress = progress ∧
      p.installed.state = live.session.book.current.active.image.phase := by
  unfold selected at ran
  obtain ⟨observed,w,read,done⟩ := returned_bind ran
  cases done
  exact ⟨rfl,rfl,rfl,snapshot_state read⟩

private theorem publish_preservation {v : Validators IO} {s t book key out}
    (ran : publishM v book key s = .ok out t) :
    out.book.tips = book.tips ∧ out.book.journal = book.journal ∧
      (out.status ≠ .published → out.book.current.active = book.current.active) := by
  unfold publishM at ran
  cases picked : nominate book with
  | error e => simp only [picked] at ran; cases ran; exact ⟨rfl,rfl,fun _ => rfl⟩
  | ok tip =>
    by_cases valid : key = ticket book tip
    · simp only [picked,valid,↓reduceIte] at ran
      obtain ⟨step,w,ran,done⟩ := returned_bind ran
      cases done
      cases failure : step.failure with
      | some e => simp [finish,failure]
      | none =>
        by_cases same : Matches step.published.active tip.path <;> simp [finish,failure,same]
    · simp only [picked,valid,↓reduceIte] at ran
      cases ran
      exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Evidence from the exact installation turn, prior to releasing its lock.
A closed handle never enters this turn; stale/over-capacity and host
refusals may leave it without a selector result. -/
structure InstallResult (check : NU8Acceptance.ActionCheck) (quota : Option Nat)
    (live after : Live) (p : Publication) : Prop where
  view : p.installed.state = after.session.book.current.active.image.phase
  decision :
    (after = live ∧ p.committed = false) ∨
    ∃ (saved : Zcash.Experimental.NU8.Selection.Ticket) (spool : Report.Attempts)
      (reason : IO.Ref (Option Error)) (opened s w noted t closed : World) (out : Result) (error : Option Error),
      live.session.saved = some saved ∧ saved.owner = owner live.session.book ∧
      RecordsOpened spool reason opened s ∧ discardSpool spool t = .ok () closed ∧
      publishM ((Endpoint.mk live.old live.modern (some check) spool none).validators
        (live.session.book.current.generation + quota.getD saved.required)) live.session.book saved s = .ok out w ∧
      Annotation reason w noted ∧ recordedError reason out.status noted = .ok error t ∧
      after.session.book = out.book ∧ p.committed = decide (out.status = .published) ∧
      p.refusal = error ∧ p.progress = out.progress

/-- Installation does not replace the retained candidates or their journal.
A refused suffix leaves the active path unchanged; successful publication
is the checked winner under the actual retained policy and tie rule. -/
theorem InstallResult.selection {check quota live after p}
    (returned : InstallResult check quota live after p) :
    after.session.book.tips = live.session.book.tips ∧
    after.session.book.journal = live.session.book.journal ∧
    (p.committed = false → after.session.book.current.active = live.session.book.current.active) ∧
    (p.committed = true → ∃ t, nominate live.session.book = .ok t ∧
      winner live.session.book = some t ∧ Matches after.session.book.current.active t.path) := by
  rcases returned.decision with ⟨rfl,no⟩ | ⟨saved,spool,reason,_,s,w,noted,u,_,out,error,_,_,_,_,ran,_,_,same,committed,_,_⟩
  · exact ⟨rfl,rfl,fun _ => rfl,fun yes => by rw [no] at yes; contradiction⟩
  · obtain ⟨tips,journal,held⟩ := publish_preservation ran
    rw [same]
    refine ⟨tips,journal,?_,?_⟩
    · intro no
      exact held fun published => by simp [committed,published] at no
    · intro yes
      have published : out.status = .published := by simpa [committed] using yes
      obtain ⟨picked,_,_,best,_,_,_,_,matched,_⟩ := publishIO ran published
      exact ⟨picked,best,(Registry.nomination best).1,matched⟩

private theorem liveTicket_return {live : Live} {ticket : NU8Core.Ticket}
    {saved : Zcash.Experimental.NU8.Selection.Ticket} {s t}
    (ran : live.liveTicket ticket s = .ok (some saved) t) :
    live.session.saved = some saved ∧ saved.owner = owner live.session.book := by
  unfold Live.liveTicket at ran
  cases nonce : live.nomination with
  | none => simp only [nonce] at ran; cases ran
  | some cell =>
    simp only [nonce] at ran
    obtain ⟨matched,w,identity,done⟩ := returned_bind ran
    cases matched with
    | false => cases done
    | true =>
      cases found : live.session.saved with
      | none => simp only [found,↓reduceIte] at done; cases done
      | some current =>
        by_cases own : current.owner = owner live.session.book
        · simp only [found,own,↓reduceIte] at done
          cases done
          exact ⟨rfl,own⟩
        · simp only [found,own,↓reduceIte] at done
          cases done

private theorem refuseInstall_return {check quota live why s t after p}
    (ran : refuseInstall live why s = .ok (after,.ok p) t) :
    InstallResult check quota live after p := by
  unfold refuseInstall at ran
  obtain ⟨out,w,observed,done⟩ := returned_bind ran
  cases done
  have info := selected_return observed
  exact ⟨info.2.2.2,Or.inl ⟨rfl,info.1⟩⟩

private theorem finishInstall_return {live out error s t after p}
    (ran : finishInstall live out error s = .ok (after,.ok p) t) :
    p.installed.state = after.session.book.current.active.image.phase ∧
    after.session.book = out.book ∧ p.committed = decide (out.status = .published) ∧
      p.refusal = error ∧ p.progress = out.progress := by
  unfold finishInstall at ran
  obtain ⟨view,w,observed,done⟩ := returned_bind ran
  cases done
  have info := selected_return observed
  exact ⟨info.2.2.2,rfl,info.1,info.2.1,info.2.2.1⟩

/-- Projection from the actual typed turn: on dispatch it binds the
reached selector call to the authorized ticket and this invocation's spool;
otherwise the returned old view is not a successful publication. -/
theorem installTurn_return {check candidate quota capacity live s t after p}
    (ran : installTurn check candidate quota capacity live s = .ok (after,.ok p) t) :
    InstallResult check quota live after p := by
  unfold installTurn at ran
  obtain ⟨observed,entry,authenticated,ran⟩ := returned_bind ran
  cases observed with
  | none => exact refuseInstall_return ran
  | some saved =>
    obtain ⟨wasSaved,ownerMatch⟩ := liveTicket_return authenticated
    by_cases gate : capacity.getD saved.required < saved.required
    · simp only [gate,↓reduceIte] at ran
      exact refuseInstall_return ran
    · simp only [gate,↓reduceIte] at ran
      let run := withRecords fun spool reason =>
        publishRecorded check live (quota.getD saved.required) spool reason saved
      change EST.tryCatch (EST.bind run (fun result => finishInstall live result.1 result.2))
        (fun e => refuseInstall live (.operational e.toString)) entry = _ at ran
      cases phase : run entry with
      | error e w =>
        simp only [EST.tryCatch,EST.bind,phase] at ran
        exact refuseInstall_return ran
      | ok selected checkedAt =>
        obtain ⟨out,error⟩ := selected
        simp only [EST.tryCatch,EST.bind,phase] at ran
        cases selected : finishInstall live out error checkedAt with
        | error e w =>
          simp only [selected] at ran
          exact refuseInstall_return ran
        | ok value w =>
          simp only [selected] at ran
          cases ran
          obtain ⟨spool,reason,entered,completed,opened,ran,closed⟩ := withRecords_return phase
          obtain ⟨returned,noted,published,annotation,classified⟩ := publishRecorded_return ran
          obtain ⟨view,book,committed,refusal,progress⟩ := finishInstall_return selected
          exact ⟨view,Or.inr ⟨saved,spool,reason,entry,entered,returned,noted,completed,checkedAt,
            out,error,wasSaved,ownerMatch,opened,closed,published,annotation,classified,
            book,committed,refusal,progress⟩⟩

/-- Read and write are on exactly the handle's installation cell, while its
mutex is held; the final world follows the unlock. -/
@[no_expose] def CellCommit (h : Handle check) (turn : Live → IO (Live × Except Error α))
    (start endAt : World) (before after : Live) (result : α) : Prop :=
  ∃ locked read turned written,
    (h.cell.mutex.lock : IO Unit) start = .ok () locked ∧
    (BaseIO.toEIO h.cell.ref.get : IO _) locked = .ok (some before) read ∧
    turn before read = .ok (after,.ok result) turned ∧
    (BaseIO.toEIO (h.cell.ref.set (some after)) : IO Unit) turned = .ok () written ∧
    (h.cell.mutex.unlock : IO Unit) written = .ok () endAt

private theorem withLive_return {α} {h : Handle check} {turn : Live → IO (Live × Except Error α)}
    {s t result} (ran : withLive h turn s = .ok (.ok result) t) :
    ∃ before after atTurn finished, CellCommit h turn s t before after result ∧
      turn before atTurn = .ok (after,.ok result) finished := by
  unfold withLive Std.Mutex.atomically at ran
  obtain ⟨written,unlockedValue,body,unlocked⟩ := finally_return ran
  cases unlockedValue
  obtain ⟨lock,locked,locking,body⟩ := returned_bind body
  cases lock
  change ((do
    let some before ← (BaseIO.toEIO h.cell.ref.get : IO _) | return Except.error Error.closed
    let (after,out) ← turn before
    BaseIO.toEIO (h.cell.ref.set (some after))
    return out) : IO _) locked = _ at body
  obtain ⟨current,atTurn,read,body⟩ := returned_bind body
  cases current with
  | none => cases body
  | some before =>
    obtain ⟨selected,finished,ran,body⟩ := returned_bind body
    obtain ⟨after,out⟩ := selected
    obtain ⟨wroteValue,w,wrote,done⟩ := returned_bind body
    cases wroteValue
    cases done
    exact ⟨before,after,atTurn,finished,⟨locked,atTurn,finished,_,locking,read,ran,wrote,unlocked⟩,ran⟩

/-- Projection of a returned public installation, including the actual
state-cell commit, to the retained/refused or published selector decision. -/
theorem install_return {check} {h : Handle check} {ticket quota capacity s t p}
    (ran : NU8Core.install h ticket quota capacity s = .ok (.ok p) t) :
    ∃ before after, CellCommit h (installTurn check ticket quota capacity) s t before after p ∧
      InstallResult check quota before after p := by
  obtain ⟨before,after,_,_,cell,turn⟩ := withLive_return ran
  exact ⟨before,after,cell,installTurn_return turn⟩

/-- Failed delivery leaves the committed state, result and publication
verdict of the exact preceding public installation available to the caller. -/
theorem install_delivered {check} {h : Handle check} {ticket quota capacity s t u p sent sink}
    (installed : NU8Core.install h ticket quota capacity s = .ok (.ok p) t)
    (delivery : p.deliver sink t = .ok sent u) :
    ∃ before after, CellCommit h (installTurn check ticket quota capacity) s t before after p ∧
      InstallResult check quota before after sent ∧ sent.installed = p.installed ∧
      ((sink p t = .ok () u ∧ sent.delivery = .complete) ∨
       ∃ error, sink p t = .error error u ∧ sent.delivery = .incomplete error) := by
  obtain ⟨before,after,cell,returned⟩ := install_return installed
  obtain ⟨committed,refusal,progress,state,output⟩ := deliver_return delivery
  refine ⟨before,after,cell,⟨(congrArg Observation.state state).trans returned.view,?_⟩,state,output⟩
  simpa only [committed,refusal,progress] using returned.decision

private theorem validationPreflight_owner {live x request}
    (admitted : validationPreflight live x request = .ok ()) :
    x.owner = owner live.session.book := by
  by_contra foreign
  simp [validationPreflight,foreign,bind,Except.bind,throw] at admitted

/-- A successful public check retained the result from the selector with
the exact original submission and its live owner; checking alone did not
publish anything. -/
structure CheckResult (check : NU8Acceptance.ActionCheck) (quota : Nat) (x : Submission)
    (receipts : List Zcash.Primitives.Historical.Receipt) (live after : Live) (retained : Retained) : Prop where
  active : after.session.book.current.active = live.session.book.current.active
  decision :
    ∃ (spool : Report.Attempts) (reason : IO.Ref (Option Error)) (opened s w noted t closed : World)
      (out : Book × Zcash.Chain.Historical.Selection.Status) (tip : Tip),
      RecordsOpened spool reason opened s ∧ discardSpool spool t = .ok () closed ∧
      completeM ((Endpoint.mk live.old live.modern (some check) spool none).validators
        (live.session.book.current.generation + quota)) live.session.book (owner live.session.book)
        ⟨x.rank,⟨x.source,receipts⟩⟩ s = .ok out w ∧
      Annotation reason w noted ∧ recordedError reason out.2 noted = .ok none t ∧
      after.session.book = out.1 ∧ findTip after.session.book x.rank = some tip ∧
      retained.rank = tip.rank ∧ retained.state = tip.path.image.phase

private theorem complete_keeps_active {v : Validators IO} {s t book own request result}
    (ran : completeM v book own request s = .ok result t) : result.1.current.active = book.current.active := by
  unfold completeM at ran
  cases admitted : checkedAt book own request with
  | error e => simp only [admitted] at ran; cases ran; rfl
  | ok p =>
    simp only [admitted] at ran
    obtain ⟨step,w,checked,done⟩ := returned_bind ran
    cases step <;> cases done <;> rfl

theorem validateTurn_return {check key x quota receipts live s t after retained}
    (ran : validateTurn check key x quota receipts live s = .ok (after,.ok retained) t) :
    CheckResult check quota x receipts live after retained := by
  unfold validateTurn at ran
  obtain ⟨belongs,entry,identity,tail⟩ := returned_bind ran
  cases belongs with
  | false => cases tail
  | true =>
    let request : Request := ⟨x.rank,⟨x.source,receipts⟩⟩
    cases gate : validationPreflight live x request with
    | error e =>
      simp only [request] at gate
      simp only [gate,↓reduceIte] at tail
      cases tail
    | ok allowed =>
      cases allowed
      have own := validationPreflight_owner gate
      simp only [request] at gate
      simp only [gate,↓reduceIte] at tail
      let run := withRecords fun spool reason => checkRecorded check live quota spool reason x.owner request
      change EST.bind (BaseIO.toEIO run.toBaseIO)
        (fun result => EST.pure (finishValidate key x live result)) entry = _ at tail
      cases work : run entry with
      | error e w =>
        simp only [BaseIO.toEIO,EIO.toBaseIO,EST.bind,work] at tail
        cases tail
      | ok selected disposed =>
        obtain ⟨⟨book,status⟩,failure⟩ := selected
        simp only [BaseIO.toEIO,EIO.toBaseIO,EST.bind,work] at tail
        cases failure with
        | some e => cases tail
        | none =>
          cases found : findTip book x.rank with
          | none => simp only [finishValidate,found] at tail; cases tail
          | some tip =>
            simp only [finishValidate,found] at tail
            cases tail
            obtain ⟨spool,reason,s,completed,opened,ran,closed⟩ := withRecords_return work
            obtain ⟨w,noted,checked,metadata,classified⟩ := checkRecorded_return ran
            refine ⟨complete_keeps_active checked,spool,reason,entry,s,w,noted,completed,_,
              (book,status),tip,opened,closed,?_,metadata,classified,rfl,found,rfl,rfl⟩
            simpa only [own] using checked

@[no_expose] def ValidationCommit (h : Handle check) (x : Submission) (quota : Nat)
    (receipts : List Zcash.Primitives.Historical.Receipt) :=
  CellCommit h (validateTurn check h.key x quota receipts)

theorem validate_return {check} {h : Handle check} {x quota receipts s t retained}
    (ran : NU8Core.validate h x quota receipts s = .ok (.ok retained) t) :
    ∃ before after, ValidationCommit h x quota receipts s t before after retained ∧
      CheckResult check quota x receipts before after retained := by
  obtain ⟨before,after,_,_,cell,turn⟩ := withLive_return ran
  exact ⟨before,after,cell,validateTurn_return turn⟩

end Zcash.Validator.NU8Worker
