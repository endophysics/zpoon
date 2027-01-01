module

public import Zcash.Validator.NU8Worker
public import Zcash.Runtime.NU8CapacityReplay
import all Zcash.Validator.NU8Worker
import all Zcash.Validator.NU8Core
import all Zcash.Experimental.NU8.Selection.Atomic
import all Init.System.IO
import all Init.System.ST
import all Std.Sync.Mutex

@[expose] public section

namespace Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Runtime Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8Capacity.Selection
open Zcash.Validator.NU8Core Zcash.Validator.NU8Worker
open Zcash.Chain.Historical

/-- The extra physical operations peculiar to a typed refusal. They annotate
    the result in the current spool; they do not choose its cause. -/
structure FailureNote (ref : IO.Ref (Option Error)) (error : Error) (s t : World) : Prop where
  written : ∃ u, (ref.set (some error) : IO Unit) s = .ok () u ∧
    (ref.get : IO (Option Error)) u = .ok (some error) t

private theorem FailureNote.record {ref error s t} (note : FailureNote ref error s t)
    {status : Chain.Historical.Selection.Status} (unchecked : status ≠ .checked) (unpublished : status ≠ .published) :
    ∃ u, (ref.set (some error) : IO Unit) s = .ok () u ∧ recordedError ref status u = .ok (some error) t := by
  obtain ⟨u,written,read⟩ := note.written
  refine ⟨u,written,?_⟩
  cases status <;> first
  | exact (unchecked rfl).elim
  | exact (unpublished rfl).elim
  | exact bind_run read rfl

theorem refusal_ne_published (r : Selection.Refusal) : classify r ≠ .published :=
  Atomic.classify_ne r

private theorem withLive_error {check} {h : NU8Core.Handle check} {before after : Live} {s a b t : World}
    {turn : Live → IO (Live × Except Error α)} {error : Error}
    (access : TurnAccess h before s a) (ran : turn before a = .ok (after,.error error) b)
    (release : TurnRelease h after b t) :
    withLive h turn s = .ok (.error error) t := by
  obtain ⟨locked,lock,read⟩ := (show NU8.Opening.ReadAccess h.cell (some before) s a from access).entered
  obtain ⟨written,wrote,unlocked⟩ := release
  unfold withLive Std.Mutex.atomically
  exact finally_ok (bind_run lock (bind_run read (bind_run ran (bind_run wrote rfl)))) unlocked

/-- An old submission fails at the generation check on the live handle.
    This turn cannot open an attempt spool or issue owner work. -/
theorem validate_staleSubmission {check} {h : NU8Core.Handle check} {before : Live} {x : Submission}
    {budget s a b t} (access : TurnAccess h before s a) (belongs : SubmissionAccess h x a b)
    (stale : ¬ SubmissionOwner x before) (release : TurnRelease h before b t) :
    NU8Core.validate h x budget [] s = .ok (.error .stale) t := by
  apply withLive_error access _ release
  unfold validateTurn
  apply bind_run belongs
  have gate : validationPreflight before x ⟨x.rank,⟨x.source,[]⟩⟩ = .error .stale := by
    change x.owner ≠ owner before.session.book at stale
    simp only [validationPreflight,bind,Except.bind,stale,↓reduceIte] <;> rfl
  simp only [gate,↓reduceIte] <;> rfl

theorem SubmissionOwner.retired {x : Submission} {before : Live} (own : SubmissionOwner x before) :
    ¬ SubmissionOwner x (checkedLive before (attempted before.session.book)) := by
  intro fresh
  change x.owner = owner before.session.book at own
  change x.owner = owner (attempted before.session.book) at fresh
  have generation := congrArg (·.generation) (own.symm.trans fresh)
  change before.session.book.current.generation = before.session.book.current.generation + 1 at generation
  omega

private theorem modernNote {v : Validators IO} {ref limit c x s t u why}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (ran : checkM v c x s = .ok (.error (.modern why)) t)
    (note : (ref.set (some (modernError why)) : IO Unit) t = .ok () u) :
    checkM (observeFailures v ref limit) c x s = .ok (.error (.modern why)) u := by
  rcases lane with lane | lane <;> simp only [checkM,lane,empty,↓reduceIte] at ran ⊢
  all_goals
    obtain ⟨out,w,checked,done⟩ := Zcash.Runtime.Historical.BranchProbe.returned_bind ran
    cases out with
    | ok ready => cases done
    | error e =>
      cases done
      exact bind_run (bind_run checked (bind_run note rfl)) rfl

/-- The selected worker's terminal, dispatched modern refusal, after a
    private prefix whose checker worlds are unchanged by annotation. A route
    refusal or a receipt preflight is not a dispatched modern call. -/
inductive ModernRefusedReplay (v : Validators IO) (why : Failure) :
    Controller → List Request → World → World → Nat → Prop where
  | here {c : Controller} {x : Request} {s t : World} {xs : List Request}
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (ran : checkM v c x s = .ok (.error (.modern why)) t) :
      ModernRefusedReplay v why c (x :: xs) s t 0
  | next (ok : Checked c x) (ran : checkM v c x s = .ok (.ok ok) u)
      (tail : ModernRefusedReplay v why (Selection.install ok) xs u t k) :
      ModernRefusedReplay v why c (x :: xs) s t (k+1)

private theorem ModernRefusedReplay.annotate {v limit c xs s t u why k}
    (work : ModernRefusedReplay v why c xs s t k)
    (note : (ref.set (some (modernError why)) : IO Unit) t = .ok () u) (n : Nat) :
    Stopped Controller.generation (checkM (observeFailures v ref limit)) (@Selection.install)
      c xs n s u ⟨.modern why,n + k,c.generation + k⟩ := by
  revert note
  induction work generalizing n with
  | here lane empty ran => exact fun note => .here (modernNote lane empty ran note)
  | next ok ran _ ih =>
    intro note
    refine .next ok (check_ok ran) ?_
    simpa only [Selection.install,Nat.add_assoc,Nat.add_comm 1] using ih (n+1) note

/-- The typed check reaches the failure of the original request, then saves
    the retired book in the same live handle. -/
theorem validate_modernRefusal {check} {h : NU8Core.Handle check} {before : Live} {x : Submission} {quota : Nat}
    {spool reason s a b entry done noted closed t parent why}
    (access : TurnAccess h before s a) (belongs : SubmissionAccess h x a b)
    (own : SubmissionOwner x before) (opened : RecordsOpened spool reason b entry)
    (gate : checkedAt before.session.book (owner before.session.book) ⟨x.rank,⟨x.source,[]⟩⟩ = .ok parent)
    (lane : route (parentAt before.session.book parent).active.image = .ok .activation ∨
      route (parentAt before.session.book parent).active.image = .ok .modern)
    (ran : checkM ((endpoint check before spool).validators (before.session.book.current.generation + quota))
      (parentAt before.session.book parent) ⟨x.rank,⟨x.source,[]⟩⟩ entry = .ok (.error (.modern why)) done)
    (annotated : FailureNote reason (modernError why) done noted)
    (cleanup : discardSpool spool noted = .ok () closed)
    (release : TurnRelease h (checkedLive before (attempted before.session.book)) closed t) :
    NU8Core.validate h x quota [] s = .ok (.error (modernError why)) t := by
  let book := before.session.book
  let err := modernError why
  let rq : Request := ⟨x.rank,⟨x.source,[]⟩⟩
  let status := classify (.modern why)
  obtain ⟨u,write,read⟩ := annotated.record (classify_ne_checked (.modern why)) (refusal_ne_published (.modern why))
  have recorded : checkRecorded check before quota spool reason x.owner rq entry =
      .ok ((attempted book,status),some err) noted := by
    unfold checkRecorded runRecorded
    rw [selectedValidators_eq]
    have checked : completeM (observeFailures ((endpoint check before spool).validators
        (book.current.generation + quota)) reason (book.current.generation + quota)) book x.owner rq entry =
        .ok (attempted book,status) u := by
      change x.owner = owner book at own
      simp only [completeM,own,show checkedAt book (owner book) rq = .ok parent from gate]
      exact bind_run (modernNote lane rfl ran write) rfl
    exact bind_run checked (bind_run read rfl)
  have reached : withRecords (fun attempts reason =>
      checkRecorded check before quota attempts reason x.owner rq) b =
      .ok ((attempted book,status),some err) closed :=
    withRecords_success opened recorded cleanup
  have advanced : validateTurn check h.key x quota [] before a =
      .ok (checkedLive before (attempted book),.error err) closed := by
    unfold validateTurn
    refine bind_run belongs ?_
    have gate : validationPreflight before x rq = .ok () := by
      change x.owner = owner before.session.book at own
      simp only [validationPreflight,bind,Except.bind,own,↓reduceIte]
      rfl
    change ((do
      if let .error error := validationPreflight before x rq then return (before, .error error)
      let out ← ((withRecords fun attempts reason => checkRecorded check before quota attempts reason x.owner rq).toBaseIO.toEIO : IO _)
      return finishValidate h.key x before out) : IO (Live × Except Error Retained)) b = _
    simp only [gate,↓reduceIte]
    change EST.bind (BaseIO.toEIO (EIO.toBaseIO (withRecords fun attempts reason =>
      checkRecorded check before quota attempts reason x.owner rq)))
      (fun result => EST.pure (finishValidate h.key x before result)) b = _
    simp only [BaseIO.toEIO,EIO.toBaseIO,EST.bind,reached,EST.pure,finishValidate]
    rfl
  exact withLive_error access advanced release

/-- A stopped replay is annotated only at its terminal attempt; accepted
    private checks retain exactly their original worlds and issue order. -/
theorem publishRecorded_late {check} {before : Live} {spool reason budget tip base s t u why k}
    (selected : Selection.nominate before.session.book = .ok tip)
    (cut : Selection.rewind before.session.book.current.session before.session.book.current.generation before.session.book.current.active
      (handles before.session.book.current.active tip.path) = .ok base)
    (work : ModernRefusedReplay ((endpoint check before spool).validators (before.session.book.current.generation + budget))
      why ⟨base,before.session.book.current.generation,before.session.book.current.session⟩
      (replacement before.session.book.current.active tip.path) s t k)
    (note : FailureNote reason (modernError why) t u) :
    publishRecorded check before budget spool reason (ticket before.session.book tip) s =
      .ok (⟨{before.session.book with current := {before.session.book.current with generation := before.session.book.current.generation + k + 1}},
        classify (.modern why),k⟩,some (modernError why)) u := by
  obtain ⟨w,write,read⟩ := note.record (classify_ne_checked (.modern why)) (refusal_ne_published (.modern why))
  unfold publishRecorded runRecorded
  rw [selectedValidators_eq]
  have rerun := publish_stopped selected rfl cut
    (work.annotate (limit := before.session.book.current.generation + budget) write 0)
  simp only [Nat.zero_add] at rerun
  exact bind_run rerun (bind_run read rfl)

/-- Once a stopped private replay has been annotated, cleanup, accounting
    and unlock are the same physical operations as for publication. -/
theorem install_recordedStop {check} {h : NU8Core.Handle check} {before : Live} {choice : NU8Core.Ticket}
    {saved : Zcash.Experimental.NU8.Selection.Ticket} {spool reason s a b entry noted closed read t budget capacity out charges error}
    (access : TurnAccess h before s a) (chosen : Nominated before saved choice)
    (identity : TicketAccess choice a b) (room : saved.required ≤ capacity.getD saved.required)
    (opened : RecordsOpened spool reason b entry)
    (ran : publishRecorded check before (budget.getD saved.required) spool reason saved entry = .ok (out,some error) noted)
    (stopped : out.status ≠ .published) (cleanup : discardSpool spool noted = .ok () closed)
    (accounted : AccountingRead before.session.batch closed read charges)
    (release : TurnRelease h (installedLive before out.book) read t) :
    ∃ result, NU8Core.install h choice budget capacity s = .ok (.ok result) t ∧
      result.committed = false ∧ result.refusal = some error ∧ result.progress = out.progress ∧
      result.installed.state = out.book.current.active.image.phase ∧ result.installed.accounting = charges ∧
      result.delivery = .notRequested ∧
      result.installed.conditionalAncestry =
        out.book.current.active.image.recent.any (fun e => !e.checked.assurance.batch.isEmpty) := by
  have liveKey : before.liveTicket choice a = .ok (some saved) b := by
    obtain ⟨savedEq,nonce,own⟩ := chosen
    unfold Live.liveTicket
    simp only [nonce]
    exact bind_run identity (by simp only [savedEq,own,↓reduceIte]; rfl)
  have reached : withRecords (fun attempts reason =>
      publishRecorded check before (budget.getD saved.required) attempts reason saved) b =
      .ok (out,some error) closed :=
    withRecords_success opened ran cleanup
  let path := out.book.current.active
  let view : Observation := ⟨path.image.phase,(path.frames.head?.map (·.request.rank)).getD 0,
    out.book.current.generation,charges,path.image.recent⟩
  let result : Publication := ⟨false,some error,out.progress,view,.notRequested⟩
  have finished : finishInstall before out (some error) closed = .ok (installedLive before out.book,.ok result) read := by
    unfold finishInstall selected snapshot
    simp only [stopped,decide_false]
    exact bind_run (bind_run (bind_run (accounting_success accounted) rfl) rfl) rfl
  have turn : installTurn check choice budget capacity before a = .ok (installedLive before out.book,.ok result) read := by
    unfold installTurn
    refine bind_run liveKey ?_
    simp only [Nat.not_lt.mpr room,↓reduceIte]
    change EST.tryCatch (EST.bind _ _) _ b = _
    simp only [EST.tryCatch,EST.bind,reached,finished]
  exact ⟨result,withLive_success access turn release,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A retired nomination cannot reopen a private replay. The actual
    incumbent and owner snapshot are returned, without an attempt record. -/
theorem install_staleNomination {check} {h : NU8Core.Handle check} {before : Live} {choice : NU8Core.Ticket}
    {s a b t budget capacity charges} (access : TurnAccess h before s a)
    (retired : before.nomination = none) (accounted : AccountingRead before.session.batch a b charges)
    (release : TurnRelease h before b t) :
    ∃ p, NU8Core.install h choice budget capacity s = .ok (.ok p) t ∧
      p.committed = false ∧ p.refusal = some .stale ∧ p.progress = 0 ∧
      p.installed.state = before.session.book.current.active.image.phase ∧ p.installed.accounting = charges := by
  let path := before.session.book.current.active
  let observation : Observation := ⟨path.image.phase,(path.frames.head?.map (·.request.rank)).getD 0,
    before.session.book.current.generation,charges,path.image.recent⟩
  let p : Publication := ⟨false,some .stale,0,observation,.notRequested⟩
  have stopped : refuseInstall before .stale a = .ok (before,.ok p) b := by
    unfold refuseInstall selected snapshot
    exact bind_run (bind_run (bind_run (accounting_success accounted) rfl) rfl) rfl
  have turn : installTurn check choice budget capacity before a = .ok (before,.ok p) b := by
    unfold installTurn Live.liveTicket
    simp only [retired]
    exact stopped
  exact ⟨p,withLive_success access turn release,rfl,rfl,rfl,rfl,rfl⟩

/-- Disabling batches on an attached owner changes its mode and retires the
    selector ordinal. It does not allocate another owner or change the path. -/
theorem setIndividual_owned {check} {h : NU8Core.Handle check} {before : Live} {batch : NU8BatchOwner.Handle}
    {s a b t} (access : TurnAccess h before s a) (attached : before.session.batch = some batch)
    (mode : NU8BatchOwner.setMode batch none a = .ok () b)
    (release : TurnRelease h (installedLive before (attempted before.session.book)) b t) :
    NU8Core.setAuthorization h .individual s = .ok (.ok ()) t := by
  unfold NU8Core.setAuthorization
  refine withLive_success access ?_ release
  simp only [attached,NU8Core.Authorization.mode]
  exact bind_run mode rfl

end Zcash.Validator.NU8.Proofs
