import Zcash.Validator.NU8.Typed
import Zcash.Validator.NU8.RefusalAccess

namespace Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance Selection
open Zcash.Runtime Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8Capacity.Selection
open Zcash.Runtime.NU8BatchPublication (Deployment Closed OwnerContinues)
open Zcash.Validator.NU8Worker
open Zcash.Chain.Historical Zcash.Validation.Historical
open Resources.RouteCapacity
open Monetary (Boundary)

/-- The selected failed source check after mandatory spooling. The public
    call has retired its ordinal, but no contender or installed state was
    changed, and the same owner remains attached to the handle. -/
structure RefusedSource (h : Handle) (before : NU8Core.Live) (x : Submission) (budget : Nat)
    (spool : Report.Attempts) (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) (entry exit : World)
    (cause : SelectorStopCause) (why : Failure) (after : NU8Core.Live) : Prop where
  reached : ∃ t closed parent,
    checkedAt before.session.book (owner before.session.book) (request x) = .ok parent ∧
    checkM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      (parentAt before.session.book parent) (request x) entry = .ok (.error (.modern why)) t ∧
    cause.Reached (endpointFor before spool) (before.session.book.current.generation + budget)
      (parentAt before.session.book parent) (request x) entry t ∧ TurnRelease h after closed exit
  reason : cause.reason = .modern why
  cut : after = checkedLive before (attempted before.session.book)
  history : SelectorHistory m recipes root paid after.session.book

/-- Physical operations after the original checker has returned, including
    recording the cause it produced. The caller does not choose the verdict. -/
def RefusedExit (h : Handle) (before : NU8Core.Live) (spool : Report.Attempts)
    (entry : World) (live : World → Prop) (why : Failure) : Prop :=
  ∀ (reason : IO.Ref (Option Error)) b t, RecordsOpened spool reason b entry → live t → ∃ noted closed exit,
    FailureNote reason (NU8Core.modernError why) t noted ∧ discardSpool spool noted = .ok () closed ∧
    TurnRelease h (checkedLive before (attempted before.session.book)) closed exit ∧ live exit

private theorem validate_dispatched_refusal {h : Handle} {before : NU8Core.Live} {x : Submission}
    {budget spool s entry m recipes root paid live parent why} {cause : SelectorStopCause}
    (owned : SubmissionOwner x before) (prior : SelectorHistory m recipes root paid before.session.book)
    (registry : checkedAt before.session.book (owner before.session.book) (request x) = .ok parent)
    (same : cause.reason = .modern why)
    (lane : route (parentAt before.session.book parent).active.image = .ok .activation ∨
      route (parentAt before.session.book parent).active.image = .ok .modern)
    (dispatch : At (checkM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      (parentAt before.session.book parent) (request x)) entry (fun r t => live t ∧ r = .error (.modern why) ∧
        cause.Reached (endpointFor before spool) (before.session.book.current.generation + budget)
          (parentAt before.session.book parent) (request x) entry t))
    (access : CheckAccess h before x spool s entry) (release : RefusedExit h before spool entry live why) :
    At (validate h x budget []) s (fun r t => live t ∧ r = .error (NU8Core.modernError why) ∧
      ∃ after, RefusedSource h before x budget spool m recipes root paid entry t cause why after) := by
  obtain ⟨_,t,ran,alive,rfl,reached⟩ := dispatch
  obtain ⟨a,b,reason,locked,key,opened⟩ := access.reached
  obtain ⟨noted,closed,exit,note,cleanup,unlocked,hExit⟩ := release reason b t opened alive
  have actual := validate_modernRefusal locked key owned opened registry lane ran note cleanup unlocked
  exact ⟨_,exit,actual,hExit,rfl,_,⟨t,closed,parent,registry,ran,reached,unlocked⟩,same,rfl,prior.attempted⟩

/-- A reached admission, economics or header refusal retires the submitted
    occurrence without retaining it as a contender. -/
theorem validate_early_refuses {h : Handle} {before : NU8Core.Live} {x : Submission}
    {budget spool s entry m recipes root paid live host parent}
    (profile : LocalSelectorProfile m (endpointFor before spool))
    (effects : NU8AttemptCapacity.Effects before.modern live)
    (owned : SubmissionOwner x before) (prior : SelectorHistory m recipes root paid before.session.book)
    (registry : checkedAt before.session.book (owner before.session.book) (request x) = .ok parent)
    (reject : LocalSelectorRejection (endpointFor before spool) effects (before.session.book.current.generation + budget)
      (parentAt before.session.book parent) (request x) entry (host .attemptSpoolBytes))
    (funded : Covers host reject.need) (access : CheckAccess h before x spool s entry)
    (initial : live entry) (release : RefusedExit h before spool entry live reject.why) :
    At (validate h x budget []) s (fun r t => live t ∧ r = .error (NU8Core.modernError reject.why) ∧
      ∃ after, RefusedSource h before x budget spool m recipes root paid entry t (.early reject.why) reject.why after) :=
  validate_dispatched_refusal owned prior registry rfl reject.lane (reject.run profile funded initial) access release

/-- Derive the typed refusal at the selected late rule of the original
    candidate, and return a cut for a fresh operation. -/
theorem validate_late_refuses {h : Handle} {before : NU8Core.Live} {x : Submission}
    {budget spool s entry m recipes root paid live host parent}
    (profile : LocalSelectorProfile m (endpointFor before spool))
    (effects : NU8AttemptCapacity.Effects before.modern live)
    (owned : SubmissionOwner x before) (prior : SelectorHistory m recipes root paid before.session.book)
    (registry : checkedAt before.session.book (owner before.session.book) (request x) = .ok parent)
    (reject : LocalSelectorLateRejection (endpointFor before spool) m live (before.session.book.current.generation + budget)
      (parentAt before.session.book parent) (request x) entry (host .attemptSpoolBytes))
    (funded : Covers host reject.need) (access : CheckAccess h before x spool s entry)
    (initial : live entry) (release : RefusedExit h before spool entry live reject.why) :
    At (validate h x budget []) s (fun r t => live t ∧ r = .error (NU8Core.modernError reject.why) ∧
      ∃ after, RefusedSource h before x budget spool m recipes root paid entry t
        (.late m reject.authority reject.why) reject.why after) :=
  validate_dispatched_refusal owned prior registry rfl reject.lane (reject.run profile effects funded initial)
    access release

/-- A dispatched lifetime-quota stop never classifies the candidate as
    consensus-invalid; the reached batch owner supplies the exact debit coordinate. -/
theorem validate_ownerQuota_refuses {h : Handle} {before : NU8Core.Live} {x : Submission}
    {budget spool s entry m recipes root paid live host parent requested available issued}
    (profile : LocalSelectorProfile m (endpointFor before spool))
    (effects : NU8AttemptCapacity.Effects before.modern live)
    (owned : SubmissionOwner x before) (prior : SelectorHistory m recipes root paid before.session.book)
    (registry : checkedAt before.session.book (owner before.session.book) (request x) = .ok parent)
    (stop : LocalSelectorOwnerQuota (endpointFor before spool) live (before.session.book.current.generation + budget)
      (parentAt before.session.book parent) (request x) entry (host .attemptSpoolBytes) requested available issued)
    (funded : Covers host stop.need) (access : CheckAccess h before x spool s entry) (initial : live entry)
    (release : RefusedExit h before spool entry live (NU8BatchOwner.lifetimeQuota requested available issued)) :
    At (validate h x budget []) s (fun r t => live t ∧
      r = .error (.quota ⟨.spendAuthLifetime,some requested,some available,some issued⟩) ∧
      ∃ after, RefusedSource h before x budget spool m recipes root paid entry t
        (.ownerQuota requested available issued) (NU8BatchOwner.lifetimeQuota requested available issued) after) :=
  validate_dispatched_refusal owned prior registry rfl stop.lane (stop.run profile effects funded initial)
    access release

/-- A stopped replacement never installs its successful private prefix.
    Only the real generation retirement and nomination retirement are saved. -/
structure StoppedSource (h : Handle) (before : NU8Core.Live) (tip : Tip) (budget : Nat)
    (spool : Report.Attempts) (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) (entry exit : World)
    (cause : SelectorStopCause) (why : Failure) (k : Nat) (p : Publication) (after : NU8Core.Live) : Prop where
  reached : ∃ base t closed read,
    Zcash.Experimental.NU8.Selection.rewind before.session.book.current.session
      before.session.book.current.generation before.session.book.current.active
      (handles before.session.book.current.active tip.path) = .ok base ∧
    SelectorInterruption (endpointFor before spool) (before.session.book.current.generation + budget) m recipes root paid
      ⟨base,before.session.book.current.generation,before.session.book.current.session⟩
      (replacement before.session.book.current.active tip.path) entry t cause k ∧
    Selection.nominate before.session.book = .ok tip ∧
    AccountingRead before.session.batch closed read p.installed.accounting ∧ TurnRelease h after read exit
  reason : cause.reason = .modern why
  cut : after = installedLive before {before.session.book with current :=
    {before.session.book.current with generation := before.session.book.current.generation + k + 1}}
  history : SelectorHistory m recipes root paid after.session.book
  committed : p.committed = false
  refusal : p.refusal = some (NU8Core.modernError why)
  progress : p.progress = k
  view : p.installed.state = before.session.book.current.active.image.phase
  delivery : p.delivery = .notRequested
  ancestryWarning : p.installed.conditionalAncestry =
    before.session.book.current.active.image.recent.any (fun e => !e.checked.assurance.batch.isEmpty)

/-- Post-check effects on the same owner and the actual reached book.
    No output delivery is needed for either the refusal or its continuation. -/
def StoppedExit (h : Handle) (before : NU8Core.Live) (spool : Report.Attempts)
    (entry : World) (live : World → Prop) (why : Failure) (k : Nat) : Prop :=
  ∀ (reason : IO.Ref (Option Error)) b t, RecordsOpened spool reason b entry → live t →
    ∃ noted closed read exit charges,
    FailureNote reason (NU8Core.modernError why) t noted ∧ discardSpool spool noted = .ok () closed ∧
    AccountingRead before.session.batch closed read charges ∧
    TurnRelease h (installedLive before {before.session.book with current :=
      {before.session.book.current with generation := before.session.book.current.generation + k + 1}}) read exit ∧ live exit

private inductive DispatchedRefusal : SelectorStopCause → Failure → Prop where
  | early : DispatchedRefusal (.early why) why
  | late : DispatchedRefusal (.late m authority why) why
  | ownerQuota {requested available issued : Nat} : DispatchedRefusal (.ownerQuota requested available issued)
      (NU8BatchOwner.lifetimeQuota requested available issued)

private theorem DispatchedRefusal.reason {cause why} (source : DispatchedRefusal cause why) :
    cause.reason = .modern why := by cases source <;> rfl

private theorem modernReplayOf {e limit m recipes root paid c xs s t cause k why}
    (source : SelectorInterruption e limit m recipes root paid c xs s t cause k)
    (dispatch : DispatchedRefusal cause why) :
    ModernRefusedReplay (e.validators limit) why c xs s t k := by
  revert dispatch
  induction source with
  | here ran reached =>
    intro dispatch
    cases dispatch with
    | early =>
      cases reached with
      | early lane empty _ => exact .here lane empty ran
    | late =>
      cases reached with
      | late lane empty _ _ _ _ => exact .here lane empty ran
    | ownerQuota =>
      cases reached with
      | ownerQuota lane empty _ _ => exact .here lane empty ran
  | next ok ran _ _ ih => exact fun dispatch => .next ok ran (ih dispatch)

private theorem install_dispatched_refusal {h : Handle} {before : NU8Core.Live} {choice : Ticket}
    {capacity budget spool s entry m recipes root paid live deterministic host tip cause why k}
    {profile : LocalSelectorProfile m (endpointFor before spool)}
    {effects : NU8AttemptCapacity.Effects before.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (picked : Selection.nominate before.session.book = .ok tip)
    (saved : Nominated before (ticket before.session.book tip) choice)
    (room : (ticket before.session.book tip).required ≤ capacity.getD (ticket before.session.book tip).required)
    (plan : LocalSelectorReplacement (endpointFor before spool) m recipes profile deterministic effects host
      before.session.book tip (budget.getD (ticket before.session.book tip).required) paid root "" entry)
    (intended : plan.intent = .interrupted cause k) (dispatch : DispatchedRefusal cause why)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : StoppedExit h before spool entry live why k) :
    At (install h choice budget capacity) s (fun r t => live t ∧ ∃ p after, r = .ok p ∧
      StoppedSource h before tip (budget.getD (ticket before.session.book tip).required) spool m recipes root paid
        entry t cause why k p after) := by
  obtain ⟨_,t,ran,alive,base,rewound,work,rfl⟩ := plan.interrupts intended prior picked initial
  obtain ⟨a,b,reason,locked,key,opened⟩ := access.reached
  obtain ⟨noted,closed,read,exit,charges,note,clean,ownerRead,unlocked,hExit⟩ := release reason b t opened alive
  have recorded := publishRecorded_late picked rewound (modernReplayOf work dispatch) note
  obtain ⟨p,returned,committed,verdict,progress,view,accounted,delivery,warning⟩ :=
    install_recordedStop locked saved key room opened recorded (refusal_ne_published (.modern why)) clean ownerRead unlocked
  exact ⟨.ok p,exit,returned,hExit,p,_,rfl,
    ⟨⟨base,t,closed,read,rewound,work,picked,accounted ▸ ownerRead,unlocked⟩,dispatch.reason,rfl,prior.retireTo _,
      committed,verdict,progress,view,delivery,warning⟩⟩

/-- Publish the real stopped turn for an early refusal after `k` private
    successes, without installing any part of that suffix. -/
theorem install_early_refuses {h : Handle} {before : NU8Core.Live} {choice : Ticket}
    {capacity budget spool s entry m recipes root paid live deterministic host tip why k}
    {profile : LocalSelectorProfile m (endpointFor before spool)}
    {effects : NU8AttemptCapacity.Effects before.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (picked : Selection.nominate before.session.book = .ok tip)
    (saved : Nominated before (ticket before.session.book tip) choice)
    (room : (ticket before.session.book tip).required ≤ capacity.getD (ticket before.session.book tip).required)
    (plan : LocalSelectorReplacement (endpointFor before spool) m recipes profile deterministic effects host
      before.session.book tip (budget.getD (ticket before.session.book tip).required) paid root "" entry)
    (intended : plan.intent = .interrupted (.early why) k)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : StoppedExit h before spool entry live why k) :
    At (install h choice budget capacity) s (fun r t => live t ∧ ∃ p after, r = .ok p ∧
      StoppedSource h before tip (budget.getD (ticket before.session.book tip).required) spool m recipes root paid
        entry t (.early why) why k p after) :=
  install_dispatched_refusal prior picked saved room plan intended .early access initial release

/-- A source-invalid private suffix preserves the incumbent and the owner
    at the reported stopped progress. -/
theorem install_late_refuses {h : Handle} {before : NU8Core.Live} {choice : Ticket}
    {capacity budget spool s entry m recipes root paid live deterministic host tip authority why k}
    {profile : LocalSelectorProfile m (endpointFor before spool)}
    {effects : NU8AttemptCapacity.Effects before.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (picked : Selection.nominate before.session.book = .ok tip)
    (saved : Nominated before (ticket before.session.book tip) choice)
    (room : (ticket before.session.book tip).required ≤ capacity.getD (ticket before.session.book tip).required)
    (plan : LocalSelectorReplacement (endpointFor before spool) m recipes profile deterministic effects host
      before.session.book tip (budget.getD (ticket before.session.book tip).required) paid root "" entry)
    (intended : plan.intent = .interrupted (.late m authority why) k)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : StoppedExit h before spool entry live why k) :
    At (install h choice budget capacity) s (fun r t => live t ∧ ∃ p after, r = .ok p ∧
      StoppedSource h before tip (budget.getD (ticket before.session.book tip).required) spool m recipes root paid
        entry t (.late m authority why) why k p after) :=
  install_dispatched_refusal prior picked saved room plan intended .late access initial release

/-- An exhausted lifetime owner stops the private suffix without publishing
    its successful prefix or resetting its owner. The stopped cut can be used
    to read debits, prove a stale retry, and continue with a fresh nomination. -/
theorem install_ownerQuota_refuses {h : Handle} {before : NU8Core.Live} {choice : Ticket}
    {capacity budget spool s entry m recipes root paid live deterministic host tip requested available issued k}
    {profile : LocalSelectorProfile m (endpointFor before spool)}
    {effects : NU8AttemptCapacity.Effects before.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (picked : Selection.nominate before.session.book = .ok tip)
    (saved : Nominated before (ticket before.session.book tip) choice)
    (room : (ticket before.session.book tip).required ≤ capacity.getD (ticket before.session.book tip).required)
    (plan : LocalSelectorReplacement (endpointFor before spool) m recipes profile deterministic effects host
      before.session.book tip (budget.getD (ticket before.session.book tip).required) paid root "" entry)
    (intended : plan.intent = .interrupted (.ownerQuota requested available issued) k)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : StoppedExit h before spool entry live (NU8BatchOwner.lifetimeQuota requested available issued) k) :
    At (install h choice budget capacity) s (fun r t => live t ∧ ∃ p after, r = .ok p ∧
      StoppedSource h before tip (budget.getD (ticket before.session.book tip).required) spool m recipes root paid
        entry t (.ownerQuota requested available issued) (NU8BatchOwner.lifetimeQuota requested available issued) k p after) :=
  install_dispatched_refusal prior picked saved room plan intended .ownerQuota access initial release

theorem RefusedSource.originalFailure {h before x budget spool m recipes root paid entry exit authority why after}
    (failed : RefusedSource h before x budget spool m recipes root paid entry exit (.late m authority why) why after) :
    ∃ parent, checkedAt before.session.book (owner before.session.book) (request x) = .ok parent ∧
      authority.Selected before.modern Ironwood.LocalDecision.check ∧ authority.Interprets m ∧
      NU8AcceptanceSession.LateRefusal authority (modernScope (parentAt before.session.book parent) (request x)) why := by
  obtain ⟨_,_,parent,found,_,reached,_⟩ := failed.reached
  cases reached with
  | late _ _ chosen selected meaning source =>
    exact ⟨parent,found,Option.some.inj chosen.symm ▸ selected,meaning,source⟩

/-- Identify the original failed request and its actual private controller,
    including the generation after exactly the reported accepted prefix. -/
theorem StoppedSource.failedOccurrence {h before tip budget spool m recipes root paid entry exit cause why k p after}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after) :
    ∃ (actual : Controller) (x : Request) (entered returned : World),
      (replacement before.session.book.current.active tip.path)[k]? = some x ∧
      actual.generation = before.session.book.current.generation + k ∧ actual.session = before.session.book.current.session ∧
      checkM ((endpointFor before spool).validators (before.session.book.current.generation + budget)) actual x entered =
        .ok (.error (.modern why)) returned ∧
      cause.Reached (endpointFor before spool) (before.session.book.current.generation + budget) actual x entered returned := by
  obtain ⟨_,_,_,_,_,work,_,_,_⟩ := failed.reached
  obtain ⟨actual,x,_,atSite,issued,session,ran,reached⟩ := work.terminal
  exact ⟨actual,x,_,_,atSite,issued,session,failed.reason ▸ ran,reached⟩

theorem StoppedSource.originalFailure {h before tip budget spool m recipes root paid entry exit authority why k p after}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit (.late m authority why) why k p after) :
    ∃ (actual : Controller) (x : Request), (replacement before.session.book.current.active tip.path)[k]? = some x ∧
      actual.generation = before.session.book.current.generation + k ∧ actual.session = before.session.book.current.session ∧
      authority.Selected before.modern Ironwood.LocalDecision.check ∧ authority.Interprets m ∧
      NU8AcceptanceSession.LateRefusal authority (modernScope actual x) why := by
  obtain ⟨actual,x,_,_,atSite,issued,session,_,reached⟩ := failed.failedOccurrence
  cases reached with
  | late _ _ chosen selected meaning source =>
    exact ⟨actual,x,atSite,issued,session,Option.some.inj chosen.symm ▸ selected,meaning,source⟩

/-- Identify the original attempted suffix edge and the reached worker cut
    at which its actual owner services derive exhaustion. -/
theorem StoppedSource.enteredExhaustion {h before tip budget spool m recipes root paid entry exit k p after}
    {requested available issued}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit
      (.ownerQuota requested available issued) (NU8BatchOwner.lifetimeQuota requested available issued) k p after) :
    ∃ (actual : Controller) (x : Request) (entered worker : World) (live : World → Prop),
      (replacement before.session.book.current.active tip.path)[k]? = some x ∧
      actual.generation = before.session.book.current.generation + k ∧ actual.session = before.session.book.current.session ∧
      ModernStart entered worker ∧ live worker ∧
      NU8AcceptanceSession.OwnerQuotaWorkerServices before.modern Ironwood.LocalDecision.check (modernScope actual x) actual.session live worker
        (NU8BatchOwner.lifetimeQuota requested available issued) := by
  obtain ⟨actual,x,entered,_,atSite,generation,session,_,reached⟩ := failed.failedOccurrence
  cases reached with
  | ownerQuota _ _ chosen started =>
    obtain ⟨worker,allocated,alive,services⟩ := started
    exact ⟨actual,x,entered,worker,_,atSite,generation,session,allocated,alive,
      Option.some.inj chosen.symm ▸ services⟩

/-- No conditional evidence has been erased from the installed path or
    from any eligible contender by a refusal, regardless of check mode. -/
structure UnchangedAncestry (before after : Book) : Prop where
  active : after.current.active = before.current.active
  tips : after.tips = before.tips
  eligible : Selection.eligible after = Selection.eligible before
  session : after.current.session = before.current.session

theorem RefusedSource.ancestry {h before x budget spool m recipes root paid entry exit cause why after}
    (run : RefusedSource h before x budget spool m recipes root paid entry exit cause why after) :
    UnchangedAncestry before.session.book after.session.book := by
  rw [run.cut]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem StoppedSource.ancestry {h before tip budget spool m recipes root paid entry exit cause why k p after}
    (run : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after) :
    UnchangedAncestry before.session.book after.session.book := by
  rw [run.cut]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem UnchangedAncestry.money {m params before after} {b : Boundary m params}
    (ancestry : UnchangedAncestry before after) (money : SessionMoney b before) : SessionMoney b after :=
  money.reframe ancestry.active ancestry.session ancestry.tips

theorem UnchangedAncestry.assurance {before after} (cut : UnchangedAncestry before after) :
    after.current.active.image.batchEntries = before.current.active.image.batchEntries ∧
    (Selection.eligible after).flatMap (·.path.image.batchEntries) =
      (Selection.eligible before).flatMap (·.path.image.batchEntries) := by
  rw [cut.active,cut.eligible]
  exact ⟨rfl,rfl⟩

theorem RefusedSource.ownership {h before x budget spool m recipes root paid entry exit cause why after d}
    (run : RefusedSource h before x budget spool m recipes root paid entry exit cause why after)
    (owner : OwnedBy before d) : OwnedBy after d := by
  rw [run.cut]
  exact ⟨owner.providers,owner.owner⟩

theorem StoppedSource.ownership {h before tip budget spool m recipes root paid entry exit cause why k p after d}
    (run : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after)
    (owner : OwnedBy before d) : OwnedBy after d := by
  rw [run.cut]
  exact ⟨owner.providers,owner.owner⟩

/-- Reusing the consumed submission fails before any check; a fresh
    receipt at the returned journal is required even for the same parent. -/
theorem RefusedSource.staleRetry {h before x budget spool m recipes root paid entry exit cause why after}
    (failed : RefusedSource h before x budget spool m recipes root paid entry exit cause why after)
    (own : SubmissionOwner x before)
    {retry a b t} (access : TurnAccess h after exit a) (belongs : SubmissionAccess h x a b)
    (release : TurnRelease h after b t) :
    validate h x retry [] exit = .ok (.error .stale) t := by
  apply validate_staleSubmission access belongs _ release
  rw [failed.cut]
  exact SubmissionOwner.retired own

/-- The nomination that consumed private work is retired even though no
    part of that work was installed. An old-ticket retry performs no check. -/
theorem StoppedSource.staleRetry {h before tip budget spool m recipes root paid entry exit cause why k p after}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after)
    {choice : Ticket} {retry capacity a b t charges}
    (access : TurnAccess h after exit a)
    (accounted : AccountingRead after.session.batch a b charges)
    (release : TurnRelease h after b t) :
    ∃ q, install h choice retry capacity exit = .ok (.ok q) t ∧ q.committed = false ∧
      q.refusal = some .stale ∧ q.progress = 0 ∧ q.installed.state = p.installed.state ∧
      q.installed.accounting = charges := by
  have retired : after.nomination = none := congrArg (·.nomination) failed.cut
  obtain ⟨q,ran,committed,cause,progress,view,ledger⟩ := install_staleNomination access retired accounted release
  exact ⟨q,ran,committed,cause,progress,
    view.trans ((congrArg (·.image.phase) failed.ancestry.active).trans failed.view.symm),ledger⟩

/-- Recovery from a lifetime stop uses the same attached owner in individual
    mode. Its actual mode change and selector retirement preserve source
    history and never restore the spent batch credit. -/
theorem StoppedSource.resumeIndividual {h before tip budget spool m recipes root paid entry exit k p after d}
    {requested available issued}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit
      (.ownerQuota requested available issued) (NU8BatchOwner.lifetimeQuota requested available issued) k p after)
    (owned : OwnedBy before d)
    {start a b t} (since : OwnerContinues d exit start) (access : TurnAccess h after start a)
    (mode : NU8BatchOwner.setMode d.handle none a = .ok () b)
    (release : TurnRelease h (installedLive after (attempted after.session.book)) b t)
    (entryFrame : OwnerContinues d start a) (exitFrame : OwnerContinues d b t) :
    setAuthorization h .individual start = .ok (.ok ()) t ∧
      (let ready := installedLive after (attempted after.session.book)
       OwnedBy ready d ∧ SelectorHistory m recipes root paid ready.session.book ∧
         UnchangedAncestry before.session.book ready.session.book ∧ OwnerContinues d exit t) := by
  have bound := failed.ownership owned
  exact ⟨setIndividual_owned access bound.owner mode release,⟨bound.providers,bound.owner⟩,failed.history.attempted,
    ⟨failed.ancestry.active,failed.ancestry.tips,failed.ancestry.eligible,failed.ancestry.session⟩,
    since.trans (entryFrame.trans ((d.lock.mode_history mode).trans exitFrame))⟩

theorem UnchangedAncestry.receiveRetained {h : Handle} {before : Book} {after : NU8Core.Live}
    {m recipes root paid exit}
    (kept : UnchangedAncestry before after.session.book)
    (history : SelectorHistory m recipes root paid after.session.book)
    {parent : Tip} {source read middle finish}
    (found : findTip before parent.rank = some parent) (range : Opening.Receivable source)
    (access : TurnAccess h after exit read) (unlock : TurnUnlock h read middle)
    (receive : Opening.ReceiveAccess h after parent.rank source middle finish) :
    ∃ token, retained h parent.rank exit = .ok (.ok token) middle ∧
      At (NU8Core.receive h token source) middle (fun result t =>
        t = finish ∧ ∃ next x, result = .ok x ∧ Opening.Received h after next parent.rank source x ∧
          Opening.Installed h next t) := by
  have keptTip : findTip after.session.book parent.rank = some parent := by
    simpa only [findTip,kept.tips] using found
  obtain ⟨_,_,lookup,rfl,token,rfl,usable⟩ := Opening.retained_complete access keptTip unlock
  exact ⟨token,lookup,Opening.receive_complete usable
    (history.rankBound parent (List.mem_of_find?_eq_some keptTip)) range receive⟩

/-- Count actual reached debits on a failed original; pre-append reservations
    remain charged. Administrative annotation and cleanup may not issue work. -/
theorem RefusedSource.debits {h before x budget spool m recipes root paid entry exit cause why after d log}
    (failed : RefusedSource h before x budget spool m recipes root paid entry exit cause why after)
    (bound : OwnedBy before d)
    (frame : RecordedCompleteFrame d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool
      before.session.book (owner before.session.book) (request x) entry)
    (outside : ∀ t, completeM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      before.session.book (owner before.session.book) (request x) entry =
      .ok (attempted before.session.book,classify (.modern why)) t → OwnerContinues d t exit) :
    OwnedBy after d ∧ ∃ cs,
      RecordedVisitCharges d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
        (recordedCompleteVisits d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
          (owner before.session.book) (request x) entry) cs ∧
      (d.lock.state entry).Charges (d.lock.state exit) cs := by
  obtain ⟨t,_,parent,registry,ran,_,_⟩ := failed.reached
  have checked : completeM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      before.session.book (owner before.session.book) (request x) entry =
      .ok (attempted before.session.book,classify (.modern why)) t := by
    simp only [completeM,registry]
    exact bind_run ran rfl
  have recorded := checked
  rw [bound.validators (log := log)] at recorded
  obtain ⟨cs,observed,debited⟩ := recorded_completion_charges frame recorded
  exact ⟨failed.ownership bound,cs,observed,debited.frame .same (outside t checked)⟩

/-- The actual ordered trace includes all completed private work as well as
    the reached failure. It is not replaced by a run from a fresh owner. -/
theorem StoppedSource.debits {h before tip budget spool m recipes root paid entry exit cause why k p after d log}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after)
    (bound : OwnedBy before d)
    (frame : RecordedTraceFrame d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool
      before.session.book (ticket before.session.book tip) entry)
    (outside : ∀ out t, publishM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      before.session.book (ticket before.session.book tip) entry = .ok out t → OwnerContinues d t exit) :
    OwnedBy after d ∧ ∃ cs,
      RecordedVisitCharges d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
        (recordedPublishVisits d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
          (ticket before.session.book tip) entry) cs ∧ (d.lock.state entry).Charges (d.lock.state exit) cs := by
  obtain ⟨_,t,_,_,rewind,work,picked,_,_⟩ := failed.reached
  have ran := publish_stopped picked rfl rewind (work.stopped 0)
  have recorded := ran
  rw [bound.validators (log := log)] at recorded
  obtain ⟨cs,observed,debited⟩ := recorded_publication_charges frame recorded
  exact ⟨failed.ownership bound,cs,observed,debited.frame .same (outside _ t ran)⟩

/-- Once this same owner is closed, the stopped replay's exact debit slice
    is in its lifetime ledger. The monetary spine is the incumbent's,
    not the hypothetical holdings of the rejected private child. -/
theorem StoppedSource.settledMoney {h before tip budget spool m recipes root paid entry exit cause why k p after d log cap params}
    {b : Boundary m params} {ledger : Parallel.SpendBatch.OwnedSession cap} {path : ledger.Coordinates}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after)
    (bound : OwnedBy before d) (money : SessionMoney b before.session.book)
    (frame : RecordedTraceFrame d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool
      before.session.book (ticket before.session.book tip) entry)
    (outside : ∀ out t, publishM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      before.session.book (ticket before.session.book tip) entry = .ok out t → OwnerContinues d t exit)
    (closed : Closed d path) (later : OwnerContinues d exit d.last) :
    OwnedBy after d ∧ SessionMoney b after.session.book ∧ ∃ cs,
      RecordedVisitCharges d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
        (recordedPublishVisits d ⟨before.old,log,none,budget⟩ (some Ironwood.LocalDecision.check) spool before.session.book
          (ticket before.session.book tip) entry) cs ∧ SessionDebits d entry exit cs path := by
  obtain ⟨owner,cs,seen,charged⟩ := failed.debits bound frame outside
  exact ⟨owner,failed.ancestry.money money,cs,seen,sessionDebits charged closed later⟩

theorem StoppedSource.accounting {h before tip budget spool m recipes root paid entry exit cause why k p after d}
    (failed : StoppedSource h before tip budget spool m recipes root paid entry exit cause why k p after)
    (bound : OwnedBy before d) :
    ∃ u v snap, (d.lock.state u).Continues snap ∧ snap.Continues (d.lock.state v) ∧
      p.installed.accounting.issued = snap.owner.issued.size ∧ p.installed.accounting.cap = d.handle.cap ∧
      p.installed.accounting.pending = snap.owner.issued.size - snap.rows.size := by
  obtain ⟨_,_,u,v,_,_,_,read,_⟩ := failed.reached
  rw [bound.owner] at read
  obtain ⟨snap,early,late,issued,cap,pending⟩ := read.owner d.lock
  exact ⟨u,v,snap,early,late,issued,cap,pending⟩

end Zcash.Validator.NU8.Proofs
