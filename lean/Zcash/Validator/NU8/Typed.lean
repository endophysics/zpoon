import Zcash.Validator.NU8
import Zcash.Validator.NU8Worker
import Zcash.Validator.NU8.Opening
import Zcash.Runtime.NU8SelectionSessionLocal
import Zcash.Runtime.NU8SessionMoney
import Zcash.Runtime.NU8SessionCharges
import Zcash.Experimental.NU8.Acceptance.ConcreteSha

namespace Zcash.Validator.NU8.Proofs

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8AttemptCapacity
open Zcash.Runtime.NU8SourceSupply Zcash.Runtime.NU8SourceOperating
open Zcash.Validation.Historical.Ironwood

open Zcash.Experimental.NU8.Selection
open Zcash.Runtime.NU8Capacity.Selection
open Zcash.Runtime.NU8BatchPublication (Deployment Closed OwnerContinues)
open Zcash.Validator.NU8Worker
open Zcash.Chain.Historical
open Resources.RouteCapacity
open Zcash.Experimental.NU8.Monetary (Boundary SelectionLaws publicationInputs)

abbrev endpointFor := endpoint LocalDecision.check

/-- At the public genesis, source history starts at the installed genesis,
    and both historical and modern source interpretations use its selected
    keys. Future attempts may change the spool, not the profile. -/
theorem _root_.Zcash.Validator.NU8.Opening.Opened.sourceCut {sdk raw} {c : Config}
    {deployment : NU8SourceOpening.DeploymentSource sdk c.profile raw c.legacyH600 (some 0)}
    {keys} {h : Handle} {t}
    (opened : Opening.Opened deployment keys h t) (residual : Meaning) (recipes : SourcePlan)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) :
    let m := concreteMeaning keys.sapling residual
    ∃ (state : NU8Core.Live) (root : Branch.Path),
      Opening.Installed h state t ∧ SelectorHistory m recipes root paid state.session.book ∧
      (∀ spool, ∃ profile : LocalSelectorProfile m (endpointFor state spool),
        profile.sdk = sdk ∧ profile.sapling = keys.sapling ∧ profile.modern.keys = keys.sapling ∧
        profile.phgr = keys.phgr ∧ profile.groth = keys.groth16) ∧
      state.session.batch = state.modern.batch := by
  obtain ⟨state,genesis,session,_,batch,installed,source,started,keysAt,batchAt,selectedBatch,_,_,_,modern,modernKey,_⟩ :=
    opened.reached
  obtain ⟨_,_,_,_,_,origin,_,_,_,_⟩ := source.original
  let root : Branch.Path := ⟨genesis,[]⟩
  let past : Branch.Controller := ⟨root,0⟩
  let setup : NU8Prefix.ReplaySetup := ⟨genesis,deployment.admission.consensus,deployment.deployment,0,state.old⟩
  let replay : NU8Prefix.Replay := ⟨genesis,setup.consensus,past⟩
  let m := concreteMeaning keys.sapling residual
  have meaning := concreteMeaning.operations keys.sapling residual
  have history : HistoricalReplay m (.actionFull true) setup (fun _ => "") replay :=
    ⟨rfl,rfl,rfl,⟨origin.2.1,origin.1,.here,by
      intro edge mem
      change edge ∈ ([] : List Branch.Edge) at mem
      cases mem⟩⟩
  refine ⟨state,root,installed,?_,?_,batchAt.trans selectedBatch.symm⟩
  · rw [started]
    exact SelectorHistory.started recipes paid session c.limits history
  · intro spool
    let history : SourceHistorical.LocalProfile m state.old sdk keys.sapling keys.phgr keys.groth16 :=
      ⟨keysAt.execution,keysAt.localHash,keysAt.script,keysAt.challenge,keysAt.state,keysAt.signatures,
        keysAt.sapling,keysAt.phgr,keysAt.groth,meaning.sha.trans (funext Digest.sha_eq_model),
        meaning.sinsemilla,meaning.pedersen⟩
    exact ⟨⟨sdk,keys.sapling,keys.phgr,keys.groth16,history,modern,rfl,meaning⟩,rfl,rfl,modernKey,rfl,rfl⟩

/-- Request read directly from the opaque public submission. In full-local
mode the runtime, not the caller, realizes its authorization requests. -/
def request (x : Submission) : Request := ⟨x.rank,⟨x.source,[]⟩⟩

/-- Physical operations before validation, ending at the actual spool and
reason cell allocated by this invocation. -/
structure CheckAccess (h : Handle) (before : NU8Core.Live) (x : Submission)
    (spool : Report.Attempts) (s entry : World) : Prop where
  reached : ∃ a b reason, TurnAccess h before s a ∧ SubmissionAccess h x a b ∧
    RecordsOpened spool reason b entry

/-- Physical operations after the selector returns. Nothing here asks for
a proof check, a row of local answers, or a successful selector dispatch. -/
def CheckExit (h : Handle) (before : NU8Core.Live) (x : Submission) (budget : Nat)
    (spool : Report.Attempts) (entry : World) (live : World → Prop) : Prop :=
  ∀ book t, completeM ((endpoint LocalDecision.check before spool).validators
      (before.session.book.current.generation + budget)) before.session.book
      (owner before.session.book) (request x) entry = .ok (book,.checked) t →
    live t → ∃ u v, discardSpool spool t = .ok () u ∧
      TurnRelease h (checkedLive before book) u v ∧ live v

structure CheckedSource (h : Handle) (before : NU8Core.Live) (x : Submission) (budget : Nat)
    (spool : Report.Attempts) (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) (entry exit : World)
    (r : Retained) (after : NU8Core.Live) : Prop where
  reached : ∃ tip t u,
    RetainedToken h after.session.book tip r ∧ findTip after.session.book x.rank = some tip ∧
    r.rank = x.rank ∧ r.source = some x.source ∧
    RetainedPath m recipes root paid after.session.book.current.session tip.path ∧
    completeM ((endpoint LocalDecision.check before spool).validators (before.session.book.current.generation + budget))
      before.session.book (owner before.session.book) (request x) entry = .ok (after.session.book,.checked) t ∧
    discardSpool spool t = .ok () u ∧ TurnRelease h after u exit
  history : SelectorHistory m recipes root paid after.session.book
  active : after.session.book.current.active = before.session.book.current.active
  providers : after.old = before.old ∧ after.modern = before.modern
  batch : after.session.batch = before.session.batch

/-- The locally admissible original reaches the public validator, including
the mandatory attempt spool, and its exact bytes and derived source path are
retained at that ordinal. The handle still has the incumbent installed. -/
theorem validate_complete {h : Handle} {before : NU8Core.Live} {x : Submission} {budget spool s entry m recipes root paid
    live deterministic host parent price}
    {profile : LocalSelectorProfile m (endpoint LocalDecision.check before spool)}
    {effects : Effects before.modern live}
    (own : SubmissionOwner x before)
    (prior : SelectorHistory m recipes root paid before.session.book)
    (registered : checkedAt before.session.book (owner before.session.book) (request x) = .ok parent)
    (source : LocalSelectorCandidate (endpoint LocalDecision.check before spool) m recipes profile
      deterministic effects host before.session.book budget paid (parentAt before.session.book parent)
      (request x) entry price)
    (room : 0 < budget) (funded : Covers host price)
    (access : CheckAccess h before x spool s entry) (initial : live entry)
    (release : CheckExit h before x budget spool entry live) :
    At (validate h x budget []) s (fun result t => live t ∧
      ∃ r after, result = .ok r ∧ CheckedSource h before x budget spool m recipes root paid entry t r after) := by
  let book := before.session.book
  let e := endpoint LocalDecision.check before spool
  have room' : (parentAt book parent).generation < book.current.generation + budget := by
    exact Nat.lt_add_of_pos_right room
  obtain ⟨supply,_,t,ran,alive,ok,rfl,authorized⟩ := source.checked (root := root) room' funded initial
  let tip : Tip := ⟨x.rank,(Zcash.Experimental.NU8.Selection.install ok).active⟩
  let next : Book := {attempted book with tips := tip :: book.tips}
  have accepted : completeM (e.validators (book.current.generation + budget)) book (owner book)
      (request x) entry = .ok (next,.checked) t := by
    have admitted : checkedAt book (owner book) (request x) = .ok parent := registered
    simp only [completeM,admitted]
    exact bind_run ran rfl
  have found : findTip next x.rank = some tip := by simp [next,findTip,tip]
  obtain ⟨_,_,parentMem,_,_⟩ := (Registry.checkedAt_info registered).2
  have history := prior.complete (e := e) (effects := effects) (budget := budget) (s := entry)
    (key := owner book) (x := request x)
    (fun p registry => by rw [registered] at registry; cases registry; exact ⟨price,funded,supply⟩) initial
  obtain ⟨result,_,done,_,kept⟩ := history
  have bookEq : result.1 = next := congrArg Prod.fst (EST.Out.ok.inj (done.symm.trans accepted)).1
  obtain ⟨a,b,reason,locked,key,opened⟩ := access.reached
  obtain ⟨u,v,closed,unlocked,hv⟩ := release next t accepted alive
  obtain ⟨r,returned,token⟩ :=
    validate_success locked key own opened accepted found closed unlocked
  obtain ⟨rank,_,original⟩ := token.indices
  have input : r.source = some x.source := original
  exact ⟨.ok r,v,returned,hv,r,checkedLive before next,rfl,
    ⟨⟨tip,t,u,token,found,rank,input,authorized (prior.retained.valid parent parentMem),accepted,closed,unlocked⟩,
      bookEq ▸ kept.1,rfl,⟨rfl,rfl⟩,rfl⟩⟩

theorem _root_.Zcash.Runtime.NU8Capacity.Selection.SelectorHistory.rankBound
    {m recipes root paid book} (prior : SelectorHistory m recipes root paid book) :
    ∀ tip ∈ book.tips, tip.rank ≤ book.journal.notices.length := by
  intro tip member
  by_cases zero : tip.rank = 0
  · simp [zero]
  · obtain ⟨notice,_,found,_⟩ := prior.retained.origin tip member zero
    exact prior.numbered _ notice found

/-- Reception contributes only its immutable notice. The next check
derives admission at that same retained parent and consumes the fresh
submission owner; callers do not build a notice, packet or check result. -/
theorem validate_received_complete {h : Handle} {before after : NU8Core.Live} {x : Submission} {raw budget spool s entry m recipes root
    paid live deterministic host parent price}
    {profile : LocalSelectorProfile m (endpointFor after spool)}
    {effects : Effects after.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (received : Opening.Received h before after parent.rank raw x)
    (found : findTip before.session.book parent.rank = some parent)
    (fresh : Chain.Historical.Selection.first before.session.book.journal ⟨parent.rank,raw⟩ = none)
    (range : Opening.Receivable raw)
    (source : LocalSelectorCandidate (endpointFor after spool) m recipes profile deterministic effects host
      after.session.book budget paid (parentAt after.session.book parent) (request x) entry price)
    (room : 0 < budget) (funded : Covers host price)
    (access : CheckAccess h after x spool s entry) (initial : live entry)
    (release : CheckExit h after x budget spool entry live) :
    At (validate h x budget []) s (fun result t => live t ∧
      ∃ r afterCheck, result = .ok r ∧ r.source = some raw ∧
        CheckedSource h after x budget spool m recipes root paid entry t r afterCheck) := by
  have within := prior.rankBound parent (List.mem_of_find?_eq_some found)
  have receipt : Zcash.Experimental.NU8.Selection.receive before.session.book ⟨parent.rank,raw⟩ =
      .ok (after.session.book,x.rank) := by
    simpa [Zcash.Experimental.NU8.Selection.receive, ← received.registered, Nat.not_lt_of_ge within,
      range.nonempty,Nat.not_lt_of_ge range.size] using range.time
  have registry := received.ready found fresh prior.rankBound range []
  exact (validate_complete (submissionOwner_of_receive received.bound) (prior.receive receipt) registry
    source room funded access initial release).weaken fun _ _ ⟨alive,r,after,returned,checked⟩ => by
      obtain ⟨_,_,_,_,_,_,same,_⟩ := checked.reached
      exact ⟨alive,r,after,returned,same.trans (congrArg some received.original),checked⟩

/-- The selected policy computes the ticket; the host supplies only the
physical turn and nonce allocation. The resulting cut has the same book,
verification profile and owner and can be passed directly to install. -/
theorem nominate_complete {h : Handle} {before : NU8Core.Live} {tip : Tip} {nonce : IO.Ref Unit} {s a b t}
    (entry : TurnAccess h before s a)
    (chosen : Zcash.Experimental.NU8.Selection.nominate before.session.book = .ok tip)
    (fresh : (IO.mkRef () : IO _) a = .ok nonce b)
    (leave : TurnRelease h (nominatedLive before (ticket before.session.book tip) nonce) b t) :
    At (nominate h) s (fun result finish =>
      finish = t ∧ ∃ choice after, result = .ok choice ∧
        Nominated after (ticket after.session.book tip) choice ∧
        choice.rank = tip.rank ∧ choice.required = (ticket after.session.book tip).required ∧
        after.session.book = before.session.book ∧ after.old = before.old ∧
        after.modern = before.modern ∧ after.session.batch = before.session.batch) := by
  obtain ⟨choice,ran,saved,rank,cost⟩ := nominate_success entry chosen fresh leave
  have same := nominatedLive_preserves before (ticket before.session.book tip) nonce
  exact ⟨.ok choice,t,ran,rfl,choice,_,rfl,by rw [same.1]; exact saved,rank,
    by rw [same.1]; exact cost,same⟩

/-- Physical operations before the publication dispatch. The saved token
is related to the pure nomination separately, never asserted to publish. -/
structure InstallAccess (h : Handle) (before : NU8Core.Live) (choice : Ticket)
    (spool : Report.Attempts) (s entry : World) : Prop where
  reached : ∃ a b reason, TurnAccess h before s a ∧ TicketAccess choice a b ∧
    RecordsOpened spool reason b entry

def InstallExit (h : Handle) (before : NU8Core.Live) (tip : Tip) (budget : Nat)
    (spool : Report.Attempts) (entry : World) (live : World → Prop) : Prop :=
  ∀ out t, publishM ((endpoint LocalDecision.check before spool).validators
      (before.session.book.current.generation + budget)) before.session.book
      (ticket before.session.book tip) entry = .ok out t →
    out.status = .published → live t → ∃ u v w accounting, discardSpool spool t = .ok () u ∧
      AccountingRead before.session.batch u v accounting ∧
      TurnRelease h (installedLive before out.book) v w ∧ live w

structure InstalledSource (h : Handle) (before : NU8Core.Live) (tip : Tip) (budget : Nat)
    (spool : Report.Attempts) (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : Parallel.SpendBatch.OwnedEntry → Prop) (entry exit : World) (p : Publication)
    (after : NU8Core.Live) : Prop where
  reached : ∃ out t u v,
    publishM ((endpoint LocalDecision.check before spool).validators (before.session.book.current.generation + budget))
      before.session.book (ticket before.session.book tip) entry = .ok out t ∧
    out.status = .published ∧ out.book = after.session.book ∧ p.progress = out.progress ∧
    discardSpool spool t = .ok () u ∧ AccountingRead before.session.batch u v p.installed.accounting ∧
    TurnRelease h after v exit ∧ SelectorPublicationOutcome (endpointFor before spool) m recipes root paid
      before.session.book (ticket before.session.book tip) budget entry t out
  committed : p.committed = true
  refusal : p.refusal = none
  view : p.installed.state = tip.path.image.phase
  selected : Matches after.session.book.current.active tip.path
  best : Chain.Historical.Selection.Best score Tip.rank (eligible before.session.book) tip
  progress : p.progress = (replacement before.session.book.current.active tip.path).length
  tips : after.session.book.tips = before.session.book.tips
  journal : after.session.book.journal = before.session.book.journal
  history : SelectorHistory m recipes root paid after.session.book
  providers : after.old = before.old ∧ after.modern = before.modern
  batch : after.session.batch = before.session.batch

/-- The typed install reruns the source-valid private suffix from the
actual retained common ancestor, commits the greatest-work eligible tip
under the stored tie rule, reads its owner accounting and returns a usable
source cut on the same live handle. -/
theorem install_complete {h : Handle} {before : NU8Core.Live} {choice : Ticket}
    {capacity budget spool s entry m recipes root paid live deterministic host tip}
    {profile : LocalSelectorProfile m (endpoint LocalDecision.check before spool)}
    {effects : Effects before.modern live}
    (prior : SelectorHistory m recipes root paid before.session.book)
    (picked : Zcash.Experimental.NU8.Selection.nominate before.session.book = .ok tip)
    (saved : Nominated before (ticket before.session.book tip) choice)
    (room : (ticket before.session.book tip).required ≤ capacity.getD (ticket before.session.book tip).required)
    (source : LocalSelectorReplacement (endpoint LocalDecision.check before spool) m recipes profile
      deterministic effects host before.session.book tip (budget.getD (ticket before.session.book tip).required)
      paid root "" entry)
    (valid : source.intent = .complete)
    (access : InstallAccess h before choice spool s entry) (initial : live entry)
    (release : InstallExit h before tip (budget.getD (ticket before.session.book tip).required) spool entry live) :
    At (install h choice budget capacity) s (fun result t => live t ∧
      ∃ p after, result = .ok p ∧ InstalledSource h before tip
        (budget.getD (ticket before.session.book tip).required) spool m recipes root paid entry t p after) := by
  obtain ⟨out,t,ran,alive,published,matched,state,best,_⟩ := source.publishes valid prior picked initial
  have supply := (source.lower prior picked initial)
  have dispatch := SelectorPublishSupply.run (paid := paid) (live := live)
    (key := ticket before.session.book tip) (fun other nominee exactKey => by
      cases Except.ok.inj (nominee.symm.trans picked)
      exact supply) initial
  obtain ⟨next,w,again,_,outcome⟩ := dispatch
  obtain ⟨sameResult,sameWorld⟩ := EST.Out.ok.inj (ran.symm.trans again)
  subst next
  subst w
  have history := prior.publication outcome
  obtain ⟨winner,win,_,_,_,_,_,replayed⟩ := outcome.winningTip published
  have done : out.progress = (replacement before.session.book.current.active tip.path).length := by
    cases Except.ok.inj (win.symm.trans picked)
    exact replayed
  have roster : out.book.tips = before.session.book.tips ∧ out.book.journal = before.session.book.journal := by
    cases outcome with
    | stale same _ => rw [same]; exact ⟨rfl,rfl⟩
    | stopped _ _ _ _ _ _ _ same => rw [same]; exact ⟨rfl,rfl⟩
    | published _ _ _ _ _ _ _ _ _ tips journal _ _ _ => exact ⟨tips,journal⟩
  obtain ⟨a,b,reason,locked,key,opened⟩ := access.reached
  obtain ⟨u,v,z,charges,closed,read,unlocked,hz⟩ := release out t ran published alive
  obtain ⟨p,returned,yes,no,progress,view,accounted⟩ :=
    install_success locked saved key room opened ran published closed read unlocked
  exact ⟨.ok p,z,returned,hz,p,installedLive before out.book,rfl,
    ⟨⟨out,t,u,v,ran,published,rfl,progress,closed,accounted ▸ read,unlocked,outcome⟩,yes,no,view.trans state,
      matched,best,progress.trans done,roster.1,roster.2,history,⟨rfl,rfl⟩,rfl⟩⟩

/-- After publication the checked tip can still serve as a parent, whether
it was selected or remains on an eligible or ineligible side branch. -/
theorem InstalledSource.receiveRetained {h before tip budget spool m recipes root paid entry exit p after}
    (published : InstalledSource h before tip budget spool m recipes root paid entry exit p after)
    {parent : Tip} {source read middle finish}
    (kept : findTip before.session.book parent.rank = some parent) (range : Opening.Receivable source)
    (access : TurnAccess h after exit read)
    (unlock : TurnUnlock h read middle)
    (receive : Opening.ReceiveAccess h after parent.rank source middle finish) :
    ∃ token, retained h parent.rank exit = .ok (.ok token) middle ∧
      At (NU8Core.receive h token source) middle (fun result t =>
        t = finish ∧ ∃ next x, result = .ok x ∧ Opening.Received h after next parent.rank source x ∧
          Opening.Installed h next t) := by
  have found : findTip after.session.book parent.rank = some parent := by
    simpa only [findTip,published.tips] using kept
  obtain ⟨_,_,lookup,rfl,token,rfl,cap⟩ := Opening.retained_complete access found unlock
  exact ⟨token,lookup,Opening.receive_complete cap
    (published.history.rankBound parent (List.mem_of_find?_eq_some found)) range receive⟩

/-- Identifies the physical owner of these exact providers and handle.
After a check or installation the same deployment still applies. -/
structure OwnedBy (state : NU8Core.Live) (d : Deployment) : Prop where
  providers : state.modern = d.providers
  owner : state.session.batch = some d.handle

theorem InstalledSource.ownership {h before tip budget spool m recipes root paid entry exit p after d}
    (published : InstalledSource h before tip budget spool m recipes root paid entry exit p after)
    (bound : OwnedBy before d) :
    OwnedBy after d ∧ ∃ u v snap,
      (d.lock.state u).Continues snap ∧ snap.Continues (d.lock.state v) ∧
      p.installed.accounting.issued = snap.owner.issued.size ∧
      p.installed.accounting.cap = d.handle.cap ∧
      p.installed.accounting.pending = snap.owner.issued.size - snap.rows.size := by
  obtain ⟨_,_,u,v,_,_,_,_,_,read,_⟩ := published.reached
  rw [bound.owner] at read
  obtain ⟨snap,early,late,issued,cap,pending⟩ := read.owner d.lock
  exact ⟨⟨published.providers.2.trans bound.providers,published.batch.trans bound.owner⟩,
    u,v,snap,early,late,issued,cap,pending⟩

theorem InstalledSource.individualAccounting {h before tip budget spool m recipes root paid entry exit p after}
    (published : InstalledSource h before tip budget spool m recipes root paid entry exit p after)
    (unowned : before.session.batch = none) :
    p.installed.accounting.authorization = .individual ∧ p.installed.accounting.issued = 0 ∧
      p.installed.accounting.cap = 0 ∧ p.installed.accounting.pending = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,read,_⟩ := published.reached
  rw [unowned] at read
  exact read.individual

theorem CheckedSource.ownership {h before x budget spool m recipes root paid entry exit r after d}
    (checked : CheckedSource h before x budget spool m recipes root paid entry exit r after)
    (bound : OwnedBy before d) : OwnedBy after d :=
  ⟨checked.providers.2.trans bound.providers,checked.batch.trans bound.owner⟩

private theorem ownerEndpoint {state : NU8Core.Live} {d : Deployment} {budget spool log}
    (bound : OwnedBy state d) :
    (endpointFor state spool).validators (state.session.book.current.generation + budget) =
      recordedSelector d ⟨state.old,log,none,budget⟩ (some LocalDecision.check) spool state.session.book := by
  unfold endpointFor endpoint Endpoint.validators recordedSelector
  rw [bound.providers]
  rfl

/-- All reservations from the actual typed contender check are debits on
the same physical owner, identified by their original request and ticket.
`frame` describes only the reached operations of that owner. -/
theorem CheckedSource.debits {h before x budget spool m recipes root paid entry exit r after d log cap}
    {ledger : Parallel.SpendBatch.OwnedSession cap} {path : ledger.Coordinates}
    (checked : CheckedSource h before x budget spool m recipes root paid entry exit r after)
    (bound : OwnedBy before d)
    (frame : RecordedCompleteFrame d ⟨before.old,log,none,budget⟩ (some LocalDecision.check) spool
      before.session.book (owner before.session.book) (request x) entry)
    (outside : ∀ t, completeM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
      before.session.book (owner before.session.book) (request x) entry = .ok (after.session.book,.checked) t →
      OwnerContinues d t exit)
    (closed : Closed d path) (later : OwnerContinues d exit d.last) :
    OwnedBy after d ∧ ∃ cs, RecordedVisitCharges d ⟨before.old,log,none,budget⟩
      (some LocalDecision.check) spool before.session.book
      (recordedCompleteVisits d ⟨before.old,log,none,budget⟩ (some LocalDecision.check) spool before.session.book
        (owner before.session.book) (request x) entry) cs ∧ SessionDebits d entry exit cs path := by
  obtain ⟨_,t,_,_,_,_,_,_,ran,_,_⟩ := checked.reached
  have observed := ran
  rw [ownerEndpoint (log := log) bound] at observed
  obtain ⟨cs,seen,charges⟩ := recorded_completion_charges frame observed
  exact ⟨checked.ownership bound,cs,seen,sessionDebits (charges.frame .same (outside t ran)) closed later⟩

/-- Charges for the private replay remain attached to its own world and
ticket at the returned public install, not to the contender's earlier
check. Closing the owner ledger never refunds the replay. -/
theorem InstalledSource.debits {h before tip budget spool m recipes root paid entry exit p after d log cap}
    {ledger : Parallel.SpendBatch.OwnedSession cap} {path : ledger.Coordinates}
    (published : InstalledSource h before tip budget spool m recipes root paid entry exit p after)
    (bound : OwnedBy before d)
    (frame : RecordedTraceFrame d ⟨before.old,log,none,budget⟩ (some LocalDecision.check) spool
      before.session.book (ticket before.session.book tip) entry)
    (outside : ∀ out t, publishM ((endpointFor before spool).validators
      (before.session.book.current.generation + budget)) before.session.book (ticket before.session.book tip)
      entry = .ok out t → OwnerContinues d t exit)
    (closed : Closed d path) (later : OwnerContinues d exit d.last) :
    OwnedBy after d ∧ ∃ cs, RecordedVisitCharges d ⟨before.old,log,none,budget⟩
      (some LocalDecision.check) spool before.session.book
      (recordedPublishVisits d ⟨before.old,log,none,budget⟩ (some LocalDecision.check) spool before.session.book
        (ticket before.session.book tip) entry) cs ∧ SessionDebits d entry exit cs path := by
  obtain ⟨out,t,_,_,ran,_,_,_,_,_,_⟩ := published.reached
  have observed := ran
  rw [ownerEndpoint (log := log) bound] at observed
  obtain ⟨cs,seen,charges⟩ := recorded_publication_charges frame observed
  exact ⟨(published.ownership bound).1,cs,seen,sessionDebits (charges.frame .same (outside out t ran)) closed later⟩

/-- The non-probabilistic monetary conclusion requires deterministic fresh
checks and already deterministic retained ancestry. A later strict audit
alone cannot furnish that prior certificate. -/
theorem InstalledSource.deterministicMoney {h before tip budget spool m recipes root paid entry exit p after params}
    {boundary : Boundary m params}
    (published : InstalledSource h before tip budget spool m recipes root paid entry exit p after)
    (money : SessionMoney boundary before.session.book) (clean : DeterministicBook before.session.book)
    (rules : SelectionLaws boundary ((endpointFor before spool).validators
      (before.session.book.current.generation + budget)) (publicationInputs before.session.book))
    (fresh : DeterministicChecks ((endpointFor before spool).validators (before.session.book.current.generation + budget))) :
    SessionMoney boundary after.session.book ∧ DeterministicBook after.session.book ∧
      ∃ out t, publishM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
        before.session.book (ticket before.session.book tip) entry = .ok out t ∧
        out.book = after.session.book ∧ SessionPublicationMoney boundary
          ((endpointFor before spool).validators (before.session.book.current.generation + budget))
          before.session.book (ticket before.session.book tip) out := by
  obtain ⟨out,t,_,_,ran,yes,book,_,_,_,_⟩ := published.reached
  obtain ⟨kept,det,asset⟩ := money.publishChecked clean rules fresh ran
  exact ⟨book ▸ kept,book ▸ det,out,t,ran,book,asset yes⟩

/-- Conditional settlement excludes bad events over the original owner's
closed lifetime, including retained eligible ancestry, not merely the rows
created in the successful replacement. -/
theorem InstalledSource.conditionalMoney {h before tip budget spool m recipes root entry exit p after params d cap}
    {boundary : Boundary m params} {ledger : Parallel.SpendBatch.OwnedSession cap} {path : ledger.Coordinates}
    {lifetime : List Parallel.SpendBatch.Observation}
    (published : InstalledSource h before tip budget spool m recipes root d.Paid entry exit p after)
    (prior : SelectorHistory m recipes root d.Paid before.session.book)
    (bound : OwnedBy before d) (money : SessionMoney boundary before.session.book)
    (rules : SelectionLaws boundary ((endpointFor before spool).validators
      (before.session.book.current.generation + budget)) (publicationInputs before.session.book))
    (closed : Closed d path) (included : path.observations ⊆ lifetime)
    (safe : ¬ Parallel.SpendBatch.TranscriptBad lifetime) :
    OwnedBy after d ∧ SessionMoney boundary after.session.book ∧
      ∃ out t, publishM ((endpointFor before spool).validators (before.session.book.current.generation + budget))
        before.session.book (ticket before.session.book tip) entry = .ok out t ∧
        out.book = after.session.book ∧ SessionPublicationMoney boundary
          ((endpointFor before spool).validators (before.session.book.current.generation + budget))
          before.session.book (ticket before.session.book tip) out := by
  obtain ⟨out,t,_,_,ran,yes,book,_,_,_,_⟩ := published.reached
  have rows : ∀ row ∈ LiveBook.entries before.session.book out, d.Paid row := by
    intro row hit
    rcases List.mem_append.mp hit with used | contender
    · exact published.history.retained.current.paid row (by simpa only [book] using used)
    · obtain ⟨other,eligible,used⟩ := List.mem_flatMap.mp contender
      exact (prior.retained.valid other (Registry.eligible_iff.mp eligible).1).paid row used
  obtain ⟨kept,asset⟩ := money.publish rules ran yes (paid_excludes closed included rows safe)
  exact ⟨(published.ownership bound).1,book ▸ kept,out,t,ran,book,asset⟩

end Zcash.Validator.NU8.Proofs
