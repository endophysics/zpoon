module

public import Zcash.Runtime.NU8SelectionSession
import all Zcash.Runtime.NU8SelectionSessionWire
import all Zcash.Runtime.NU8CapacityCharged

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Selection.LiveBook (CompleteCall PublishCall)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication

/-- The accounting index is the one read by the allocated owner. At an
exterior effect the owner may continue, but no new reservation is hidden
in reference reads, report delivery or spool disposal. -/
structure SelectorOwnerGap (d : Deployment) (s t : World) : Prop where
  continuation : OwnerContinues d s t
  noReservation : (d.lock.state t).owner.issued.size = (d.lock.state s).owner.issued.size

theorem SelectorOwnerGap.extend {d m root action old memo book xs origin s t trace}
    (gap : SelectorOwnerGap d s t) (prior : RecordedPrefix d m root action old memo book xs origin s trace) :
    RecordedPrefix d m root action old memo book xs origin t trace :=
  .interleave prior gap.continuation gap.noReservation

/-- Payment is derived from the exact selected inner worker and its actual
owner retirement, never from a caller's classification of accepted rows. -/
theorem recorded_local_modern_paid {e : Endpoint} {oldBook : Book} {c : Controller} {x : Request}
    {d budget log check s t out}
    (providers : e.providers = d.providers) (chosen : e.action = some check)
    (ran : (e.validators (oldBook.current.generation + budget)).modern c.session (modernScope c x) s =
      .ok (.ok out) t)
    (retirement : ∀ observed :
      (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ (some check) e.attempts oldBook).modern
        c.session (modernScope c x) s = .ok (.ok out) t,
      ActionCallRetirement d ⟨e.historical,log,e.memo,budget⟩ check e.attempts oldBook
        (.modern c.session (modernScope c x) out) s t observed) :
    ∀ entry ∈ out.assurance.entries, d.Paid entry := by
  have observed : (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ (some check) e.attempts oldBook).modern
      c.session (modernScope c x) s = .ok (.ok out) t := by
    simpa only [Endpoint.validators,recordedSelector,recordedSelectionChecks,recordedValidators,providers,chosen] using ran
  exact action_paid_call (call := .modern c.session (modernScope c x) out) (retirement observed)

/-- Narrow owner obligations, restricted to the exact reached delta:
ordinary effects are passive, an entered validator supplies its wire
frame, and its actual successful return is inspected for retirement. -/
structure SelectorDeltaOwner (d : Deployment) (m : Meaning) (e : Endpoint) (book next : Book) (s t : World) where
  providers : e.providers = d.providers
  log : IO.Ref (Array Json)
  mode : ∀ {handle mode}, NU8BatchOwner.setMode handle mode s = .ok () t →
    next = attempted book → handle = d.handle
  complete : ∀ key x budget (result : Book × Chain.Historical.Selection.Status), next = result.1 →
    completeM (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book) book key x s = .ok result t →
    RecordedCompleteFrame d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book key x s ∧
      ∀ call a w (hit : CompleteCall (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book)
        book key x s t call a w),
        RecordedCallEvidence d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book m call a w hit.returns
  publish : ∀ key budget (result : Result), next = result.book →
    publishM (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book) book key s = .ok result t →
    RecordedTraceFrame d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book key s ∧
      (result.status = .published → RecordedPublishExchanges d ⟨e.historical,log,e.memo,budget⟩ e.action m) ∧
      (result.status = .published → ∀ call a w
        (hit : PublishCall (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book)
          book key s t call a w),
        RecordedCallEvidence d ⟨e.historical,log,e.memo,budget⟩ e.action e.attempts book m call a w hit.returns)

private theorem SelectorDeltaOwner.validators {d m e budget book next s t}
    (services : SelectorDeltaOwner d m e book next s t) :
    e.validators (book.current.generation + budget) =
      recordedSelector d ⟨e.historical,services.log,e.memo,budget⟩ e.action e.attempts book := by
  unfold Endpoint.validators recordedSelector recordedSelectionChecks recordedValidators
  rw [services.providers]

theorem SelectorDelta.recorded {d m e root book next xs origin s t trace}
    (delta : SelectorDelta e book next s t)
    (services : SelectorDeltaOwner d m e book next s t)
    (prior : RecordedPrefix d m root e.action e.historical e.memo book xs origin s trace) :
    ∃ ys history, RecordedPrefix d m root e.action e.historical e.memo next ys origin t history := by
  cases delta with
  | unchanged => exact ⟨_,_,prior⟩
  | configure limits => exact ⟨_,_,.configure prior limits⟩
  | cancel => exact ⟨_,_,.cancel prior⟩
  | mode handle mode ran =>
    have same := services.mode ran rfl
    exact ⟨_,_,.mode prior (same ▸ ran)⟩
  | receive notice rank ran => exact ⟨_,_,.receive prior ran⟩
  | detach rank ran => exact ⟨_,_,.detach prior ran⟩
  | check key x budget status ran =>
    rw [services.validators] at ran
    obtain ⟨frame,evidence⟩ := services.complete key x budget (_,status) rfl ran
    exact ⟨_,_,.complete prior services.log budget e.attempts frame ran evidence⟩
  | publish key budget result ran =>
    rw [services.validators] at ran
    obtain ⟨frame,laws,evidence⟩ := services.publish key budget result rfl ran
    exact ⟨_,_,.publish prior services.log budget e.attempts frame ran laws evidence⟩

/-- Framing of the actual finite prefix. It only classifies the owner
operations observed inside each command; no prebuilt recorded book or
successful worker return is a field. -/
structure SelectorOwnerServices (d : Deployment) (m : Meaning) (old : BranchProbe.Providers)
    (modern : NU8Acceptance.Providers) (action : Option NU8Acceptance.ActionCheck)
    (replay : NU8Prefix.Replay) (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader) where
  eof : ∀ {state s t u z}, (installed.get : IO _) s = .ok state t →
    reader.readMeasured t = .ok .eof u → (installed.get : IO _) u = .ok state z → SelectorOwnerGap d s z
  line : ∀ {state next : NU8Selection.Session} {s u v w z invocation attempts},
    AttemptSpoolOpened attempts u v →
    SelectorDelta ⟨old,modern,action,attempts,none⟩ state.book next.book v w →
    NU8Selection.serveIteration replay installed old modern action id (fun _ => none) none reader
      invocation s = .ok (some (invocation+1)) z →
    SelectorOwnerGap d s v ∧ Nonempty (SelectorDeltaOwner d m ⟨old,modern,action,attempts,none⟩ state.book next.book v w) ∧
      SelectorOwnerGap d w z

theorem SelectorSessionRun.recorded {d m root old modern action replay installed reader commands invocation
    state s final exit xs origin trace}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (prior : RecordedPrefix d m root action old none state.book xs origin s trace) :
    ∃ publications commands, RecordedPrefix d m root action old none final.book publications origin exit commands := by
  induction ran generalizing xs trace with
  | eof readState readEOF final => exact ⟨xs,trace,(host.eof readState readEOF final).extend prior⟩
  | next _ _ _ _ spool delta turn _ ih =>
    obtain ⟨before,⟨owner⟩,after⟩ := host.line spool delta turn
    obtain ⟨ys,history,recorded⟩ := delta.recorded owner (before.extend prior)
    exact ih (after.extend recorded)

/-- The returned book retains the real cumulative charge ledger. A failed
private replay has the same owner lifetime on later retry, even if a stale
submission or an audit command intervenes. -/
theorem SelectorSessionRun.recorded_charges {d m root old modern action replay installed reader commands invocation
    state s final exit xs origin trace}
    (ran : SelectorSessionRun old modern action replay installed reader commands invocation state s final exit)
    (host : SelectorOwnerServices d m old modern action replay installed reader)
    (prior : RecordedPrefix d m root action old none state.book xs origin s trace) :
    ∃ publications commands charges,
      RecordedPrefix d m root action old none final.book publications origin exit commands ∧
      RecordedPrefixCharges d action commands charges ∧ (d.lock.state origin).Charges (d.lock.state exit) charges := by
  obtain ⟨publications,commands,recorded⟩ := ran.recorded host prior
  obtain ⟨charges,indexed,paid⟩ := recorded.accounted
  exact ⟨publications,commands,charges,recorded,indexed,paid⟩

/-- Cook the start of the actual recorded prefix from the worker's checked
cut and allocated owner, not a purported history of later commands. -/
theorem selector_worker_recorded_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop)
    (commands : List SelectorInput)
    (reports : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ (d : Deployment) (host : SelectorSessionHost setup.providers modern options.authorization.action
          replay installed stream m recipes deterministic replay.controller.active d.Paid startup.config),
          host.ready commands 1 initial z ∧ d.handle.session = session ∧ batch = some d.handle ∧
          RecordedRoot d options.authorization.action m replay.controller.active ∧
          Nonempty (SelectorOwnerServices d m setup.providers modern options.authorization.action replay installed stream))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (d : Deployment)
        (beginAt exit : World) (publications : List Publication) (trace : List RecordedCommand)
        (charges : List NU8BatchOwner.Charge),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay d.handle.session (some d.handle)) beginAt returned exit ∧
        RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
          returned.book publications beginAt exit trace ∧
        RecordedPrefixCharges d options.authorization.action trace charges ∧
        (d.lock.state beginAt).Charges (d.lock.state exit) charges) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := reports setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed beginAt handoff
  obtain ⟨d,host,initial,eq,owner,cut,⟨ownerServices⟩⟩ := handoff
  subst session batch
  obtain ⟨final,exit,ran⟩ := host.run checked.1.1 initial
  have prior : RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
      (selectorInitial replay d.handle.session (some d.handle)).book [] beginAt beginAt [] :=
    .start ⟨.missing,0,none⟩ rfl cut
  obtain ⟨pubs,trace,charges,recorded,charged,debited⟩ := ran.recorded_charges ownerServices prior
  exact ran.frames ⟨setup,replay,modern,installed,stream,d,beginAt,exit,pubs,trace,charges,checked,ran,recorded,charged,debited⟩
end Zcash.Runtime.NU8Capacity.Selection
