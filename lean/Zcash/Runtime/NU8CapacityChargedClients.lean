import Zcash.Runtime.NU8CapacityCharged
import Zcash.Runtime.NU8SelectedSource
import Zcash.Runtime.NU8MonetaryCharges

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Experimental.NU8.Parallel.SpendBatch hiding Ticket
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Selection.LiveBook (Call PublishCall)
open NU8BatchPublication NU8MonetaryPublication
open NU8BatchOwner (Charge)

/-- The CLI install and terminal report carry an exact witness of the
   selected return, with its validation endpoint before any output IO. -/
def ServedSelection (e : Endpoint) (replay : NU8Prefix.Replay) (installed : IO.Ref NU8Selection.Session)
    (ss : NU8Selection.Session) (line : String) (invocation : Nat) (key : Ticket) (budget : Nat) (s : World)
    (post : Result → World → Prop) : Prop :=
  At (servedPublication e replay installed ss line invocation) s (fun next _ =>
    ∃ (result : Result) (publishedAt : World),
      publishM (e.validators (ss.book.current.generation + budget)) ss.book key s = .ok result publishedAt ∧
      next = {ss with book := result.book, saved := none} ∧ result.status = .published ∧ post result publishedAt)

abbrev Endpoint.invocation (e : Endpoint) (log : IO.Ref (Array Json)) (budget : Nat) : Invocation :=
  ⟨e.historical,log,e.memo,budget⟩

theorem endpoint_recorded_selector {e : Endpoint} {d : Deployment} {check log budget book}
    (providers : e.providers = d.providers) (chosen : e.action = check) :
    e.validators (book.current.generation + budget) = recordedSelector d (e.invocation log budget) check e.attempts book := by
  cases e
  cases providers
  cases chosen
  rfl

/-- Concatenate prior and selected debits on one owner, at the exact
   indices in the closed path. A stale call cannot replace that path or
   reset its earlier reservations. -/
def CumulativeDebits (d : Deployment) (i : Invocation) (check : Option NU8Acceptance.ActionCheck)
    (attempts : NU8Report.Attempts) (book : Book) (key : Ticket) (origin s t : World)
    {owner : OwnedSession cap} (path : owner.Coordinates) (before : List Charge → Prop) : Prop :=
  ∃ earlier selected, before earlier ∧
    RecordedVisitCharges d i check attempts book (recordedPublishVisits d i check attempts book key s) selected ∧
    (d.lock.state origin).Charges (d.lock.state t) (earlier ++ selected) ∧
    ∀ c ∈ earlier ++ selected, ∃ entry : OwnedEntry, path.entries[c.ticket.sequence]? = some entry ∧
      entry.request = c.request

private theorem append_debits {d i check attempts book key origin s t result before cs}
    {owner : OwnedSession cap} {path : owner.Coordinates} (closed : Closed d path)
    (prefixTrace : before cs) (prefixDebits : (d.lock.state origin).Charges (d.lock.state s) cs)
    (frame : RecordedTraceFrame d i check attempts book key s)
    (ran : publishM (recordedSelector d i check attempts book) book key s = .ok result t)
    (remaining : OwnerContinues d t d.last) :
    CumulativeDebits d i check attempts book key origin s t path before := by
  obtain ⟨fresh,observed,debits⟩ := recorded_publication_charges frame ran
  have joint := prefixDebits.append debits
  exact ⟨cs,fresh,prefixTrace,observed,joint,fun c mem => closed.charged remaining (joint.issued c mem).2⟩

/-- Take the same `publishM` result and world exported by `publish_recorded_money`.
   No successful pre-existing settlement, terminal payment, or qualified
   authorization for that result is supplied by the caller. -/
theorem native_served_charged {e d replay installed ss line invocation key budget s m root origin xs vs log}
    {post : Result → World → Prop}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (served : ServedSelection e replay installed ss line invocation key budget s
      (fun result t => ReportOrigin e replay ss root ∧ post result t))
    (providers : e.providers = d.providers) (mode : e.action = none)
    (session : ss.book.current.session = d.handle.session)
    (prior : Execution d m root (.selection ss.book) xs origin s vs)
    (priorFrames : VisitFrames vs) (closed : Closed d path)
    (frame : RecordedTraceFrame d (e.invocation log budget) none e.attempts ss.book key s)
    (modern : WorkerExchanges d.providers m)
    (historical : NativeHistoricalExchanges m d.providers (e.invocation log budget))
    (retirement : ∀ t call a w (hit : PublishCall (recordedSelector d (e.invocation log budget) none e.attempts ss.book)
      ss.book key s t call a w), NativeCallRetirement d (e.invocation log budget) e.attempts ss.book call a w hit.returns)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book key s = .ok result t →
      OwnerContinues d t d.last) :
    ServedSelection e replay installed ss line invocation key budget s (fun result t =>
      post result t ∧ ReportOrigin e replay ss root ∧ ss.book.current.session = d.handle.session ∧
      (∀ previous ∈ xs, Publication.Supported d m root previous) ∧
      LiveBook.Sound m root d.Paid result.book ∧ Publication.Supported d m root (.selection ss.book key result) ∧
      CumulativeDebits d (e.invocation log budget) none e.attempts ss.book key origin s t path (VisitCharges d vs)) := by
  obtain ⟨earlier,observed,debited⟩ := prior.timeline.accounted priorFrames
  apply served.weaken
  intro next reportAt
  rintro ⟨result,t,ran,installed,published,report,kept⟩
  have exactRun := endpoint_recorded_selector (log := log) providers mode ▸ ran
  obtain ⟨retained,valid⟩ := native_recorded_retention prior.sound.1 exactRun modern
    (fun seen => by
      obtain ⟨a,b,reached⟩ := native_recorded_historical_entered seen
      exact Historical.BranchProbe.attemptWith_native_observed (historical a b) reached)
    (retirement t)
  exact ⟨result,t,ran,installed,published,kept,report,session,prior.sound.2,retained,valid published,
    append_debits closed observed debited frame exactRun (remaining result t ran)⟩

/-- For the action-local profile the retained observation is mode-aware.
   The authorization conclusion exposes the actual proof and signing
   inventories of the published and eligible images under the exclusion. -/
theorem action_served_charged {e d replay installed ss line invocation key budget s check m root origin xs vs log}
    {post : Result → World → Prop}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (served : ServedSelection e replay installed ss line invocation key budget s
      (fun result t => ReportOrigin e replay ss root ∧ post result t))
    (providers : e.providers = d.providers) (mode : e.action = some check)
    (session : ss.book.current.session = d.handle.session)
    (prior : NU8LocalAction.LocalExecution d check m root e.historical e.memo (.selection ss.book) xs origin s vs)
    (priorFrames : NU8LocalAction.ActionVisitFrames vs) (closed : Closed d path)
    (frame : RecordedTraceFrame d (e.invocation log budget) (some check) e.attempts ss.book key s)
    (laws : NU8LocalAction.PublicationLaws e.historical d.providers check m e.memo)
    (retirement : ∀ t call a w (hit : PublishCall (recordedSelector d (e.invocation log budget) (some check) e.attempts ss.book)
      ss.book key s t call a w), ActionCallRetirement d (e.invocation log budget) check e.attempts ss.book call a w hit.returns)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book key s = .ok result t →
      OwnerContinues d t d.last) :
    ServedSelection e replay installed ss line invocation key budget s (fun result t =>
      post result t ∧ ReportOrigin e replay ss root ∧ ss.book.current.session = d.handle.session ∧
      (∀ previous ∈ xs, NU8LocalAction.LocalSupported d check m root previous) ∧
      ActionRetained d check m root (e.invocation log budget) result.book ∧
      NU8LocalAction.LocalSupported d check m root (.selection ss.book key result) ∧
      CumulativeDebits d (e.invocation log budget) (some check) e.attempts ss.book key origin s t path
        (NU8LocalAction.ActionVisitCharges d check vs)) := by
  obtain ⟨earlier,observed,debited⟩ := NU8LocalAction.action_timeline_accounted prior.timeline priorFrames
  apply served.weaken
  intro next reportAt
  rintro ⟨result,t,ran,installed,published,report,kept⟩
  have exactRun := endpoint_recorded_selector (log := log) providers mode ▸ ran
  obtain ⟨retained,valid⟩ := action_recorded_retention (action_retained_from_execution prior) exactRun laws
    (retirement t) published
  exact ⟨result,t,ran,installed,published,kept,report,session,fun x mem => prior.supported mem,retained,valid,
    append_debits closed observed debited frame exactRun (remaining result t ran)⟩

/-- Strict audit can still incur real debits. Empty conditional rows (on
   the winner and every eligible retained path) discharge the qualification
   without assuming a good event, and do not erase those debits. -/
theorem audit_served {e replay installed ss line invocation key budget s}
    {post : Result → World → Prop} {authorized : Result → Prop}
    (eligibleClean : ∀ tip ∈ eligible ss.book, tip.path.image.batchEntries = [])
    (served : ServedSelection e replay installed ss line invocation key budget s (fun r t =>
      post r t ∧ r.book.current.active.image.batchEntries = [] ∧
      (¬ TranscriptBad ((LiveBook.entries ss.book r).map OwnedEntry.observation) → authorized r))) :
    ServedSelection e replay installed ss line invocation key budget s (fun r t =>
      post r t ∧ LiveBook.entries ss.book r = [] ∧ authorized r) := by
  apply served.weaken
  intro next reportAt
  rintro ⟨r,t,ran,installed,published,kept,clean,valid⟩
  have noRows : LiveBook.entries ss.book r = [] := by
    rw [LiveBook.entries,clean,List.nil_append,List.flatMap_eq_nil_iff.mpr eligibleClean]
  refine ⟨r,t,ran,installed,published,kept,noRows,valid ?_⟩
  rw [noRows,List.map_nil]
  rintro ⟨_,mem,_⟩
  exact List.not_mem_nil mem

end Zcash.Runtime.NU8Capacity.Selection
