import Zcash.Runtime.NU8HistoricalDelivery
import Zcash.Runtime.NU8CapacityCharged
import Zcash.Runtime.NU8HistoricalCaptureModel
import Zcash.Runtime.NU8MonetaryCharges
import Zcash.Runtime.NU8HistoricalSelectedProvenance
import Zcash.Runtime.NU8HistoricalScriptCapacity
import Zcash.Experimental.NU8.Monetary.PublicationSelection

namespace Zcash.Runtime.NU8Capacity
open Zcash.Experimental.NU8 Acceptance Monetary
open Zcash.Experimental.NU8.Parallel.SpendBatch (TranscriptBad OwnedEntry)

/-- Consume the exact adequate selector invocation, including the recorded
worker when that is the validator. Opening laws are for the reached
original offers, not a second validation or differently selected witness. -/
theorem selected_monetary {m p book key s} {v : Selection.Validators IO} {boundary : Boundary m p}
    {keep : Selection.Result → World → Prop}
    (selected : At (Selection.publishM v book key) s
      (fun result t => result.status = .published ∧ keep result t))
    (rules : SelectionLaws boundary v (publicationInputs book))
    (current : SelectedSpine boundary book.current.session book.current.active)
    (contenders : ∀ tip ∈ Selection.eligible book, Nonempty (SelectedSpine boundary book.current.session tip.path))
    (safe : ∀ result t, Selection.publishM v book key s = .ok result t →
      ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation)) :
    At (Selection.publishM v book key) s (fun result t => result.status = .published ∧ keep result t ∧
      (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v book key result current out) ∧
      ∀ tip ∈ Selection.eligible book, Nonempty (SelectedReadback boundary book.current.session tip.path)) := by
  obtain ⟨result,t,ran,success,kept⟩ := selected
  obtain ⟨_,replay,eligible⟩ := selectedPublication rules current contenders ran success (safe result t ran)
  exact ⟨result,t,ran,success,kept,replay,eligible⟩

/-- An operational refusal before publication has the same selected monetary
path, even though its validation prefix and the external batch owner can
have advanced in the returned world. -/
theorem refused_money {m p book key s} {v : Selection.Validators IO} {boundary : Boundary m p}
    (stopped : At (Selection.publishM v book key) s (fun result _ => result.status ≠ .published))
    (current : SelectedSpine boundary book.current.session book.current.active) :
    At (Selection.publishM v book key) s (fun result _ =>
      Nonempty (SelectedSpine boundary book.current.session result.book.current.active)) := by
  obtain ⟨result,t,ran,refused⟩ := stopped
  exact ⟨result,t,ran,⟨(selectedRefusal ran refused).symm ▸ current⟩⟩

namespace Selection

open Zcash.Experimental.NU8.Selection Resources.RouteCapacity

/-- Clean prior contenders suffice for individual and strict-audit
publication. Conditional publication instead uses the existing bad-event
qualification at the same returned and eligible paths. -/
inductive PublicationSafety (deterministic : Prop) (v : Validators IO) (book : Book) (key : Ticket)
    (s : World) : Prop where
  | deterministic (chosen : deterministic)
      (eligibleClean : ∀ tip ∈ eligible book, tip.path.image.batchEntries = [])
  | conditional (safe : ∀ result t, publishM v book key s = .ok result t →
      ¬ TranscriptBad ((LiveBook.entries book result).map OwnedEntry.observation))

/-- Complete the actual command from its source itinerary, install the
resulting book and deliver its full report. The same return gives both the
economic source spine and the selected monetary replay; each eligible
contender is accounted for at its own retained image. -/
theorem publish_recorded_money {m recipes params root paid tip ss line budget s live demand} {host : Vector}
    {deterministic : Prop} {boundary : Boundary m params} (e : Endpoint) (replay : NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m recipes root paid ss.book tip)
    (owner : ss.batch = e.providers.batch) (anchor : replay.controller.active = root)
    (operatorRoom : ss.capacity = none ∨ ∃ n, ss.capacity = some n ∧ host .replayEdges ≤ n)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (cover : Covers host (publicationNeed line ss.book tip demand))
    (ready : ModernReady e.providers)
    (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (actionMode : NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : NU8AttemptCapacity.Effects e.providers live)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget)) (RankedHistory recipes e.receiptMode
          (HistoricalEdges e (ss.book.current.generation + budget) m live (host .attemptSpoolBytes)) e.localSprout)
        (EdgeSupply recipes e (ss.book.current.generation + budget) m deterministic effects.refs (host .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (retained : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base → deterministic → base.image.batchEntries = [])
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation host)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (safety : PublicationSafety deterministic (e.validators (ss.book.current.generation + budget))
      ss.book (ticket ss.book tip) s) :
    let v := e.validators (ss.book.current.generation + budget)
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ (result : Result) (publishedAt : World),
        publishM v ss.book (ticket ss.book tip) s = .ok result publishedAt ∧
        next = {ss with book := result.book, saved := none} ∧ result.status = .published ∧
        ReportOrigin e replay ss root ∧ PublicationDispatch m v ss.book tip s demand result publishedAt ∧
        (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
        (deterministic → result.book.current.active.image.batchEntries = []) ∧
        SourceSpine m recipes root result.book.current.active ∧
        (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out ∧
          ImageAccounting boundary result.book.current.active.image out.live) ∧
        ∀ other ∈ eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live) := by
  obtain ⟨_,committed,selected⟩ := publish_recorded_source e replay command domain owner anchor operatorRoom budgetRoom
    cover ready noConflict actionMode effects _ (historical_delivery m e _ effects.refs)
    (fun _ _ _ _ _ => historical_edges_allowance) (fun _ _ _ _ _ => edge_supply_allowance)
    registered sources retained initial
  have safe : ∀ result t, publishM (e.validators (ss.book.current.generation + budget))
      ss.book (ticket ss.book tip) s = .ok result t →
        ¬ TranscriptBad ((LiveBook.entries ss.book result).map OwnedEntry.observation) := by
    intro result t ran
    cases safety with
    | conditional safe => exact safe result t ran
    | deterministic chosen eligibleClean =>
      obtain ⟨_,_,actual,_,_,_,_,_,clean,_⟩ := selected
      obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (actual.symm.trans ran)
      rw [LiveBook.entries,clean chosen,List.nil_append,List.flatMap_eq_nil_iff.mpr eligibleClean,List.map_nil]
      rintro ⟨_,member,_⟩
      exact List.not_mem_nil member
  have money := selected_monetary
    (keep := fun result t =>
      PublicationDispatch m (e.validators (ss.book.current.generation + budget)) ss.book tip s demand result t ∧
      (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
      (deterministic → result.book.current.active.image.batchEntries = []) ∧
      SourceSpine m recipes root result.book.current.active)
    (selected.weaken fun _ _ ⟨_,ok,_,_,admin,clean,spine,_,_,_,_,priced⟩ => ⟨ok,priced,admin,clean,spine⟩)
    laws current eligibleSpines safe
  have room : (ticket ss.book tip).withinCapacity (ss.capacityFor (ticket ss.book tip)) = true := by
    rcases operatorRoom with auto | ⟨n,selected,enough⟩
    · exact capacity_default ss tip auto
    · have routeRoom : Covers host (schedule [selectionStorage ss.book, selectionReplay ss.book tip, demand]) :=
        cover.trans (schedule_member (by simp))
      exact capacity_supplied selected (routeRoom.trans (schedule_member (by simp))) enough
  let post (result : Result) (t : World) : Prop :=
    PublicationDispatch m (e.validators (ss.book.current.generation + budget)) ss.book tip s demand result t ∧
    (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
    (deterministic → result.book.current.active.image.batchEntries = []) ∧
    SourceSpine m recipes root result.book.current.active ∧
    (∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (e.validators (ss.book.current.generation + budget)) ss.book
        (ticket ss.book tip) result current out ∧
      ImageAccounting boundary result.book.current.active.image out.live) ∧
    ∀ other ∈ eligible ss.book, ∃ live, ImageAccounting boundary other.path.image live
  have served := serve_publication (post := post) command room
    (money.weaken fun _ _ ⟨ok,⟨priced,admin,clean,spine⟩,⟨out,replay⟩,prior⟩ =>
      ⟨ok,priced,admin,clean,spine,⟨out,replay,out.accounting⟩,fun other member =>
        let ⟨readback⟩ := prior other member
        ⟨readback.live, readback.accounting⟩⟩) output
  exact ⟨committed,served.weaken fun _ _ ⟨r,t,ran,next,ok,kept,_⟩ =>
    ⟨r,t,ran,next,ok,⟨owner,anchor⟩,kept⟩⟩

end Selection

end Zcash.Runtime.NU8Capacity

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
    (attempts : Report.Attempts) (book : Book) (key : Ticket) (origin s t : World)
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

/-- Preserve the owner chronology and paid winner/contender paths through a
served selected publication. The payment proof needs no native historical
reading, and does not imply the separate conditional bad-event exclusion. -/
theorem served_action_charges {e d replay installed ss line invocation key budget s check origin before log}
    {post : Result → World → Prop}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (served : ServedSelection e replay installed ss line invocation key budget s post)
    (providers : e.providers = d.providers) (chosen : e.action = some check)
    (prior : RewindPaid d ss.book.current.active)
    (eligiblePaid : ∀ tip ∈ eligible ss.book, RewindPaid d tip.path)
    (priorDebits : ∃ spent, before spent ∧ (d.lock.state origin).Charges (d.lock.state s) spent)
    (closed : Closed d path)
    (frame : RecordedTraceFrame d (e.invocation log budget) (some check) e.attempts ss.book key s)
    (retirement : ∀ t call a w (hit : PublishCall (recordedSelector d (e.invocation log budget) (some check)
      e.attempts ss.book) ss.book key s t call a w),
      ActionCallRetirement d (e.invocation log budget) check e.attempts ss.book call a w hit.returns)
    (remaining : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book key s = .ok result t →
      OwnerContinues d t d.last) :
    ServedSelection e replay installed ss line invocation key budget s (fun result t =>
      post result t ∧ RewindPaid d result.book.current.active ∧
      (∀ entry ∈ LiveBook.entries ss.book result, d.Paid entry) ∧
      CumulativeDebits d (e.invocation log budget) (some check) e.attempts ss.book key origin s t path before) := by
  obtain ⟨spent,earlier,debited⟩ := priorDebits
  apply served.weaken
  rintro next _ ⟨result,t,ran,installed,published,kept⟩
  have reached := endpoint_recorded_selector (log := log) providers chosen ▸ ran
  obtain ⟨retained,paid⟩ := action_recorded_paid prior eligiblePaid reached (retirement t) published
  exact ⟨result,t,ran,installed,published,kept,retained,paid,
    append_debits closed earlier debited frame reached (remaining result t ran)⟩

/-- Take the same `publishM` result and world exported by `publish_recorded_money`.
   No successful pre-existing settlement, terminal payment, or qualified
   authorization for that result is supplied by the caller. -/
theorem native_served_charged {e d replay installed ss line invocation key budget s m root origin xs trace log}
    {post : Result → World → Prop}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (served : ServedSelection e replay installed ss line invocation key budget s
      (fun result t => ReportOrigin e replay ss root ∧ post result t))
    (providers : e.providers = d.providers) (mode : e.action = none)
    (session : ss.book.current.session = d.handle.session)
    (prior : RecordedPrefix d m root none e.historical e.memo ss.book xs origin s trace)
    (closed : Closed d path)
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
      CumulativeDebits d (e.invocation log budget) none e.attempts ss.book key origin s t path (RecordedPrefixCharges d none trace)) := by
  obtain ⟨earlier,observed,debited⟩ := prior.accounted
  have priorSound := prior.sound log budget
  apply served.weaken
  intro next reportAt
  rintro ⟨result,t,ran,installed,published,report,kept⟩
  have exactRun := endpoint_recorded_selector (log := log) providers mode ▸ ran
  obtain ⟨retained,valid⟩ := native_recorded_retention priorSound.1 exactRun modern
    (fun seen => by
      obtain ⟨a,b,reached⟩ := native_recorded_historical_entered historical.compatibility seen
      exact Historical.BranchProbe.attemptWith_native_observed (historical.entered a b) reached)
    (retirement t)
  exact ⟨result,t,ran,installed,published,kept,report,session,priorSound.2,retained,valid published,
    append_debits closed observed debited frame exactRun (remaining result t ran)⟩

/-- For the action-local profile the retained observation is mode-aware.
   The authorization conclusion exposes the actual proof and signing
   inventories of the published and eligible images under the exclusion. -/
theorem action_served_charged {e d replay installed ss line invocation key budget s check m root origin xs trace log}
    {post : Result → World → Prop}
    {owner : OwnedSession cap} {path : owner.Coordinates}
    (served : ServedSelection e replay installed ss line invocation key budget s
      (fun result t => ReportOrigin e replay ss root ∧ post result t))
    (providers : e.providers = d.providers) (mode : e.action = some check)
    (session : ss.book.current.session = d.handle.session)
    (prior : RecordedPrefix d m root (some check) e.historical e.memo ss.book xs origin s trace)
    (closed : Closed d path)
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
        (RecordedPrefixCharges d (some check) trace)) := by
  obtain ⟨earlier,observed,debited⟩ := prior.accounted
  have priorSound := prior.sound log budget
  apply served.weaken
  intro next reportAt
  rintro ⟨result,t,ran,installed,published,report,kept⟩
  have exactRun := endpoint_recorded_selector (log := log) providers mode ▸ ran
  obtain ⟨retained,valid⟩ := action_recorded_retention priorSound.1 exactRun laws
    (retirement t) published
  exact ⟨result,t,ran,installed,published,kept,report,session,priorSound.2,retained,valid,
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
