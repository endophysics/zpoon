import Zcash.Runtime.NU8HistoricalDelivery
import Zcash.Runtime.NU8HistoricalPrefixAttemptCapacity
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

/-- Complete the actual command, install the resulting book and deliver its
full report. The opening and monetary replay are for that installed path,
not for another invocation or the contender as originally checked. -/
theorem publish_recorded_money {m params root paid tip ss line budget s live supervisor demand} {host : Vector}
    {deterministic : Prop} {boundary : Boundary m params} (e : Endpoint) (replay : NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m root paid ss.book tip)
    (operatorRoom : ss.capacity = none ∨ ∃ n, ss.capacity = some n ∧ host .replayEdges ≤ n)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (cover : Covers host (publicationNeed line ss.book tip demand))
    (ready : e.providers.sapling.supervision = some supervisor)
    (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (actionMode : NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : NU8AttemptCapacity.Effects e.providers live)
    (historical : HistoricalEdgeSupply)
    (historicalDelivery : HistoricalDelivery m (e.validators (ss.book.current.generation + budget))
      (ss.book.current.generation + budget) historical live host)
    (settlement : RetainedSettlement m root ss.book tip)
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget)) historical
        (EdgeSupply e (ss.book.current.generation + budget) m deterministic effects.refs (host .attemptSpoolBytes))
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
      ∃ result : Result, next = {ss with book := result.book, saved := none} ∧
        (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
        (deterministic → result.book.current.active.image.batchEntries = []) ∧
        ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  obtain ⟨_,committed,selected⟩ := publish_recorded_source e replay command domain operatorRoom budgetRoom
    cover ready noConflict actionMode effects historical historicalDelivery settlement sources retained initial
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
    (keep := fun result _ =>
      (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
      (deterministic → result.book.current.active.image.batchEntries = []))
    (selected.weaken fun _ _ ⟨_,ok,_,_,admin,clean,_⟩ => ⟨ok,admin,clean⟩)
    laws current eligibleSpines safe
  have room : (ticket ss.book tip).withinCapacity (ss.capacityFor (ticket ss.book tip)) = true := by
    rcases operatorRoom with auto | ⟨n,selected,enough⟩
    · exact capacity_default ss tip auto
    · have routeRoom : Covers host (schedule [selectionStorage ss.book, selectionReplay ss.book tip, demand]) :=
        cover.trans (schedule_member (by simp))
      exact capacity_supplied selected (routeRoom.trans (schedule_member (by simp))) enough
  let post (result : Result) : Prop :=
    (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
    (deterministic → result.book.current.active.image.batchEntries = []) ∧
    ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
      PublicationReplay (e.validators (ss.book.current.generation + budget)) ss.book
        (ticket ss.book tip) result current out
  have served := serve_publication (post := post) command room
    (money.weaken fun _ _ ⟨ok,⟨admin,clean⟩,replayed,_⟩ => ⟨ok,admin,clean,replayed⟩) output
  exact ⟨committed,served.weaken fun _ _ ⟨r,⟨admin,clean,money⟩,next,_⟩ =>
    ⟨r,next,admin,clean,money⟩⟩

end Selection

end Zcash.Runtime.NU8Capacity
