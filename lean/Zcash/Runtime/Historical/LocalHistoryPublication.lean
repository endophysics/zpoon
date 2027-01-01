module

public import Zcash.Runtime.Historical.LocalHistoryCost
import all Zcash.Runtime.Historical.WorkerServed
import all Zcash.Runtime.ReportRefinementMeasured
import all Zcash.Runtime.ReportRefinementDelivery
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerDocument WorkerSelected WorkerAuthorization WorkerActor
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Runtime.Report Zcash.Runtime.ReportRefinement
open Zcash.Validation.Historical

private theorem selection_dispatch {providers equihash context spool failed run tip frame}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (nominated : nominate run.book = .ok tip) :
    WorkerServed.dispatch providers equihash context spool failed run frame =
      (do let out ← chooseRetained providers (configured providers equihash false)
            (persistAttempt context spool failed) (run.book.current.generation + (replacement run.book tip).length)
            run.book (ticket run.book tip)
          pure (publishTransition (ticket run.book tip) out)) := by
  unfold WorkerServed.dispatch
  rw [operate_publish command,publishAllowance_default unique nominated]

/-- Carry the exact chosen replay and its postcondition through the actor's
mandatory publication record. The final row is serialized from that replay's
result, not a second selection or a separately supplied state. -/
theorem seal_chosen {ready checker context spool failed equihash providers run tip frame s job bytes rows}
    {meaning : Result → WorkerReplay.World → Prop}
    (command : PublishCommand run frame (ticket run.book tip) none)
    (unique : ∀ t ∈ run.book.tips, t.rank = tip.rank → t = tip)
    (nominated : nominate run.book = .ok tip)
    (operation : context.operation = some "workPublish")
    (chosen :
      let origin := ReplayOrigin.selected run.book tip job bytes s
      let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        origin.limit run.book (ticket run.book tip)
      At choose s (fun result t => result.status = .published ∧ run.book.current.generation < result.book.current.generation ∧
        meaning result t ∧ ∃ priorBytes, AttemptReady ready HistoryStaged.jobBound origin rows checker context spool failed
          (origin.terminal result.book.current.active) [] (job + origin.blocks.length) priorBytes t))
    (measured : rows.attempts.length = (replacement run.book tip).length)
    (decision :
      let origin := ReplayOrigin.selected run.book tip job bytes s
      let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        origin.limit run.book (ticket run.book tip)
      SelectedDecisionStorage (AttemptReady ready HistoryStaged.jobBound origin rows checker context spool failed)
        origin rows spool failed run (ticket run.book tip)
        (historicalOutcome context.invocation context.owner context.operation) choose) :
    let origin := ReplayOrigin.selected run.book tip job bytes s
    let choose := chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      origin.limit run.book (ticket run.book tip)
    At (sealSelected spool failed (WorkerServed.dispatch providers equihash context spool failed run frame)
      (selectionEvidence run.book.current (some run) context.operation
        (historicalOutcome context.invocation context.owner context.operation))) s (fun sealed t =>
      ∃ result u, sealed = (publishTransition (ticket run.book tip) result,true) ∧ result.status = .published ∧
        meaning result u ∧ Returned choose result ∧
        SelectedAcknowledged origin rows checker context spool failed run (ticket run.book tip)
          (historicalOutcome context.invocation context.owner context.operation) choose result t) := by
  let origin := ReplayOrigin.selected run.book tip job bytes s
  let outcome := historicalOutcome context.invocation context.owner context.operation
  let key := ticket run.book tip
  obtain ⟨result,u,ran,published,retired,interpreted,priorBytes,ready⟩ := chosen
  obtain ⟨row,record⟩ := selectedEvidence_some (run := run) (key := key) (outcome := outcome) retired
  obtain ⟨cursor,host,fragments,positive⟩ := decision.supply result u priorBytes row ran ready published record
  obtain ⟨pending,prior⟩ := ready.2
  have none : pending = [] := List.length_eq_zero_iff.mp (by simpa using prior.remaining measured)
  subst pending
  have exactCharge := prior.terminal_charge (rows := rows)
  have space : RowPrimitives spool failed (rows.quota bytes) u priorBytes (fragmentBytes rows.decision) cursor :=
    ⟨exactCharge.le,host⟩
  obtain ⟨t,saved⟩ := space.record (fun w _ => fragments.documentAppend w)
  refine ⟨_,t,?_,result,u,rfl,published,interpreted,⟨s,u,ran⟩,
    ⟨u,priorBytes,row,cursor,ran,prior,record,saved,fragments,exactCharge,
      (prior.exact_and_short (rows := rows) positive).2⟩⟩
  have documented : selectionEvidence run.book.current (some run) context.operation outcome
      (publishTransition key result) = some row := by
    rwa [operation]
  apply sealSelected_at _ documented saved
  rw [selection_dispatch command unique nominated]
  change EST.bind _ _ s = _
  have actual : chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
      (run.book.current.generation + (replacement run.book tip).length) run.book (ticket run.book tip) s = .ok result u := ran
  simp only [EST.bind, actual]
  rfl

/-- At the frozen report cut, derive the framing budget from the exact
body trace, including the owner, diagnostics, optional state, readback of
the source-quoted spool, and both envelope frames. The service supplies
only the reached reference, file and frame effects. -/
def BoundedOutput (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Attempts)
    (width : Nat) (full : Bool) (step : SelectionProbe.Transition) (s : WorkerReplay.World)
    (ack : List ByteArray) (budget : ReportStorage) : Prop :=
  let installed := selectedInstall actor.controller actor.selection step true
  let updated := actor.afterSelection step installed
  let outcome := selectionOutcome context step installed
  let body := selectedBody snapshot updated context full step true
  ∃ attempts diagnostics u stored fragments ready,
    (ref.set (updated.installed outcome) : IO Unit) u = .ok () stored ∧
    WorkerDocument.SelectedReplayReadSupply spool s u attempts diagnostics snapshot updated context full step true
      outcome width stored fragments sink ready ack ∧
    let report := WorkerActor.plan updated outcome width attempts diagnostics body
    let extent := traceExtent report fragments
    budget.Covers (reportStorage outcome extent) ∧ FrameService sink budget ready ∧
      ∀ sent, (emit sink outcome width report.document : IO Extent) stored = .ok extent sent →
        ∃ t, (ref.set (updated.delivered outcome true) : IO Unit) sent = .ok () t

theorem BoundedOutput.supply {sink snapshot ref actor context spool width full step s ack budget}
    (service : BoundedOutput sink snapshot ref actor context spool width full step s ack budget) :
    SelectionOutput sink snapshot ref actor context spool width full step s ack := by
  obtain ⟨attempts,diagnostics,u,stored,fragments,ready,write,read,covered,frames,mark⟩ := service
  refine ⟨attempts,diagnostics,u,stored,fragments,ready,write,read,?_,mark⟩
  unfold FrameService
  intro cut sent line readyToSend fits
  exact frames cut sent line readyToSend ⟨fits.1.trans covered.frame,fits.2.trans covered.wire⟩

/-- Once acknowledged, publication and physical delivery are separate.
The quote pays for the source-dependent replay bytes; the physical budget
also admits the complete frozen report. An original-source or monetary
postcondition stays on the selected book, not on observations of output. -/
theorem deliver_chosen {meaning : Result → WorkerReplay.World → Prop}
    {sink snapshot ref actor context spool failed width full select key s ack budget payload}
    (sealed : At (sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation))) s (fun out t =>
        ∃ result, out = (publishTransition key result,true) ∧ result.status = .published ∧ meaning result t))
    (funded : fragmentBytes ack ≤ payload)
    (output : ∀ result t, result.status = .published →
      meaning result t →
      sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
        (historicalOutcome context.invocation context.owner context.operation)) s =
        .ok (publishTransition key result,true) t →
      fragmentBytes ack ≤ payload →
      BoundedOutput sink snapshot ref actor context spool width full (publishTransition key result) t ack budget) :
    At (selectedCommand sink snapshot ref actor context spool failed width full select) s (fun _ t =>
      ∃ result v, result.status = .published ∧ meaning result v ∧
        Delivered sink snapshot ref actor context spool width full key result v t ack) :=
  selectedCommand_served sealed (fun r t published evidence eq =>
    (output r t published evidence eq funded).supply)

/-- An output exception is handled after installing the acknowledged
book. It only marks incomplete delivery, retaining the exact committed
controller, selected registry and publication identity. -/
theorem chosen_output_refused {sink snapshot ref actor context spool failed width full select key result s u t}
    (published : result.status = .published)
    (sealed : sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation)) s =
        .ok (publishTransition key result,true) u)
    (output : WorkerServed.SelectedOutputRefusal sink snapshot ref actor context spool width full key result u t) :
    let step := publishTransition key result
    let chosen := selectedInstall actor.controller actor.selection step true
    let outcome := selectionOutcome context step chosen
    let marked := (actor.afterSelection step chosen).delivered outcome false
    selectedCommand sink snapshot ref actor context spool failed width full select s = .ok () t ∧
      marked.controller = result.book.current ∧ marked.selection = some ⟨result.book,none⟩ ∧
      marked.incomplete.map Delivery.complete = some false ∧
      marked.latestPublication = WorkerPublication.identity context.invocation result.book.current := by
  obtain ⟨_,installed,session,_,incomplete,identity⟩ :=
    WorkerServed.selection_output_refused (actor := actor) (context := context) (key := key) published
  exact ⟨WorkerServed.selected_command_output_refused sealed output,installed,session,incomplete,identity⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
