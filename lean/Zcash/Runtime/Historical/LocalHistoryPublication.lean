module

public import Zcash.Runtime.Historical.LocalHistoryCost
import all Zcash.Runtime.Historical.WorkerServed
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

/-- Once acknowledged, publication and physical delivery are separate.
Any original-source or monetary postcondition is carried on the same book
rather than reconstructed from fields of its report. -/
theorem deliver_chosen {meaning : Result → WorkerReplay.World → Prop}
    {sink snapshot ref actor context spool failed width full select key s ack}
    (sealed : At (sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
      (historicalOutcome context.invocation context.owner context.operation))) s (fun out _ =>
        ∃ result u, out = (publishTransition key result,true) ∧ result.status = .published ∧ meaning result u))
    (output : WorkerServed.Output sink snapshot ref actor context spool failed width full select key s
      (fun result _ => ∃ u, meaning result u) ack) :
    At (selectedCommand sink snapshot ref actor context spool failed width full select) s (fun _ t =>
      ∃ result u v, result.status = .published ∧ meaning result u ∧
        Delivered sink snapshot ref actor context spool width full key result v t ack) := by
  have source := sealed.weaken (next := fun out t => ∃ result, out = (publishTransition key result,true) ∧
      result.status = .published ∧ (fun result (_ : WorkerReplay.World) => ∃ u, meaning result u) result t) (by
    rintro _ _ ⟨result,u,eq,published,evidence⟩
    exact ⟨result,eq,published,u,evidence⟩)
  refine (selectedCommand_served source (fun r t published evidence eq => output r t published eq evidence)).weaken ?_
  rintro _ _ ⟨result,v,published,⟨u,evidence⟩,delivered⟩
  exact ⟨result,u,v,published,evidence,delivered⟩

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
