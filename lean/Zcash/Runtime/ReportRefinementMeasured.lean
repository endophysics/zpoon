module

public import Zcash.Runtime.ReportRefinementSchedule
public import Zcash.Runtime.ReportRefinementDelivery
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.ReportRefinementTrace
import all Zcash.Runtime.ReportRefinementSchedule
import all Zcash.Runtime.ReportRefinementDemand
import all Zcash.Runtime.ReportRefinementDelivery
import all Init.System.IO
import all Init.System.ST

public section
namespace Zcash.Runtime.ReportRefinement
open Report ReportProducer

/-- The selected document's effectful read/traversal law at one locked
snapshot cut, independent of the output callbacks. Its cursor tracks the
*remaining literal fragments*, not just a length or an `IO` result. The
caller uses the same fragments for the no-output and stdout traversals.
Internal cursor effects of document production belong in this law, not in
an unconditional rule that arbitrary actions preserve the selected view. -/
def LockedFragmentsAt (body : Document) (fragments : List ByteArray)
    (cursor : World → List ByteArray → Prop) (s : World) : Prop :=
  ∀ write : ByteArray → IO Unit, cursor s fragments →
    (∀ w fragment rest, cursor w (fragment :: rest) →
      ∃ t, write fragment w = .ok () t ∧ cursor t rest) →
    ∃ t, body write s = .ok () t ∧ cursor t []

theorem LockedFragmentsAt.text (value : String) (cursor : World → List ByteArray → Prop) (s : World) :
    LockedFragmentsAt (Report.text value) [value.toUTF8] cursor s := by
  intro write start step
  exact step s value.toUTF8 [] start

/-- Compose two actual producer stages. The right stage starts at the
world left by the first, with the untouched right-hand trace still pending. -/
theorem LockedFragmentsAt.append {left right : Document} {first rest : List ByteArray}
    {cursor : World → List ByteArray → Prop} {s : World}
    (l : LockedFragmentsAt left first (fun t remaining => cursor t (remaining ++ rest)) s)
    (r : ∀ t, cursor t rest → LockedFragmentsAt right rest cursor t) :
    LockedFragmentsAt (fun write => left write >>= fun _ => right write) (first ++ rest) cursor s := by
  intro write start step
  obtain ⟨mid,leftRan,reached⟩ := l write start (fun t fragment remaining seen =>
    step t fragment (remaining ++ rest) seen)
  obtain ⟨t,rightRan,done⟩ := r mid reached write reached step
  exact ⟨t,by simp only [bindIO_apply, leftRan, rightRan],done⟩

/-- The remaining payload sequence belongs to this immutable report's
schedule. `terminal` is derived from the production extent transitions,
never a capacity premise about reached output frames. -/
structure ReportTraceCut (plan : SelectedReport) (fragments : List ByteArray)
    (extent : Extent) (remaining : List ByteArray) : Prop where
  terminal : chunkExtents plan.outcome extent remaining = tracePrefixExtent plan fragments
  suffix : ∃ prefixChunks, bodySchedule firstPending fragments = prefixChunks ++ remaining

private theorem ReportTraceCut.start (plan : SelectedReport) (fragments : List ByteArray) :
    ReportTraceCut plan fragments (outcomeExtent plan) (bodySchedule firstPending fragments) :=
  ⟨rfl,⟨[],rfl⟩⟩

private theorem ReportTraceCut.advance {plan fragments extent first remaining}
    (cut : ReportTraceCut plan fragments extent (first :: remaining)) :
    ReportTraceCut plan fragments (chunkExtent plan.outcome extent first) remaining := by
  obtain ⟨prefixChunks, previous⟩ := cut.suffix
  exact ⟨cut.terminal,⟨prefixChunks ++ [first],by simpa [List.append_assoc] using previous⟩⟩

abbrev ReportRefView := World → ReportPending → Extent → Prop
abbrev FrameReady := World → Nat → String → Prop

private def bodyCursor (plan : SelectedReport) (fragments : List ByteArray)
    (view : ReportRefView) (s : World) (remaining : List ByteArray) : Prop :=
  ∃ pending e, view s pending e ∧ ReportTraceCut plan fragments e (bodySchedule pending remaining)

/-- Only references owned by this invocation, and only the updates made
by the actual report writer, are required to preserve its cursor view. -/
structure ReportReplayRefs (plan : SelectedReport) (fragments : List ByteArray) (sink : String → IO Unit)
    (ready : FrameReady) (pendingRef : IO.Ref ReportPending) (extentRef : IO.Ref Extent)
    (view : ReportRefView) : Prop where
  getPending : ∀ s pending e, view s pending e →
    ∃ t, (pendingRef.get : IO ReportPending) s = .ok pending t ∧ view t pending e
  setPending : ∀ s pending e fragment, view s pending e →
    ∃ t, (pendingRef.set (nextFragment pending fragment).2 : IO Unit) s = .ok () t ∧
      view t (nextFragment pending fragment).2 e
  chunk : ∀ s pending e payload rest, view s pending e → ReportTraceCut plan fragments e (payload :: rest) →
    ∃ readAt, (extentRef.get : IO Extent) s = .ok e readAt ∧
      let line := chunkFrame plan.outcome e.bytes payload
      ready readAt e.wireBytes line ∧
      ∀ wroteAt, sink line readAt = .ok () wroteAt →
        ∃ framed, (extentRef.modify (frameExtent · line.utf8ByteSize) : IO Unit) wroteAt = .ok () framed ∧
          ∃ counted, (extentRef.modify (payloadExtent · payload.size) : IO Unit) framed = .ok () counted ∧
            view counted pending (chunkExtent plan.outcome e payload)

def FrameService (sink : String → IO Unit) (budget : ReportStorage) (ready : FrameReady) : Prop :=
  ∀ s sent line, ready s sent line → FrameFits budget sent line → ∃ t, sink line s = .ok () t

private theorem run_chunks {plan fragments sink ready pendingRef extentRef view budget}
    (refs : ReportReplayRefs plan fragments sink ready pendingRef extentRef view)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments)))
    {s pending e} (reached : view s pending e) (send later : List ByteArray)
    (cut : ReportTraceCut plan fragments e (send ++ later)) :
    ∃ t, rowsIO (writePayload sink plan.outcome extentRef) send s = .ok () t ∧
      view t pending (chunkExtents plan.outcome e send) ∧
      ReportTraceCut plan fragments (chunkExtents plan.outcome e send) later := by
  induction send generalizing s e with
  | nil => exact ⟨s,rfl,reached,cut⟩
  | cons first send ih =>
    change ReportTraceCut plan fragments e (first :: (send ++ later)) at cut
    obtain ⟨readAt, read, readyAt, account⟩ := refs.chunk s pending e first (send ++ later) reached cut
    have fits := traced_chunk_fits plan.outcome e _ first (send ++ later) budget cut.terminal covered
    obtain ⟨sentAt, sent⟩ := host readAt e.wireBytes (chunkFrame plan.outcome e.bytes first) readyAt fits
    obtain ⟨framed,frameCount,advanced,chunkCount,reachedNext⟩ := account sentAt sent
    have wrote := writePayload_ok sink plan.outcome extentRef first e read sent frameCount chunkCount
    obtain ⟨t, ran, seen, left⟩ := ih reachedNext cut.advance
    refine ⟨t,?_,seen,left⟩
    simp only [rowsIO, bindIO_apply, wrote, ran]

private theorem run_fragment {plan fragments sink ready pendingRef extentRef view budget}
    (refs : ReportReplayRefs plan fragments sink ready pendingRef extentRef view)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments)))
    (fragment : ByteArray) (remaining : List ByteArray) (s : World)
    (start : bodyCursor plan fragments view s (fragment :: remaining)) :
    ∃ t, forwardFragment (by decide : 0 < payloadBytes) pendingRef
      (writePayload sink plan.outcome extentRef) fragment s = .ok () t ∧
      bodyCursor plan fragments view t remaining := by
  obtain ⟨pending,e,start,cut⟩ := start
  let piece := nextFragment pending fragment
  let later := bodySchedule piece.2 remaining
  change ReportTraceCut plan fragments e (piece.1 ++ later) at cut
  obtain ⟨readAt,read,readView⟩ := refs.getPending s pending e start
  obtain ⟨doneAt,wrote,wroteView,suffix⟩ := run_chunks refs host covered readView piece.1 later cut
  obtain ⟨t,set,viewAfter⟩ := refs.setPending doneAt pending (chunkExtents plan.outcome e piece.1) fragment wroteView
  refine ⟨t,?_,piece.2,_,viewAfter,suffix⟩
  have exactRun : writeFragment (m := IO) payloadBytes (by decide) (writePayload sink plan.outcome extentRef)
      fragment 0 pending readAt = .ok piece.2 doneAt := by
    rw [writeFragment_schedule]
    change (rowsIO (writePayload sink plan.outcome extentRef) piece.1 >>= fun _ => pure piece.2) readAt = _
    simp only [bindIO_apply, wrote, pureIO_apply]
  simp only [forwardFragment, bindIO_apply, read, exactRun]
  exact set

private theorem run_drain {plan fragments sink ready pendingRef extentRef view budget}
    (refs : ReportReplayRefs plan fragments sink ready pendingRef extentRef view)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments)))
    (s : World) (start : bodyCursor plan fragments view s []) :
    ∃ t pending, flushTail pendingRef (writePayload sink plan.outcome extentRef) s = .ok () t ∧
      view t pending (tracePrefixExtent plan fragments) := by
  obtain ⟨pending,e,reached,cut⟩ := start
  obtain ⟨readAt,read,readView⟩ := refs.getPending s pending e reached
  have actualCut : ReportTraceCut plan fragments e (drainSchedule pending ++ []) := by
    simpa [bodySchedule] using cut
  obtain ⟨t,ran,new,ends⟩ := run_chunks refs host covered readView (drainSchedule pending) [] actualCut
  have finish : chunkExtents plan.outcome e (drainSchedule pending) = tracePrefixExtent plan fragments := ends.terminal
  refine ⟨t,pending,?_,finish ▸ new⟩
  unfold flushTail
  rw [bindIO_apply,read]
  by_cases empty : pending.val.isEmpty = true
  · simpa only [drainSchedule, empty, ite_true, rowsIO] using ran
  · simpa only [drainSchedule, empty, Bool.false_eq_true, ite_false, rowsIO, io_unit] using ran

/-- Reached emitter bookkeeping and its snapshot traversal obligations.
There is no capacity inequality in this definition: line quotas follow
from the trace's measured extent. `sink` is a no-op for counting and the
actual `putStr`/`flush` pair for delivery. -/
def ReportReplayAvailable (plan : SelectedReport) (start : World) (fragments : List ByteArray)
    (sink : String → IO Unit) (ready : FrameReady) : Prop :=
  ∃ extentRef afterAlloc beforeBody pendingRef afterBodyAlloc view,
    IO.mkRef ({highWater := {inputFrameBytes := plan.inputFrameBytes}} : Extent) start = .mk extentRef afterAlloc ∧
    ready afterAlloc 0 (outcomeFrame plan.outcome) ∧
    (∀ wroteAt, sink (outcomeFrame plan.outcome) afterAlloc = .ok () wroteAt →
      (extentRef.modify (frameExtent · (outcomeFrame plan.outcome).utf8ByteSize) : IO Unit) wroteAt = .ok () beforeBody) ∧
    IO.mkRef firstPending beforeBody = .mk pendingRef afterBodyAlloc ∧
    view afterBodyAlloc firstPending (outcomeExtent plan) ∧
    LockedFragmentsAt plan.document fragments (bodyCursor plan fragments view) afterBodyAlloc ∧
    ReportReplayRefs plan fragments sink ready pendingRef extentRef view ∧
    (∀ s pending, view s pending (tracePrefixExtent plan fragments) →
      ∃ t, (extentRef.get : IO Extent) s = .ok (tracePrefixExtent plan fragments) t ∧
        let e := tracePrefixExtent plan fragments
        ready t e.wireBytes (completeFrame plan.outcome e.bytes e.highWater))

/-- Realize a fixed snapshot directly at its source-derived trace extent.
No successful count run or pre-established fit of any reached line is required. -/
theorem selectedReport_emit_derived {plan start fragments sink ready budget}
    (services : ReportReplayAvailable plan start fragments sink ready)
    (host : FrameService sink budget ready)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments))) :
    ∃ t, (emit sink plan.outcome plan.inputFrameBytes plan.document : IO Extent) start =
      .ok (traceExtent plan fragments) t := by
  obtain ⟨r,afterAlloc,beforeBody,pending,afterBodyAlloc,view,allocated,readyOutcome,accountOutcome,
    allocatedPending,beginView,locked,refs,terminal⟩ := services
  obtain ⟨wroteAt,wroteOutcome⟩ := host afterAlloc 0 (outcomeFrame plan.outcome) readyOutcome
    (outcome_fits plan fragments budget covered)
  have outcomeRan : send sink r (outcomeFrame plan.outcome) afterAlloc = .ok () beforeBody := by
    simp only [send, bindIO_apply, wroteOutcome]
    exact accountOutcome wroteAt wroteOutcome
  let payloadSink := writePayload sink plan.outcome r
  obtain ⟨drainAt,wroteBody,drainCursor⟩ := locked (forwardFragment (by decide) pending payloadSink)
    ⟨firstPending, outcomeExtent plan, beginView, ReportTraceCut.start plan fragments⟩
    (fun s fragment rest cursor => run_fragment refs host covered fragment rest s cursor)
  obtain ⟨endBody,tail,drained,finalView⟩ := run_drain refs host covered drainAt drainCursor
  have bodyRan : writeBody (writePayload sink plan.outcome r) plan.document payloadBytes (by decide) beforeBody =
      .ok () endBody := by
    rw [body_callback]
    change (match IO.mkRef firstPending beforeBody with
      | .mk allocated start => (plan.document (forwardFragment (by decide) allocated payloadSink) >>= fun _ =>
          flushTail allocated payloadSink) start) = _
    rw [allocatedPending]
    simp only [bindIO_apply, wroteBody]
    exact drained
  obtain ⟨lastAt,readExtent,readyComplete⟩ := terminal endBody tail finalView
  let e := tracePrefixExtent plan fragments
  obtain ⟨t,completed⟩ := host lastAt e.wireBytes (completeFrame plan.outcome e.bytes e.highWater) readyComplete
    (terminal_fits plan.outcome e budget covered)
  dsimp only [e] at completed
  refine ⟨t,?_⟩
  simp only [emit_effects, allocated, outcomeRan, bodyRan, readExtent, completed, traceExtent, terminalExtent]

/-- Same selected document and fragment law with the production no-output
counter sink. This premise includes snapshot read availability but does
not require successful `measure` or any output host capacity. -/
def ReportCountAvailable (plan : SelectedReport) (start : World) (fragments : List ByteArray) : Prop :=
  ReportReplayAvailable plan start fragments (fun _ => pure ()) (fun _ _ _ => True)

def ReportReplayDeliveryAvailable (plan : SelectedReport) (start : World)
    (fragments : List ByteArray) (budget : ReportStorage) : Prop :=
  ∃ stdout writerStart ready, IO.getStdout start = .mk stdout writerStart ∧
    StdoutFrames stdout budget ready ∧ ReportReplayAvailable plan writerStart fragments (stdoutSink stdout) ready

/-- The actual count-only emitter returns the counters for this trace. -/
theorem selectedReport_measure_traced {plan s fragments} (count : ReportCountAvailable plan s fragments) :
    plan.DemandAt s (traceExtent plan fragments) := by
  apply selectedReport_emit_derived count (budget := reportStorage plan.outcome (traceExtent plan fragments))
  · intro w _ _ _ _
    exact ⟨w,rfl⟩
  · exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

/-- Both concrete `emit` runs return the same extent (including frame count
and high-water marks). In the second run, no reached line fit is assumed;
the measured vector proves it before calling the external sink primitive. -/
theorem selectedReport_emit_measured {plan countStart writeStart fragments extent budget sink ready}
    (count : ReportCountAvailable plan countStart fragments)
    (writer : ReportReplayAvailable plan writeStart fragments sink ready)
    (write : ∀ s prior line, ready s prior line → FrameFits budget prior line →
      ∃ t, sink line s = .ok () t)
    (measured : plan.DemandAt countStart extent)
    (covered : budget.Covers (reportStorage plan.outcome extent)) :
    ∃ t, (emit sink plan.outcome plan.inputFrameBytes plan.document : IO Extent) writeStart = .ok extent t := by
  obtain ⟨a,counted⟩ := selectedReport_measure_traced count
  obtain ⟨b,observed⟩ := measured
  have same : traceExtent plan fragments = extent := by
    rw [counted] at observed
    cases observed
    rfl
  subst extent
  exact selectedReport_emit_derived writer write covered

/-- Delivery's frame checks are derived from the count run on the *same*
locked trace. The common fragment witness drives both actual emitters. It
excludes a second serialization of a different owner or spool snapshot;
no premise asserts that a reached outcome, chunk or terminal frame fits. -/
theorem selectedReport_deliver_measured {plan s fragments extent budget}
    (count : ReportCountAvailable plan s fragments)
    (delivery : ReportReplayDeliveryAvailable plan s fragments budget)
    (measured : plan.DemandAt s extent)
    (covered : budget.Covers (reportStorage plan.outcome extent)) :
    ∃ t, plan.deliver s = .ok () t := by
  obtain ⟨stdout,start,ready,getStdout,host,services⟩ := delivery
  obtain ⟨t,emitted⟩ := selectedReport_emit_measured count services
    (fun _ _ _ reached fits => host.write reached fits) measured covered
  refine ⟨t,?_⟩
  change (match IO.getStdout s with
    | .mk stdout w => (tryCatch (discard (emit (stdoutSink stdout) plan.outcome plan.inputFrameBytes plan.document))
      (fun e => throw (IO.userError s!"{plan.outcome.protocol} report incomplete: invocation={plan.outcome.invocation} owner={plan.outcome.owner} committed={plan.outcome.committed}; do not resubmit blindly: {e}")) : IO Unit) w) = _
  rw [getStdout]
  simp only [catchIO_apply, discardIO_apply, emitted]

end Zcash.Runtime.ReportRefinement
