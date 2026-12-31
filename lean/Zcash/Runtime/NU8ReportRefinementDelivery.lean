module

public import Zcash.Runtime.NU8ReportRefinementSpool
public import Zcash.Runtime.NU8ReportRefinementTrace
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinement
import all Zcash.Runtime.NU8ReportRefinementTrace
import all Zcash.Runtime.NU8ReportRefinementSpool
import all Zcash.Runtime.NU8ReportRefinementDemand
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report NU8ReportProducer

private def stdoutSink (stdout : IO.FS.Stream) (line : String) : IO Unit := do
  stdout.putStr line
  stdout.flush

/-- Independent physical-frame and cumulative-wire budgets. The outcome and
terminal inhabit the same wire budget as the body; none is out of band. -/
def FrameFits (budget : ReportStorage) (alreadyWritten : Nat) (line : String) : Prop :=
  line.utf8ByteSize ≤ budget.frameBytes ∧ alreadyWritten + line.utf8ByteSize ≤ budget.wireBytes

/-- Availability of a reached stdout line, followed by its real flush.
The producer supplies only complete lines and exact cumulative accounting. -/
structure StdoutFrames (stdout : IO.FS.Stream) (budget : ReportStorage)
    (ready : World → Nat → String → Prop) : Prop where
  send : ∀ s count line, ready s count line → FrameFits budget count line →
    ∃ putAt, stdout.putStr line s = .ok () putAt ∧ ∃ t, stdout.flush putAt = .ok () t

private theorem StdoutFrames.write {stdout budget ready} (h : StdoutFrames stdout budget ready)
    {s line alreadyWritten} (reached : ready s alreadyWritten line) (fit : FrameFits budget alreadyWritten line) :
    ∃ t, stdoutSink stdout line s = .ok () t := by
  obtain ⟨mid, put, t, flush⟩ := h.send s alreadyWritten line reached fit
  exact ⟨t, by simp only [stdoutSink, bindIO_apply, put, flush]⟩

private abbrev Pending := PendingPayload payloadBytes
private abbrev Observe := World → Pending → ByteArray → Prop

private structure PendingRefs (pending : IO.Ref Pending) (observe : Observe) : Prop where
  get : ∀ s before sent, observe s before sent →
    ∃ t, (pending.get : IO Pending) s = .ok before t ∧ observe t before sent
  put : ∀ s before after sent, observe s before sent →
    ∃ t, (pending.set after : IO Unit) s = .ok () t ∧ observe t after sent

/-- Exact counter reads/updates at each reached chunk. The producer's
logical offset comes from this private extent ref, not from caller input.
The extent cannot be advanced by whether an output callback merely began. -/
private structure PayloadRefs (stdout : IO.FS.Stream) (outcome : Outcome) (budget : ReportStorage)
    (r : IO.Ref Extent) (observe : Observe) (ready : World → Nat → String → Prop) (bodyBytes : Nat) : Prop where
  step : ∀ s before sent payload, observe s before sent → 0 < payload.size →
    payload.size = min payloadBytes (bodyBytes - sent.size) →
    ∃ extent readAt, (r.get : IO Extent) s = .ok extent readAt ∧ extent.bytes = sent.size ∧
      let line := chunkFrame outcome extent.bytes payload
      ready readAt extent.wireBytes line ∧ FrameFits budget extent.wireBytes line ∧
      ∀ wroteAt, stdoutSink stdout line readAt = .ok () wroteAt →
        ∃ framed, (r.modify (trackFrame · line.utf8ByteSize) : IO Unit) wroteAt = .ok () framed ∧
          ∃ counted, (r.modify (trackChunk · payload.size) : IO Unit) framed = .ok () counted ∧
            observe counted before (sent ++ payload)

private theorem write_reached_payload {stdout outcome budget r observe ready bodyBytes}
    (host : StdoutFrames stdout budget ready) (refs : PayloadRefs stdout outcome budget r observe ready bodyBytes)
    {s pending sent payload} (observed : observe s pending sent) (positive : 0 < payload.size)
    (remaining : payload.size = min payloadBytes (bodyBytes - sent.size)) :
    ∃ t, writePayload (stdoutSink stdout) outcome r payload s = .ok () t ∧
      observe t pending (sent ++ payload) := by
  obtain ⟨extent, readAt, read, _, reached, fits, update⟩ := refs.step s pending sent payload observed positive remaining
  obtain ⟨wroteAt, wrote⟩ := host.write reached fits
  obtain ⟨framed, framedEq, counted, countedEq, advanced⟩ := update wroteAt wrote
  exact ⟨counted,writePayload_ok (stdoutSink stdout) outcome r payload extent read wrote framedEq countedEq,advanced⟩

private def observedBytes (observe : Observe) (s : World) (bytes : Nat) : Prop :=
  ∃ pending sent, observe s pending sent ∧ sent.size + pending.val.size = bytes

private theorem observedFragment {stdout outcome budget r pending observe ready bodyBytes}
    (host : StdoutFrames stdout budget ready)
    (refs : PayloadRefs stdout outcome budget r observe ready bodyBytes)
    (pendingRefs : PendingRefs pending observe)
    {s n fragment} (visible : observedBytes observe s n) (fits : n + fragment.size ≤ bodyBytes) :
    ∃ t, forwardFragment (by decide : 0 < payloadBytes) pending
      (writePayload (stdoutSink stdout) outcome r) fragment s = .ok () t ∧
      observedBytes observe t (n + fragment.size) := by
  let send := writePayload (stdoutSink stdout) outcome r
  obtain ⟨before,sent,start,count⟩ := visible
  obtain ⟨readAt, read, readView⟩ := pendingRefs.get s before sent start
  have width : sent.size + (before.val ++ fragment.extract 0 fragment.size).size ≤ bodyBytes := by
    simpa [← Nat.add_assoc, count] using fits
  obtain ⟨tail, middle, flushed, wrote, cursor, exactBytes⟩ := writeFragment_success_bounded (ceiling := bodyBytes)
    (by decide : 0 < payloadBytes) send (fun w bytes => observe w before bytes)
    (fun w prior payload reached full bounded =>
      write_reached_payload host refs reached (by rw [full]; decide) (by
        simp only [ByteArray.size_append] at bounded
        have enough : payloadBytes ≤ bodyBytes - prior.size := by omega
        rw [full, Nat.min_eq_left enough]))
    fragment 0 before readAt sent readView width
  obtain ⟨t, saved, done⟩ := pendingRefs.put middle before tail (sent ++ flushed) cursor
  have sizes := congrArg ByteArray.size exactBytes
  simp only [ByteArray.size_append, ByteArray.extract_zero_size] at sizes
  refine ⟨t,?_,tail,sent ++ flushed,done,by simp only [ByteArray.size_append]; omega⟩
  have called : writeFragment (m := IO) payloadBytes (by decide)
      (writePayload (stdoutSink stdout) outcome r) fragment 0 before readAt = .ok tail middle := wrote
  simp only [forwardFragment, bindIO_apply, read, called, saved]

/-- State at the reached document cut. The document law is parametric in
its fragment sink, not successful delivery. Actual internal batch/spool
reads involved in the reachability of that law must use the selected
snapshot. The byte count concerns the observation sent to the reader. -/
private structure BodyAvailability (stdout : IO.FS.Stream) (plan : SelectedReport) (budget : ReportStorage)
    (extentRef : IO.Ref Extent) (observe : Observe) (ready : World → Nat → String → Prop)
    (s : World) (bodyBytes : Nat) : Prop where
  allocate : ∃ pending t, IO.mkRef (⟨ByteArray.empty, by decide⟩ : Pending) s = .mk pending t ∧
    observe t ⟨ByteArray.empty, by decide⟩ ByteArray.empty ∧ PendingRefs pending observe ∧
    DocumentAppend plan.document (observedBytes observe) t 0 bodyBytes
  payloads : PayloadRefs stdout plan.outcome budget extentRef observe ready bodyBytes

private theorem writeBody_available {stdout plan budget r observe ready bodyStart bodyBytes}
    (host : StdoutFrames stdout budget ready)
    (available : BodyAvailability stdout plan budget r observe ready bodyStart bodyBytes) :
    ∃ t tail sent,
      writeBody (writePayload (stdoutSink stdout) plan.outcome r) plan.document payloadBytes (by decide) bodyStart =
        .ok () t ∧ observe t tail sent ∧ sent.size = bodyBytes := by
  let send := writePayload (stdoutSink stdout) plan.outcome r
  obtain ⟨pending, begin, allocated, start, refs, document⟩ := available.allocate
  obtain ⟨middle, wrote, beforeDrain⟩ := document (forwardFragment (by decide) pending send)
    ⟨_,_,start,by simp⟩ (fun _ _ _ reached fits =>
      observedFragment host available.payloads refs reached (by simpa using fits))
  obtain ⟨tail, sent, reached, size⟩ := beforeDrain
  obtain ⟨t, drained, afterDrain⟩ := flushTail_ok (send := send) refs.get (fun _ before positive =>
    write_reached_payload host available.payloads before positive (by
      have left : bodyBytes - sent.size = tail.val.size := by omega
      rw [left, Nat.min_eq_right (Nat.le_of_lt tail.property)])) reached
  refine ⟨t,tail,sent ++ tail.val,?_,afterDrain,by simpa using size⟩
  rw [body_callback]
  change (match IO.mkRef (⟨ByteArray.empty, by decide⟩ : Pending) bodyStart with
    | .mk allocated w => (plan.document (forwardFragment (by decide) allocated send) >>= fun _ =>
        flushTail allocated send) w) = _
  rw [allocated]
  simp only [bindIO_apply, wrote, drained]

/-- Availability for the selected live report plan. The premise names
exact reached stdout and reference operations, one sink-parametric law
for the actual locked document, and resource coverage at every emitted
frame. It cannot swap `body`, `outcome`, or an already published result
while traversing the chunks, and does not assume `emit`/`deliver` success. -/
def ReportDeliveryAvailable (plan : SelectedReport) (s : World) (budget : ReportStorage) : Prop :=
  ∃ stdout writerStart extentRef afterAlloc bodyStart observe ready bodyBytes,
    IO.getStdout s = .mk stdout writerStart ∧ StdoutFrames stdout budget ready ∧
    IO.mkRef ({highWater := {inputFrameBytes := plan.inputFrameBytes}} : Extent) writerStart = .mk extentRef afterAlloc ∧
    ready afterAlloc 0 (outcomeFrame plan.outcome) ∧ FrameFits budget 0 (outcomeFrame plan.outcome) ∧
    (∀ sentAt, stdoutSink stdout (outcomeFrame plan.outcome) afterAlloc = .ok () sentAt →
      (extentRef.modify (trackFrame · (outcomeFrame plan.outcome).utf8ByteSize) : IO Unit) sentAt = .ok () bodyStart) ∧
    bodyBytes ≤ budget.readerSpoolBytes ∧ BodyAvailability stdout plan budget extentRef observe ready bodyStart bodyBytes ∧
    (∀ afterBody tail written, observe afterBody tail written → written.size = bodyBytes →
      ∃ extent readAt, (extentRef.get : IO Extent) afterBody = .ok extent readAt ∧ extent.bytes = bodyBytes ∧
        let line := completeFrame plan.outcome extent.bytes extent.highWater
        ready readAt extent.wireBytes line ∧ FrameFits budget extent.wireBytes line)

/-- Live output adequacy for the same selected plan used to derive demand.
Only the real stdout primitives are trusted. A successful body and
terminal receipt are derived; the operation is not run here. -/
theorem selectedReport_deliver_available {plan s budget} (services : ReportDeliveryAvailable plan s budget) :
    ∃ t, plan.deliver s = .ok () t := by
  obtain ⟨stdout,start,r,afterAlloc,bodyStart,observe,ready,bodyBytes,getStdout,host,allocated,outcomeReady,
    outcomeFits,accountOutcome,_,body,complete⟩ := services
  obtain ⟨sentAt,outcomeWrote⟩ := host.write outcomeReady outcomeFits
  have began : send (stdoutSink stdout) r (outcomeFrame plan.outcome) afterAlloc = .ok () bodyStart := by
    simp only [send, bindIO_apply, outcomeWrote, accountOutcome sentAt outcomeWrote]
  obtain ⟨afterBody,tail,written,bodyWrote,reached,logicalExtent⟩ := writeBody_available host body
  obtain ⟨extent, beforeTerminal, read, _, terminalReady, fits⟩ := complete afterBody tail written reached logicalExtent
  obtain ⟨t, terminalWrote⟩ := host.write terminalReady fits
  have emitted : (emit (stdoutSink stdout) plan.outcome plan.inputFrameBytes plan.document : IO Extent) start =
      .ok (trackComplete extent (completeFrame plan.outcome extent.bytes extent.highWater).utf8ByteSize) t := by
    simp only [emit_effects, allocated, began, bodyWrote, read, terminalWrote]
  refine ⟨t,?_⟩
  change (match IO.getStdout s with
    | .mk stdout w => (tryCatch (discard (emit (stdoutSink stdout) plan.outcome plan.inputFrameBytes plan.document))
      (fun e => throw (IO.userError s!"NU8 report incomplete: invocation={plan.outcome.invocation} owner={plan.outcome.owner} committed={plan.outcome.committed}; do not resubmit blindly: {e}")) : IO Unit) w) = _
  rw [getStdout]
  simp only [catchIO_apply, discardIO_apply, emitted]

end Zcash.Runtime.NU8ReportRefinement
