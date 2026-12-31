module

public import Zcash.Runtime.NU8ReportRefinementTrace
public import Zcash.Runtime.NU8ReportRefinementDemand
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinement
import all Zcash.Runtime.NU8ReportRefinementDemand
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report NU8ReportProducer

/-- The trace of the concrete `writeFragment` call. Lists here are proof
artifacts, not buffers constructed by the production report writer. -/
def fragmentSchedule (limit : Nat) (positive : 0 < limit) (bytes : ByteArray) (offset : Nat)
    (pending : PendingPayload limit) : List ByteArray × PendingPayload limit :=
  if within : offset < bytes.size then
    let next := fill limit bytes offset pending.val
    if room : next.2.size < limit then ([], ⟨next.2, room⟩)
    else
      let nextRun := fragmentSchedule limit positive bytes next.1 ⟨ByteArray.empty, by simpa⟩
      (next.2 :: nextRun.1, nextRun.2)
  else ([], pending)
termination_by bytes.size - offset
decreasing_by
  have advance := (fill_spec within pending.property).1
  have bounded := (fill_spec within pending.property).2.1
  omega

/-- Exact action equality, including sink exceptions and their resulting
worlds, not just agreement of two successful encodings. -/
theorem writeFragment_schedule (limit : Nat) (positive : 0 < limit) (send : ByteArray → IO Unit)
    (bytes : ByteArray) (offset : Nat) (pending : PendingPayload limit) :
    writeFragment limit positive send bytes offset pending =
      (rowsIO send (fragmentSchedule limit positive bytes offset pending).1 >>= fun _ =>
        pure (fragmentSchedule limit positive bytes offset pending).2) := by
  rw [writeFragment, fragmentSchedule]
  split
  next within =>
    dsimp only
    split
    next => rfl
    next full =>
      simp only [rowsIO]
      rw [io_assoc]
      congr 1
      funext ignored
      apply writeFragment_schedule
  next => rfl
termination_by bytes.size - offset
decreasing_by
  rename_i within _full
  have advance := (fill_spec within pending.property).1
  have bounded := (fill_spec within pending.property).2.1
  omega

abbrev ReportPending := PendingPayload payloadBytes

def firstPending : ReportPending := ⟨ByteArray.empty, by decide⟩

def nextFragment (pending : ReportPending) (bytes : ByteArray) : List ByteArray × ReportPending :=
  fragmentSchedule payloadBytes (by decide) bytes 0 pending

def drainSchedule (pending : ReportPending) : List ByteArray :=
  if pending.val.isEmpty then [] else [pending.val]

/-- The exact chunk payloads, through the final nonempty short drain, of
one locked document's source fragments. -/
def bodySchedule : ReportPending → List ByteArray → List ByteArray
  | pending, [] => drainSchedule pending
  | pending, head :: tail =>
    let next := nextFragment pending head
    next.1 ++ bodySchedule next.2 tail

/-- An outcome and a payload advance the exact counters in `emit`. -/
def outcomeExtent (plan : SelectedReport) : Extent :=
  trackFrame {highWater := {inputFrameBytes := plan.inputFrameBytes}} (outcomeFrame plan.outcome).utf8ByteSize

def frameExtent := trackFrame

def payloadExtent := trackChunk

def chunkExtent (o : Outcome) (e : Extent) (payload : ByteArray) : Extent :=
  payloadExtent (frameExtent e (chunkFrame o e.bytes payload).utf8ByteSize) payload.size

def chunkExtents (o : Outcome) (e : Extent) (payloads : List ByteArray) : Extent :=
  payloads.foldl (chunkExtent o) e

def terminalExtent (o : Outcome) (e : Extent) : Extent :=
  trackComplete e (completeFrame o e.bytes e.highWater).utf8ByteSize

def tracePrefixExtent (plan : SelectedReport) (fragments : List ByteArray) : Extent :=
  chunkExtents plan.outcome (outcomeExtent plan) (bodySchedule firstPending fragments)

def traceExtent (plan : SelectedReport) (fragments : List ByteArray) : Extent :=
  terminalExtent plan.outcome (tracePrefixExtent plan fragments)

theorem chunkExtents_append (o : Outcome) (e : Extent) (left right : List ByteArray) :
    chunkExtents o e (left ++ right) = chunkExtents o (chunkExtents o e left) right :=
  List.foldl_append

theorem chunkExtents_cons (o : Outcome) (e : Extent) (first : ByteArray) (rest : List ByteArray) :
    chunkExtents o e (first :: rest) = chunkExtents o (chunkExtent o e first) rest := by
  rfl

private theorem chunkExtents_monotone (o : Outcome) (e : Extent) (chunks : List ByteArray) :
    e.wireBytes ≤ (chunkExtents o e chunks).wireBytes ∧
      e.highWater.outputFrameBytes ≤ (chunkExtents o e chunks).highWater.outputFrameBytes := by
  induction chunks generalizing e with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons first rest ih =>
    rw [chunkExtents_cons]
    have later := ih (chunkExtent o e first)
    constructor
    · apply Nat.le_trans _ later.1
      simp [chunkExtent, payloadExtent, frameExtent, trackChunk, trackFrame]
    · apply Nat.le_trans _ later.2
      exact Nat.le_max_left ..

/-- The proof of host coverage is monotone in all three resources and is
separate from any external read/write operation. -/
structure ReportStorage.Covers (host need : ReportStorage) : Prop where
  frame : need.frameBytes ≤ host.frameBytes
  wire : need.wireBytes ≤ host.wireBytes
  payload : need.readerSpoolBytes ≤ host.readerSpoolBytes

private theorem terminal_grows (o : Outcome) (e : Extent) :
    e.wireBytes ≤ (terminalExtent o e).wireBytes ∧
    (terminalExtent o e).wireBytes = e.wireBytes + (completeFrame o e.bytes e.highWater).utf8ByteSize := by
  simp [terminalExtent, trackComplete]

private theorem outcome_fits (plan : SelectedReport) (fragments : List ByteArray) (budget : ReportStorage)
    (covered : budget.Covers (reportStorage plan.outcome (traceExtent plan fragments))) :
    (outcomeFrame plan.outcome).utf8ByteSize ≤ budget.frameBytes ∧
      0 + (outcomeFrame plan.outcome).utf8ByteSize ≤ budget.wireBytes := by
  have grows := chunkExtents_monotone plan.outcome (outcomeExtent plan) (bodySchedule firstPending fragments)
  have high : (outcomeExtent plan).highWater.outputFrameBytes = (outcomeFrame plan.outcome).utf8ByteSize := by
    simp [outcomeExtent, trackFrame]
  have wire : (outcomeExtent plan).wireBytes = (outcomeFrame plan.outcome).utf8ByteSize := by
    simp [outcomeExtent, trackFrame]
  have toTerminal := terminal_grows plan.outcome (tracePrefixExtent plan fragments)
  refine ⟨?_,?_⟩
  · rw [← high]
    exact Nat.le_trans grows.2 (Nat.le_trans (Nat.le_max_left ..) covered.frame)
  · rw [Nat.zero_add, ← wire]
    exact Nat.le_trans grows.1 (Nat.le_trans toTerminal.1 covered.wire)

/-- Any chunk actually on the suffix of this traced schedule fits the
resource vector for the *whole* measured schedule. Its offset, JSON/hex
width, and previously sent bytes all come from the same reached counters. -/
theorem traced_chunk_fits (o : Outcome) (extent target : Extent) (first : ByteArray) (rest : List ByteArray)
    (budget : ReportStorage) (schedule : chunkExtents o extent (first :: rest) = target)
    (covered : budget.Covers (reportStorage o (terminalExtent o target))) :
    (chunkFrame o extent.bytes first).utf8ByteSize ≤ budget.frameBytes ∧
      extent.wireBytes + (chunkFrame o extent.bytes first).utf8ByteSize ≤ budget.wireBytes := by
  have grows := chunkExtents_monotone o (chunkExtent o extent first) rest
  rw [chunkExtents_cons] at schedule
  rw [schedule] at grows
  constructor
  · have high : (chunkFrame o extent.bytes first).utf8ByteSize ≤
        (chunkExtent o extent first).highWater.outputFrameBytes := Nat.le_max_right ..
    exact Nat.le_trans high (Nat.le_trans grows.2 (Nat.le_trans (Nat.le_max_left ..) covered.frame))
  · exact Nat.le_trans grows.1 (Nat.le_trans (terminal_grows o target).1 covered.wire)

private theorem terminal_fits (o : Outcome) (prior : Extent) (budget : ReportStorage)
    (covered : budget.Covers (reportStorage o (terminalExtent o prior))) :
    (completeFrame o prior.bytes prior.highWater).utf8ByteSize ≤ budget.frameBytes ∧
      prior.wireBytes + (completeFrame o prior.bytes prior.highWater).utf8ByteSize ≤ budget.wireBytes := by
  have wire : (terminalExtent o prior).wireBytes ≤ budget.wireBytes := covered.wire
  rw [(terminal_grows o prior).2] at wire
  exact ⟨Nat.le_trans (Nat.le_max_right ..) covered.frame, wire⟩

end Zcash.Runtime.NU8ReportRefinement
