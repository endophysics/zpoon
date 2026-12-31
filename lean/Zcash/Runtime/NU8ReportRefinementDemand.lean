module

public import Zcash.Runtime.NU8ReportRefinement
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinement
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report

/-- Counts the reached fragments of the same document without storing a
logical string, retaining frames or requiring an output file. -/
def measureDocumentBytes (body : Document) : IO Nat := do
  let bytes ← IO.mkRef 0
  body (fun fragment => bytes.modify (· + fragment.size))
  bytes.get

/-- The exact production row encoder at the append boundary. `none`
selects the mandatory summary and `some` selects the measured full row. -/
def selectedAttemptDocument (row : AttemptRecord) (optionalWidth : Option Nat) : Document :=
  selectedAttempt row.fields row.document optionalWidth

/-- The document actually appended when optional detail is omitted. -/
def mandatoryAttemptDocument (row : AttemptRecord) : Document :=
  selectedAttemptDocument row none

def measureMandatoryAttempt (row : AttemptRecord) : IO Nat :=
  measureDocumentBytes (mandatoryAttemptDocument row)

/-- Count-only measurement evidence. This does not assume `Attempts.record`,
spool creation, append, flush or snapshot output has succeeded. -/
def MeasuredDocumentBytes (body : Document) (bytes : Nat) : Prop :=
  ∃ s t : World, measureDocumentBytes body s = .ok bytes t

/-- Mandatory capacity is charged for all bounded attempt coordinates and
source/replay fields that actually occur in each row. This is a per-row
count-only computation, independent of optional output volume. -/
inductive MeasuredMandatoryRows : List AttemptRecord → List Nat → Prop where
  | nil : MeasuredMandatoryRows [] []
  | cons {row rows bytes widths} (measure : MeasuredDocumentBytes (mandatoryAttemptDocument row) bytes)
      (rest : MeasuredMandatoryRows rows widths) : MeasuredMandatoryRows (row :: rows) (bytes :: widths)

/-- Statistics at the actual spool's append cut, not inferred from a
retained-controller generation. A torn write does not advance this cut. -/
structure AttemptCut where
  acknowledgedBytes : Nat
  optionalRemaining : Nat

def readAttemptCut (attempts : Attempts) : IO AttemptCut := do
  let before ← attempts.stats.get
  return ⟨before.bytes, attempts.optionalBytes - before.retainedBytes⟩

private theorem readAttemptCut_reads (attempts : Attempts) {s t : World} {before : AttemptStats}
    (read : (attempts.stats.get : IO AttemptStats) s = .ok before t) :
    readAttemptCut attempts s =
      .ok ⟨before.bytes, attempts.optionalBytes - before.retainedBytes⟩ t := by
  simp only [readAttemptCut, bindIO_apply, pureIO_apply, read]

/-- Additional bytes needed for this actual row, including its comma, if
the caller wants to cover either legal choice of detailed/fallback encoding.
This is also sufficient space for any torn prefix of that append. -/
def attemptAppendReserve (cut : AttemptCut) (mandatoryBytes : Nat) : Nat :=
  max cut.optionalRemaining mandatoryBytes + if cut.acknowledgedBytes = 0 then 0 else 1

/-- At this cut the recorder either consumes bytes from the remaining
optional budget or writes its precisely measured mandatory summary. -/
theorem attemptAppendReserve_covers (cut : AttemptCut) (mandatoryBytes : Nat) (width : Option Nat)
    (fit : width.getD 0 ≤ cut.optionalRemaining) :
    width.getD mandatoryBytes + (if cut.acknowledgedBytes = 0 then 0 else 1) ≤
      attemptAppendReserve cut mandatoryBytes := by
  apply Nat.add_le_add_right
  cases width with
  | none => exact Nat.le_max_right ..
  | some _ => exact Nat.le_trans fit (Nat.le_max_left ..)

/-- Capacity for installed spool rows plus the first append that may fail.
Pass that attempted row as the last measured row if one can be reached.
The optional quota bounds the *whole* retained verbose rows, not their
excess over summaries; adding all summaries is therefore conservative. -/
def attemptSpoolReserve (optionalBytes : Nat) (mandatoryWidths : List Nat) : Nat :=
  optionalBytes + requiredAttemptSpoolBytes mandatoryWidths

/-- Selection of each exact row width before appending. The remaining
optional budget is threaded just as in `Attempts.record`. The stored width
for a full row is measured from the real row document; an omitted detail
charges no optional bytes and writes its real summary. The relation is
independent of file writes and does not postulate successful append. -/
inductive SelectedAttemptWidths : Nat → List AttemptRecord → List Nat → List Nat → Prop where
  | nil : SelectedAttemptWidths remaining [] [] []
  | mandatory {remaining row rows summaryBytes summaries selected}
      (rest : SelectedAttemptWidths remaining rows summaries selected) :
      SelectedAttemptWidths remaining (row :: rows) (summaryBytes :: summaries) (summaryBytes :: selected)
  | verbose {remaining row rows summaryBytes summaries fullBytes selected}
      (fit : fullBytes ≤ remaining)
      (full : MeasuredDocumentBytes row.document fullBytes)
      (rest : SelectedAttemptWidths (remaining - fullBytes) rows summaries selected) :
      SelectedAttemptWidths remaining (row :: rows) (summaryBytes :: summaries) (fullBytes :: selected)

private theorem SelectedAttemptWidths.lengths {remaining rows summaries selected}
    (schedule : SelectedAttemptWidths remaining rows summaries selected) :
    selected.length = summaries.length := by
  induction schedule <;> simp_all

private theorem SelectedAttemptWidths.bytes {remaining rows summaries selected}
    (schedule : SelectedAttemptWidths remaining rows summaries selected) :
    selected.sum ≤ remaining + summaries.sum := by
  induction schedule with
  | nil => simp
  | mandatory _ ih => simp only [List.sum_cons] at *; omega
  | verbose fit _ _ ih => simp only [List.sum_cons] at *; omega

/-- The mandatory+verbose reserve covers the selected attempted spool
extent even if the last write tears after its last byte. The result uses
actual summary measurements for all rows, and doesn't ask the caller to
anticipate which optional rows survive the cap. -/
theorem attemptSpoolReserve_sufficient {remaining rows summaries selected}
    (_mandatory : MeasuredMandatoryRows rows summaries)
    (schedule : SelectedAttemptWidths remaining rows summaries selected) :
    requiredAttemptSpoolBytes selected ≤ attemptSpoolReserve remaining summaries := by
  have tally := schedule.bytes
  have count := schedule.lengths
  simp only [attemptSpoolReserve, requiredAttemptSpoolBytes]
  omega

/-- One complete decision, including `none` on optional measurement
failure or exhaustion. In that case the measurement attached to the
selected row is exactly that of the concrete fallback document. -/
theorem selectedAttempt_width {row : AttemptRecord} {optional : Option Nat} {mandatoryBytes : Nat}
    (mandatory : MeasuredDocumentBytes (mandatoryAttemptDocument row) mandatoryBytes)
    (verbose : ∀ bytes, optional = some bytes → MeasuredDocumentBytes row.document bytes) :
    MeasuredDocumentBytes (selectedAttemptDocument row optional) (optional.getD mandatoryBytes) := by
  cases optional with
  | none => exact mandatory
  | some width =>
    simp only [selectedAttemptDocument, selectedAttempt, Option.isSome, ite_true, Option.getD]
    exact verbose width rfl

/-- Unlike a trace of arbitrary row sizes, this schedule has measured the
actual selected document of each reached attempt, with no external writes. -/
inductive MeasuredSelectedRows : List AttemptRecord → List Nat → Prop where
  | nil : MeasuredSelectedRows [] []
  | cons {row rows written widths} (optionalWidth : Option Nat)
      (measure : MeasuredDocumentBytes (selectedAttemptDocument row optionalWidth) written)
      (rest : MeasuredSelectedRows rows widths) : MeasuredSelectedRows (row :: rows) (written :: widths)

theorem SelectedAttemptWidths.selected_measured {remaining rows summaries selected}
    (mandatory : MeasuredMandatoryRows rows summaries)
    (schedule : SelectedAttemptWidths remaining rows summaries selected) :
    MeasuredSelectedRows rows selected := by
  induction schedule with
  | nil => exact .nil
  | mandatory _ ih =>
    cases mandatory with
    | cons measured rest => exact .cons none measured (ih rest)
  | verbose _ full _ ih =>
    cases mandatory with
    | cons measured rest =>
      exact .cons (some _) (selectedAttempt_width measured (fun _ equal => by
        cases equal
        exact full)) (ih rest)

/-- Upper bound on physical bytes of successful previous rows and a torn
last append. The last row's bytes are charged even if its stats did not
advance and the reported replay prefix ignores them. -/
theorem attemptSpoolReserve_torn {remaining rows summaries previous next written}
    (mandatory : MeasuredMandatoryRows rows summaries)
    (schedule : SelectedAttemptWidths remaining rows summaries (previous ++ [next]))
    (partialAppend : written ≤ next + if previous.isEmpty then 0 else 1) :
    requiredAttemptSpoolBytes previous + written ≤ attemptSpoolReserve remaining summaries := by
  apply Nat.le_trans _ (attemptSpoolReserve_sufficient mandatory schedule)
  cases previous <;> simp [requiredAttemptSpoolBytes, List.sum_append, List.length_append] at * <;> omega

/-- This witness measures a frozen report *with the actual `emit` schedule*,
using a no-output sink. It includes the outcome, LF, offsets/hex envelopes
and terminal frame, and does not assume any real output sink's availability.
Use the exact outcome and document of the selected worker snapshot here. -/
def MeasuredReport (outcome : Outcome) (inputFrameBytes : Nat) (body : Document)
    (extent : Extent) : Prop :=
  ∃ s t : World, measure outcome inputFrameBytes body s = .ok extent t

structure ReportStorage where
  frameBytes : Nat
  wireBytes : Nat
  readerSpoolBytes : Nat
  deriving Repr

def reportStorage (outcome : Outcome) (extent : Extent) : ReportStorage :=
  ⟨requiredFrameBytes outcome extent, extent.wireBytes, extent.bytes⟩

/-- The terminal frame is included in the caller's receive requirement
even though its size is not sampled in its own high-water fields. -/
theorem measuredReport_last_frame {outcome inputFrameBytes body extent}
    (_evidence : MeasuredReport outcome inputFrameBytes body extent) :
    (completeFrame outcome extent.bytes extent.highWater).utf8ByteSize ≤
      (reportStorage outcome extent).frameBytes :=
  (requiredFrameBytes_covers outcome extent).2

/-- Fixed report plan for one selected worker response. Its dynamic batch
and attempt views must be read at that invocation's snapshot cut. A
count-only run still needs read access to any real already-written spool. -/
structure SelectedReport where
  outcome : Outcome
  inputFrameBytes : Nat
  document : Document

def SelectedReport.measure (plan : SelectedReport) : IO Extent :=
  NU8Report.measure plan.outcome plan.inputFrameBytes plan.document

def SelectedReport.deliver (plan : SelectedReport) : IO Unit :=
  NU8Report.deliver plan.outcome plan.inputFrameBytes plan.document

/-- Exact world-indexed report geometry at the selected snapshot cut. This
does not run, or make any success assumption about, the real output sink. -/
def SelectedReport.DemandAt (plan : SelectedReport) (snapshot : World) (extent : Extent) : Prop :=
  ∃ after, plan.measure snapshot = .ok extent after

theorem SelectedReport.demand_is_measured {plan : SelectedReport} {snapshot extent}
    (cut : plan.DemandAt snapshot extent) :
    MeasuredReport plan.outcome plan.inputFrameBytes plan.document extent := by
  obtain ⟨after, measured⟩ := cut
  exact ⟨snapshot, after, measured⟩

end Zcash.Runtime.NU8ReportRefinement
