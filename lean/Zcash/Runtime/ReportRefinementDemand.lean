module

public import Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportRefinement
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.ReportRefinement
open Report

/-- Counts the reached fragments of the same document without storing a
logical string, retaining frames or requiring an output file. -/
def measureDocumentBytes (body : Document) : IO Nat := do
  let bytes ← IO.mkRef 0
  body (fun fragment => bytes.modify (· + fragment.size))
  bytes.get

/-- Count-only measurement evidence. This does not assume `Attempts.record`,
spool creation, append, flush or snapshot output has succeeded. -/
def MeasuredDocumentBytes (body : Document) (bytes : Nat) : Prop :=
  ∃ s t : World, measureDocumentBytes body s = .ok bytes t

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
  Report.measure plan.outcome plan.inputFrameBytes plan.document

def SelectedReport.deliver (plan : SelectedReport) : IO Unit :=
  Report.deliver plan.outcome plan.inputFrameBytes plan.document

/-- Exact world-indexed report geometry at the selected snapshot cut. This
does not run, or make any success assumption about, the real output sink. -/
def SelectedReport.DemandAt (plan : SelectedReport) (snapshot : World) (extent : Extent) : Prop :=
  ∃ after, plan.measure snapshot = .ok extent after

theorem SelectedReport.demand_is_measured {plan : SelectedReport} {snapshot extent}
    (cut : plan.DemandAt snapshot extent) :
    MeasuredReport plan.outcome plan.inputFrameBytes plan.document extent := by
  obtain ⟨after, measured⟩ := cut
  exact ⟨snapshot, after, measured⟩

end Zcash.Runtime.ReportRefinement
