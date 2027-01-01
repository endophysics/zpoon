module

public import Zcash.Runtime.NU8ReportRefinementDemand
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
public import Zcash.Runtime.ReportRefinementSpool
import all Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.ReportRefinementSpool
import all Zcash.Runtime.NU8ReportRefinementDemand
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.ReportRefinement
open Report

/-- Reached operations of the actual spool append. This includes the
optional count-only decision and the lazy file open, then quantifies over
only the selected body's fragment writes. The final stats set corresponds
to the reached measured count, not to predicted availability. The failure
path and the worker result are not fields of this premise. -/
def AttemptRecordAvailable (attempts : Attempts) (row : AttemptRecord) (start : World)
    (availableBytes : Nat) : Prop :=
  ∃ before readAt width chosenAt file path opened counter ready cursor afterWrite mandatoryBytes,
    (attempts.stats.get : IO AttemptStats) start = .ok before readAt ∧
    attemptWidth (attempts.optionalBytes - before.retainedBytes) row readAt = .ok width chosenAt ∧
    attempts.openFile chosenAt = .ok (.ok (file,path)) opened ∧
    IO.mkRef (0 : Nat) opened = .mk counter ready ∧
    let comma := if before.bytes = 0 then 0 else 1
    let bodyBytes := width.getD mandatoryBytes
    let extent := comma + bodyBytes
    let cut : AttemptCut := ⟨before.bytes, attempts.optionalBytes - before.retainedBytes⟩
    MeasuredDocumentBytes (mandatoryAttemptDocument row) mandatoryBytes ∧
    attemptAppendReserve cut mandatoryBytes ≤ availableBytes ∧
    width.getD 0 ≤ cut.optionalRemaining ∧
    cursor ready 0 ∧ SpoolSink file counter availableBytes cursor afterWrite ∧
    (∀ afterComma, cursor afterComma comma →
      DocumentAppend (selectedAttemptDocument row width) cursor afterComma comma bodyBytes) ∧
    (∀ afterBody, cursor afterBody extent → ∃ flushed, file.flush afterBody = .ok () flushed ∧
      ∃ readCount, (counter.get : IO Nat) flushed = .ok extent readCount ∧
        ∃ acknowledged, (attempts.stats.set (recorded before width extent) : IO Unit) readCount = .ok () acknowledged)

theorem AttemptRecordAvailable.atCut {attempts row start availableBytes}
    (service : AttemptRecordAvailable attempts row start availableBytes) :
    ∃ cut t mandatoryBytes, readAttemptCut attempts start = .ok cut t ∧
      MeasuredDocumentBytes (mandatoryAttemptDocument row) mandatoryBytes ∧
      attemptAppendReserve cut mandatoryBytes ≤ availableBytes := by
  obtain ⟨before, readAt, _, _, _, _, _, _, _, _, _, mandatoryBytes, read, _, _, _,
    measured, capacity, _⟩ := service
  exact ⟨_,readAt,mandatoryBytes,readAttemptCut_reads attempts read,measured,capacity⟩

/-- Under reachable primitive spool availability, the actual record path
returns true. File storage is not replaced by optional diagnostics, nor do
we assume a successful worker return, or successful `Attempts.record` among
the premises. The state returned is the one after the actual flush and
stats update, in that order. -/
theorem attempts_record_available {attempts : Attempts} {row : AttemptRecord} {start : World}
    {availableBytes : Nat} (services : AttemptRecordAvailable attempts row start availableBytes) :
    ∃ t, attempts.record row start = .ok true t := by
  obtain ⟨before, readAt, width, chosenAt, file, path, opened, counter, ready, cursor, afterWrite,
    mandatoryBytes, read, chosen, openFile, allocated,
    _, capacity, measuredFits, initial, primitives, document, commit⟩ := services
  let comma := if before.bytes = 0 then 0 else 1
  have fits : comma + width.getD mandatoryBytes ≤ availableBytes := by
    have extent := attemptAppendReserve_covers
      ⟨before.bytes, attempts.optionalBytes - before.retainedBytes⟩ mandatoryBytes width measuredFits
    exact Nat.le_trans (by simpa only [Nat.add_comm] using extent) capacity
  have commaFits : comma ≤ availableBytes := by omega
  obtain ⟨afterComma, separated, atDocument⟩ := spoolSeparator primitives before initial commaFits
  obtain ⟨afterBody, wrote, finalCursor⟩ := document afterComma atDocument (attemptWrite file counter) atDocument
    (fun s n fragment reached bounded => primitives.forward reached (Nat.le_trans bounded fits))
  obtain ⟨flushed, flush, readCount, bytes, acknowledged, recordedStats⟩ := commit afterBody finalCursor
  have allocatedIO : (liftM (IO.mkRef (0 : Nat)) : IO (IO.Ref Nat)) opened = .ok counter ready := by
    change BaseIO.toEIO (IO.mkRef (0 : Nat)) opened = _
    unfold BaseIO.toEIO
    rw [allocated]
  have documentRan : selectedAttempt row.fields row.document width (attemptWrite file counter) afterComma =
      .ok () afterBody := wrote
  refine ⟨acknowledged, ?_⟩
  unfold Attempts.record Attempts.append
  simp only [bindIO_apply, read, chosen, catchIO_apply, openFile, allocatedIO, separated, documentRan,
    flush, bytes, recordedStats, pureIO_apply]

end Zcash.Runtime.ReportRefinement
