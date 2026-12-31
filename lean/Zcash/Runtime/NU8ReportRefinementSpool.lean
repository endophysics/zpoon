module

public import Zcash.Runtime.NU8ReportRefinementDemand
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinement
import all Zcash.Runtime.NU8ReportRefinementDemand
import all Init.System.IO
import all Init.System.ST
import Init.Omega

public section
namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report

/-- Availability at the logical extent already emitted by one append.
The file write and byte-counter update are distinct reached primitives.
`afterWrite` relates the world before the counter has been advanced. -/
structure SpoolSink (file : IO.FS.Handle) (counter : IO.Ref Nat) (availableBytes : Nat)
    (cursor : World → Nat → Prop) (afterWrite : World → Nat → ByteArray → Prop) : Prop where
  write : ∀ s n fragment, cursor s n → n + fragment.size ≤ availableBytes →
    ∃ t, file.write fragment s = .ok () t ∧ afterWrite t n fragment
  count : ∀ s n fragment, afterWrite s n fragment →
    ∃ t, (counter.modify (· + fragment.size) : IO Unit) s = .ok () t ∧ cursor t (n + fragment.size)

private theorem SpoolSink.forward {file counter available cursor afterWrite}
    (primitives : SpoolSink file counter available cursor afterWrite) {s n fragment}
    (reached : cursor s n) (fits : n + fragment.size ≤ available) :
    ∃ t, attemptWrite file counter fragment s = .ok () t ∧ cursor t (n + fragment.size) := by
  obtain ⟨afterWrite, wrote, pending⟩ := primitives.write s n fragment reached fits
  obtain ⟨u, counted, next⟩ := primitives.count afterWrite n fragment pending
  exact ⟨u, by simp only [attemptWrite, bindIO_apply, wrote, counted], next⟩

/-- The selected document's callback contract at the reached cut. It is
parametric in the sink: it states the demand and order of its actual
fragments, and preserves the cursor through its own internal bookkeeping.
It neither asserts that any particular spool write succeeds nor that an
attempt succeeds. -/
def DocumentAppend (body : Document) (cursor : World → Nat → Prop)
    (s : World) (prefixBytes bodyBytes : Nat) : Prop :=
  ∀ write : ByteArray → IO Unit, cursor s prefixBytes →
    (∀ atWorld bytes fragment, cursor atWorld bytes → bytes + fragment.size ≤ prefixBytes + bodyBytes →
      ∃ t, write fragment atWorld = .ok () t ∧ cursor t (bytes + fragment.size)) →
    ∃ t, body write s = .ok () t ∧ cursor t (prefixBytes + bodyBytes)

theorem DocumentAppend.text (value : String) (cursor : World → Nat → Prop)
    (s : World) (prefixBytes : Nat) :
    DocumentAppend (NU8Report.text value) cursor s prefixBytes value.toUTF8.size := by
  intro write reached primitive
  exact primitive s prefixBytes value.toUTF8 reached (Nat.le_refl _)

/-- The obligation for successive parts of a document uses the actual
world after the first part, not an independently chosen spool cursor. -/
theorem DocumentAppend.then {left right : Document} {cursor : World → Nat → Prop}
    {s : World} {prior first rest : Nat}
    (l : DocumentAppend left cursor s prior first)
    (r : ∀ t, cursor t (prior + first) → DocumentAppend right cursor t (prior + first) rest) :
    DocumentAppend (fun write => left write >>= fun _ => right write) cursor s prior (first + rest) := by
  intro write start primitive
  obtain ⟨mid, ranLeft, reached⟩ := l write start (fun t n frag step fits =>
    primitive t n frag step (by omega))
  obtain ⟨t, ranRight, final⟩ := r mid reached write reached (fun w n frag step fits =>
    primitive w n frag step (by omega))
  exact ⟨t,by simp only [bindIO_apply, ranLeft, ranRight],by simpa only [Nat.add_assoc] using final⟩

private theorem spoolSeparator {file counter available cursor afterWrite start}
    (primitives : SpoolSink file counter available cursor afterWrite) (before : AttemptStats)
    (initial : cursor start 0) (fits : (if before.bytes = 0 then 0 else 1) ≤ available) :
    ∃ t, (if before.bytes == 0 then (pure () : IO Unit)
      else text "," (attemptWrite file counter)) start = .ok () t ∧
      cursor t (if before.bytes = 0 then 0 else 1) := by
  by_cases first : before.bytes = 0
  · exact ⟨start, by simp [first, pureIO_apply], by simpa [first] using initial⟩
  · have one : ",".utf8ByteSize = 1 := by decide
    obtain ⟨t, wrote, next⟩ := primitives.forward (fragment := ",".toUTF8) initial (by
      simpa [one, first] using fits)
    exact ⟨t, by simpa [first, text] using wrote, by simpa [first, one] using next⟩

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
  unfold Attempts.record
  simp only [bindIO_apply, read, chosen, catchIO_apply, openFile, allocatedIO, separated, documentRan,
    flush, bytes, recordedStats, pureIO_apply]

end Zcash.Runtime.NU8ReportRefinement
