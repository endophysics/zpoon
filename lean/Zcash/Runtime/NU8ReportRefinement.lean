module

public import Zcash.Runtime.NU8Report
public import Zcash.Runtime.NU8ReportRefinementProducer
import all Zcash.Runtime.NU8Report
import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.Basic
import Std.Data.TreeMap.Raw.Lemmas
import Init.Data.List.TakeDrop
import Init.Omega

@[expose] public section
namespace Zcash.Runtime.NU8ReportRefinement
open Lean NU8Report

abbrev World := ST.Internal.Void IO.RealWorld

private theorem bindIO_apply (act : IO α) (next : α → IO β) (s : World) :
    (act >>= next) s =
      match act s with
      | .ok a t => next a t
      | .error e t => .error e t := by
  change EST.bind act next s = _
  unfold EST.bind
  cases act s <;> rfl

private theorem pureIO_apply (a : α) (s : World) : (pure a : IO α) s = .ok a s := by rfl

private theorem discardIO_apply (act : IO α) (s : World) :
    (discard act : IO Unit) s =
      match act s with
      | .ok _ t => .ok () t
      | .error e t => .error e t := by
  change (act >>= fun _ => (pure () : IO Unit)) s = _
  rw [bindIO_apply]
  cases act s <;> rfl

private theorem catchIO_apply (act : IO α) (handler : IO.Error → IO α) (s : World) :
    (tryCatch act handler : IO α) s =
      match act s with
      | .ok a t => .ok a t
      | .error e t => handler e t := by
  change EST.tryCatch act handler s = _
  unfold EST.tryCatch
  cases act s <;> rfl

private theorem io_unit (act : IO Unit) : (act >>= fun _ => pure ()) = act := by
  funext s
  rw [bindIO_apply]
  cases act s with
  | error => rfl
  | ok x _ => cases x; rfl

private theorem io_assoc (a : IO α) (f : α → IO β) (g : β → IO γ) :
    ((a >>= f) >>= g) = (a >>= fun x => f x >>= g) := by
  funext s
  simp only [bindIO_apply]
  cases a s <;> rfl

/-- The order specification for reverse-spine observations. This action is
not used to materialize or reverse the spine at runtime. -/
def rowsIO (emit : α → IO Unit) : List α → IO Unit
  | [] => pure ()
  | x :: xs => emit x >>= fun _ => rowsIO emit xs

private theorem rowsIO_append (emit : α → IO Unit) (left right : List α) :
    rowsIO emit (left ++ right) = (rowsIO emit left >>= fun _ => rowsIO emit right) := by
  induction left with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, rowsIO, ih, io_assoc]

private theorem chronologicalAt_eq (emit : α → IO Unit) (k n : Nat) (rows : List α)
    (fits : n ≤ 2 ^ k) :
    chronologicalAt emit (k + 1) n rows = rowsIO emit (rows.take n).reverse := by
  induction k generalizing n rows with
  | zero =>
    simp only [Nat.pow_zero] at fits
    match n with
    | 0 => rfl
    | 1 => cases rows <;> simp [chronologicalAt, rowsIO, io_unit]
    | n + 2 => omega
  | succ k ih =>
    match n with
    | 0 => rfl
    | 1 => cases rows <;> simp [chronologicalAt, rowsIO, io_unit]
    | n + 2 =>
      cases rows with
      | nil => rfl
      | cons x xs =>
        let left := (n + 2) / 2
        let right := n + 2 - left
        have doubled : n + 2 ≤ 2 ^ k * 2 := by simpa only [Nat.pow_succ] using fits
        have fitsLeft : left ≤ 2 ^ k := by dsimp [left]; omega
        have fitsRight : right ≤ 2 ^ k := by dsimp [right, left]; omega
        have partition : (x :: xs).take (n + 2) =
            (x :: xs).take left ++ ((x :: xs).drop left).take right := by
          rw [← List.take_add]
          congr 1
          dsimp [right, left]
          omega
        change (chronologicalAt emit (k + 1) right ((x :: xs).drop left) >>= fun _ =>
          chronologicalAt emit (k + 1) left (x :: xs)) = _
        rw [ih right ((x :: xs).drop left) fitsRight, ih left (x :: xs) fitsLeft, partition,
          List.reverse_append, rowsIO_append]

/-- Equality in `IO`, including early errors and the exact callback order.
This covers retained issued rows even when the spine is much longer than a
physical frame; it also covers the frozen prefix used in a batch report. -/
theorem chronologicalPrefix_eq (emit : α → IO Unit) (rows : List α) (count : Nat) :
    chronologicalPrefix rows count emit = rowsIO emit (rows.take count).reverse := by
  apply chronologicalAt_eq
  by_cases zero : count = 0
  · simp [zero]
  · exact Nat.le_of_lt ((Nat.log2_lt zero).mp (Nat.lt_succ_self _))

theorem chronological_eq (emit : α → IO Unit) (rows : List α) :
    chronological rows emit = rowsIO emit rows.reverse := by
  simp [chronological, chronologicalPrefix_eq]

/-- Optional diagnostic elision preserves the value of every present
mandatory field, including the owner, original-source coordinates and
charges. The new omission field is separate from all mandatory names. -/
private theorem attemptSummary_field {row : Json} {name reason : String} {v : Json}
    (mandatory : name ∈ summaryKeys) (present : row.getObjVal? name = .ok v) :
    (attemptSummary row reason).getObjVal? name = .ok v := by
  let includeField (key : String) := (row.getObjVal? key).toOption.map (key, ·)
  let fields := ("diagnosticsOmitted", toJson reason) :: summaryKeys.filterMap includeField
  have different : ("diagnosticsOmitted" :: summaryKeys).Pairwise
      (fun a b => ¬ compare a b = .eq) := by decide
  have dist : fields.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    change (("diagnosticsOmitted", toJson reason) :: summaryKeys.filterMap includeField).Pairwise _
    rw [List.pairwise_cons] at different ⊢
    refine ⟨?_, ?_⟩
    · intro entry h
      obtain ⟨key, mem, chosen⟩ := List.mem_filterMap.mp h
      unfold includeField at chosen
      cases hv : (row.getObjVal? key).toOption <;> simp [hv] at chosen
      subst entry
      exact different.1 key mem
    · apply different.2.filterMap includeField
      intro a b neq av ha bv hb
      unfold includeField at ha hb
      cases hva : (row.getObjVal? a).toOption <;> simp [hva] at ha
      cases hvb : (row.getObjVal? b).toOption <;> simp [hvb] at hb
      subst av bv
      exact neq
  have found : (name,v) ∈ fields :=
    List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨name, mandatory, by
      simp [includeField, present, Except.toOption]⟩)
  have get := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k' := name)
    (by simp) dist found
  unfold attemptSummary Json.mkObj
  change (Json.obj (Std.TreeMap.Raw.ofList fields)).getObjVal? name = .ok v
  simp only [Json.getObjVal?]
  change (match (Std.TreeMap.Raw.ofList fields compare)[name]? with
    | some found => Except.ok found
    | none => Except.error s!"property not found: {name}") = Except.ok v
  rw [get]

private theorem recorded_budget {before : AttemptStats} {budget size : Nat} {width : Option Nat}
    (current : before.retainedBytes ≤ budget) (fit : width.getD 0 ≤ budget - before.retainedBytes) :
    (recorded before width size).retainedBytes ≤ budget := by
  simp only [recorded]
  omega

private theorem recorded_counts (before : AttemptStats) (width : Option Nat) (written : Nat) :
    let next := recorded before width written
    next.bytes = before.bytes + written ∧
      next.retained + next.dropped = before.retained + before.dropped + 1 ∧
      next.retainedBytes = before.retainedBytes + width.getD 0 := by
  cases width <;> simp [recorded] <;> omega

private theorem recordFailed_prefix (before : AttemptStats) (summary : Json) :
    let after := recordFailed before summary
    after.bytes = before.bytes ∧ after.retainedBytes = before.retainedBytes ∧
      after.retained = before.retained ∧ after.dropped = before.dropped + 1 ∧
      after.lastFailed = some (attemptSummary summary "spool") := by
  simp [recordFailed]

/-- Spool allocation for the selected row documents (bytes after optional
detail selection), including each separator. Include the first rejected
append's full selected body when budgeting space for a possibly torn write.
The surrounding report's brackets and final failure summary are report
bytes, not bytes retained in this spool. -/
def requiredAttemptSpoolBytes (selectedRowBytes : List Nat) : Nat :=
  selectedRowBytes.sum + (selectedRowBytes.length - 1)

private def separatedRows (first : Bool) : List Nat → List Nat
  | [] => []
  | size :: more => (size + if first then 0 else 1) :: separatedRows false more

private theorem separatedRows_bytes (first : Bool) (widths : List Nat) :
    (separatedRows first widths).sum =
      widths.sum + (widths.length - if first then 1 else 0) := by
  induction widths generalizing first with
  | nil => cases first <;> simp [separatedRows]
  | cons width rest ih => cases first <;> simp [separatedRows, ih] <;> omega

/-- Prefix storage does not decrease when another selected row is supplied. -/
theorem requiredAttemptSpoolBytes_mono (earlier later : List Nat) :
    requiredAttemptSpoolBytes earlier ≤ requiredAttemptSpoolBytes (earlier ++ later) := by
  simp only [requiredAttemptSpoolBytes, List.sum_append, List.length_append]
  omega

/-- Storage is cumulative acknowledged spool bytes, not the optional-detail
budget. The latter does not prevent an arbitrarily large number of mandatory
rows; each successful append adds its reached extent, including separators. -/
private theorem spool_bytes (before : AttemptStats) (writes : List (Option Nat × Nat)) :
    (writes.foldl (fun s entry => recorded s entry.1 entry.2) before).bytes =
      before.bytes + (writes.map Prod.snd).sum := by
  induction writes generalizing before with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    simp [recorded, Nat.add_assoc]

private theorem spool_bytes_selected {writes : List (Option Nat × Nat)} {selected : List Nat}
    (withSeparators : writes.map Prod.snd = separatedRows true selected) :
    (writes.foldl (fun s entry => recorded s entry.1 entry.2) ({} : AttemptStats)).bytes =
      requiredAttemptSpoolBytes selected := by
  rw [spool_bytes, withSeparators]
  simpa [requiredAttemptSpoolBytes] using separatedRows_bytes true selected

private def afterChunk (o : Outcome) (e : Extent) (payload : ByteArray) : Extent :=
  trackChunk (trackFrame e (chunkFrame o e.bytes payload).utf8ByteSize) payload.size

/-- Each acknowledged chunk extends exactly the previous logical byte
extent. It is framed at that previous offset and in the same invocation.
All instrumented quantities come from the reached byte arrays and the
actual physical envelopes, not from a resource prediction. -/
private theorem chunk_extent (o : Outcome) (e : Extent) (payload : ByteArray) :
    let line := chunkFrame o e.bytes payload
    let next := afterChunk o e payload
    next.bytes = e.bytes + payload.size ∧ next.frames = e.frames + 1 ∧
      next.wireBytes = e.wireBytes + line.utf8ByteSize ∧
      next.highWater.outputPayloadBytes = max e.highWater.outputPayloadBytes payload.size ∧
      next.highWater.outputFrameBytes = max e.highWater.outputFrameBytes line.utf8ByteSize ∧
      next.highWater.inputFrameBytes = e.highWater.inputFrameBytes := by
  simp [afterChunk, trackFrame, trackChunk]

private theorem writePayload_ok (sink : String → IO Unit) (o : Outcome) (r : IO.Ref Extent)
    (payload : ByteArray) (extent : Extent) {s t u v w : World}
    (counter : (r.get : IO Extent) s = .ok extent t)
    (wrote : sink (chunkFrame o extent.bytes payload) t = .ok () u)
    (framed : (r.modify (trackFrame · (chunkFrame o extent.bytes payload).utf8ByteSize) : IO Unit) u =
      .ok () v)
    (counted : (r.modify (trackChunk · payload.size) : IO Unit) v = .ok () w) :
    writePayload sink o r payload s = .ok () w := by
  simp only [writePayload, send, bindIO_apply, counter, wrote, framed, counted]

/-- Largest physical line of the reached transport schedule, including the
LF of the terminal frame. `Extent.highWater` deliberately samples only the
outcome and the chunks, so deriving a receive bound must add this frame. -/
def requiredFrameBytes (o : Outcome) (extent : Extent) : Nat :=
  max extent.highWater.outputFrameBytes
    (completeFrame o extent.bytes extent.highWater).utf8ByteSize

theorem requiredFrameBytes_covers (o : Outcome) (extent : Extent) :
    extent.highWater.outputFrameBytes ≤ requiredFrameBytes o extent ∧
      (completeFrame o extent.bytes extent.highWater).utf8ByteSize ≤ requiredFrameBytes o extent :=
  ⟨Nat.le_max_left .., Nat.le_max_right ..⟩

private theorem finish_tracks (o : Outcome) (prior : Extent) :
    let line := completeFrame o prior.bytes prior.highWater
    let final := trackComplete prior line.utf8ByteSize
    final.bytes = prior.bytes ∧ final.frames = prior.frames + 1 ∧
      final.wireBytes = prior.wireBytes + line.utf8ByteSize ∧
      final.highWater = prior.highWater := by
  simp [trackComplete]

/-- Exact world-threaded boundary of the live writer. The completion
encoding depends only on the already accounted prefix. There is no terminal
sink call in either failing arm; a terminal sink failure itself propagates
rather than inventing a second terminal or changing the report. -/
private theorem emit_effects (sink : String → IO Unit) (o : Outcome)
    (inputFrameBytes : Nat) (body : Document) (limit : {n : Nat // 0 < n ∧ n ≤ payloadBytes})
    (s : World) :
    emit sink o inputFrameBytes body limit s =
      match IO.mkRef ({highWater := {inputFrameBytes}} : Extent) s with
      | .mk r t =>
        match send sink r (outcomeFrame o) t with
        | .ok _ u =>
          match writeBody (writePayload sink o r) body limit.val limit.property.1 u with
          | .ok _ v =>
            match (r.get : IO Extent) v with
            | .ok extent w =>
              let line := completeFrame o extent.bytes extent.highWater
              match sink line w with
              | .ok _ x => .ok (trackComplete extent line.utf8ByteSize) x
              | .error e x => .error e x
            | .error e w => .error e w
          | .error e v => .error e v
        | .error e u => .error e u := by
  change (match IO.mkRef ({highWater := {inputFrameBytes}} : Extent) s with
    | .mk r t => (send sink r (outcomeFrame o) >>= fun _ =>
        writeBody (writePayload sink o r) body limit.val limit.property.1 >>= fun _ =>
          finish sink o r) t) = _
  cases IO.mkRef ({highWater := {inputFrameBytes}} : Extent) s
  simp only [bindIO_apply, finish, pureIO_apply]
  split <;> rename_i h <;> simp only [h]
  split <;> rename_i h <;> simp only [h]
  split <;> rename_i h <;> simp only [h]
  split <;> rename_i h <;> simp only [h]

/-- The actual emitter cannot return a successful extent without an
acknowledged terminal frame carrying precisely its byte extent and sampled
high-water counters. The terminal must follow the body and its final drain
by `emit_effects`; that frame does not contribute to its own sample. -/
theorem emit_completed (sink : String → IO Unit) (o : Outcome) (inputFrameBytes : Nat)
    (body : Document) (limit : {n : Nat // 0 < n ∧ n ≤ payloadBytes})
    {s t : World} {extent : Extent}
    (returned : emit sink o inputFrameBytes body limit s = .ok extent t) :
    ∃ last, sink (completeFrame o extent.bytes extent.highWater) last = .ok () t := by
  rw [emit_effects] at returned
  split at returned
  next r start _ =>
    split at returned
    next _ afterOutcome _ =>
      split at returned
      next _ afterBody _ =>
        split at returned
        next prior last _ =>
          dsimp only at returned
          split at returned
          next ack stop sent =>
            cases returned
            cases ack
            exact ⟨last,sent⟩
          next => contradiction
        next => contradiction
      next => contradiction
    next => contradiction

/-- An outcome-frame refusal never runs the document, so not even its first
fragment is serialized. The worker's separate installed result is not an
argument or return value of `emit`. -/
theorem emit_outcome_error (sink : String → IO Unit) (o : Outcome)
    (inputFrameBytes : Nat) (body : Document) (limit : {n : Nat // 0 < n ∧ n ≤ payloadBytes})
    {s t u : World} {r : IO.Ref Extent} {error : IO.Error}
    (buffer : IO.mkRef ({highWater := {inputFrameBytes}} : Extent) s = .mk r t)
    (unavailable : sink (outcomeFrame o) t = .error error u) :
    emit sink o inputFrameBytes body limit s = .error error u := by
  rw [emit_effects, buffer]
  simp only [send, bindIO_apply, unavailable]

/-- A body failure (including a refused chunk or a truncated spool) stops
the actual `emit` before the terminal call, even if the outcome frame for
an already published controller was acknowledged. -/
private theorem emit_body_error (sink : String → IO Unit) (o : Outcome)
    (inputFrameBytes : Nat) (body : Document) (limit : {n : Nat // 0 < n ∧ n ≤ payloadBytes})
    {s t u v : World} {r : IO.Ref Extent} {error : IO.Error}
    (buffer : IO.mkRef ({highWater := {inputFrameBytes}} : Extent) s = .mk r t)
    (begun : send sink r (outcomeFrame o) t = .ok () u)
    (incomplete : writeBody (writePayload sink o r) body limit.val limit.property.1 u = .error error v) :
    emit sink o inputFrameBytes body limit s = .error error v := by
  simp only [emit_effects, buffer, begun, incomplete]

/-- The output sink's availability is needed on the actual LF-terminated
terminal line, after reading the accumulated successful frame counters. -/
private theorem finish_success (sink : String → IO Unit) (o : Outcome)
    {r : IO.Ref Extent} {prior : Extent} {s t u : World}
    (counter : (r.get : IO Extent) s = .ok prior t)
    (available : sink (completeFrame o prior.bytes prior.highWater) t = .ok () u) :
    finish sink o r s =
      .ok (trackComplete prior (completeFrame o prior.bytes prior.highWater).utf8ByteSize) u := by
  simp only [finish, bindIO_apply, counter, available]
  rfl

/-- Report delivery on a real output stream does not retry the operation.
When the exact emitter fails, the exception names that invocation, owner
and committed bit rather than turning a transport error into a rejection. -/
theorem deliver_error (o : Outcome) (inputFrameBytes : Nat) (body : Document)
    {s t u : World} {stdout : IO.FS.Stream} {error : IO.Error}
    (stream : IO.getStdout s = .mk stdout t)
    (incomplete : (emit (fun line => do stdout.putStr line; stdout.flush) o inputFrameBytes body : IO Extent) t =
      .error error u) :
    deliver o inputFrameBytes body s = .error (IO.userError
      s!"NU8 report incomplete: invocation={o.invocation} owner={o.owner} committed={o.committed}; do not resubmit blindly: {error}") u := by
  let incompleteError (e : IO.Error) := IO.userError
    s!"NU8 report incomplete: invocation={o.invocation} owner={o.owner} committed={o.committed}; do not resubmit blindly: {e}"
  let run (out : IO.FS.Stream) : IO Extent :=
    emit (fun line => do out.putStr line; out.flush) o inputFrameBytes body
  change (match IO.getStdout s with
    | .mk out w => (try discard (run out) catch e => throw (incompleteError e) : IO Unit) w) = _
  rw [stream]
  change (tryCatch (discard (run stdout)) (fun e => throw (incompleteError e)) : IO Unit) t = _
  have actual : run stdout t = .error error u := incomplete
  rw [catchIO_apply, discardIO_apply, actual]
  rfl

/-- Before sending any report bytes, the command, including publication,
has been executed exactly once. On a successful delivery the worker keeps
that same value, rather than a state or response supplied by the sink. -/
theorem publishThenReport_ok {publish : IO α} {report : α → IO Unit}
    {s t u : World} {selected : α}
    (published : publish s = .ok selected t) (delivered : report selected t = .ok () u) :
    publishThenReport publish report s = .ok selected u := by
  simp only [publishThenReport, bindIO_apply, published, delivered]
  rfl

/-- An output error is propagated from the already selected state. There is
no fallback publication/rollback action and no dispatch of a new command. -/
theorem publishThenReport_output_error {publish : IO α} {report : α → IO Unit}
    {s t u : World} {selected : α} {error : IO.Error}
    (published : publish s = .ok selected t) (incomplete : report selected t = .error error u) :
    publishThenReport publish report s = .error error u := by
  simp only [publishThenReport, bindIO_apply, published, incomplete]

/-- A failed pre-publication operation cannot begin this invocation's
report. In particular it cannot write a terminal completion. -/
theorem publishThenReport_operation_error {publish : IO α} (report : α → IO Unit)
    {s t : World} {error : IO.Error} (failed : publish s = .error error t) :
    publishThenReport publish report s = .error error t := by
  simp only [publishThenReport, bindIO_apply, failed]

end Zcash.Runtime.NU8ReportRefinement
