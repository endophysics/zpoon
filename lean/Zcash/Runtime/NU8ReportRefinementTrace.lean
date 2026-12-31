module

public import Zcash.Runtime.NU8ReportRefinement
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.NU8ReportRefinement
import all Init.System.IO
import all Init.System.ST

@[expose] public section
namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report NU8ReportProducer

abbrev PendingPayload (limit : Nat) := {p : ByteArray // p.size < limit}

/-- The callback handed to the live report document (see `body_callback`). -/
def forwardFragment {limit : Nat} (positive : 0 < limit)
    (pending : IO.Ref (PendingPayload limit)) (send : ByteArray → IO Unit) (fragment : ByteArray) : IO Unit := do
  let tail ← writeFragment limit positive send fragment 0 (← pending.get)
  pending.set tail

/-- The final short-payload drain used after traversing the report document. -/
def flushTail {limit : Nat} (pending : IO.Ref (PendingPayload limit))
    (send : ByteArray → IO Unit) : IO Unit := do
  let tail ← pending.get
  unless tail.val.isEmpty do send tail.val

private theorem body_callback (doc : Document) (send : ByteArray → IO Unit) (limit : Nat)
    (positive : 0 < limit) :
    writeBody send doc limit positive = (do
      let pending ← IO.mkRef (⟨ByteArray.empty, positive⟩ : PendingPayload limit)
      doc (forwardFragment positive pending send)
      flushTail pending send) := rfl

/-- The only assumptions needed by the forwarded callback: the actual
pending-buffer ref reads and writes its value, and the sink accepts reached
full payloads in sequence without changing that private ref. `observe` can
include a single immutable report owner and snapshot. -/
structure FragmentService {limit : Nat} (pending : IO.Ref (PendingPayload limit))
    (send : ByteArray → IO Unit) (observe : World → PendingPayload limit → ByteArray → Prop) : Prop where
  get : ∀ s before sent, observe s before sent →
    ∃ t, (pending.get : IO (PendingPayload limit)) s = .ok before t ∧ observe t before sent
  put : ∀ s before after sent, observe s before sent →
    ∃ t, (pending.set after : IO Unit) s = .ok () t ∧ observe t after sent
  chunk : ∀ s before sent payload, observe s before sent → payload.size = limit →
    ∃ t, send payload s = .ok () t ∧ observe t before (sent ++ payload)

/-- An adequate callback writes a full prefix, leaves only a bounded tail,
and does not change one byte or reorder slices of the supplied fragment. -/
theorem forwardFragment_ok {limit : Nat} (positive : 0 < limit)
    {pending : IO.Ref (PendingPayload limit)} {send : ByteArray → IO Unit}
    {observe : World → PendingPayload limit → ByteArray → Prop}
    (service : FragmentService pending send observe) (fragment : ByteArray)
    {s : World} {before : PendingPayload limit} {prior : ByteArray} (start : observe s before prior) :
    ∃ tail t flushed, forwardFragment positive pending send fragment s = .ok () t ∧
      observe t tail (prior ++ flushed) ∧ flushed ++ tail.val = before.val ++ fragment := by
  obtain ⟨reading, read, readView⟩ := service.get s before prior start
  obtain ⟨tail, middle, flushed, wrote, view, conserved⟩ := writeFragment_success
    positive send (fun w bytes => observe w before bytes)
    (fun w already payload atOwner full => service.chunk w before already payload atOwner full)
    fragment 0 before reading prior readView
  obtain ⟨t, saved, savedView⟩ := service.put middle before tail (prior ++ flushed) view
  refine ⟨tail, t, flushed, ?_, savedView, by simpa using conserved⟩
  have wroteIO : writeFragment (m := IO) limit positive send fragment 0 before reading =
      .ok tail middle := wrote
  simp only [forwardFragment, bindIO_apply, read, wroteIO, saved]

/-- Whole byte order is a statement about the finite sequence of callbacks
actually visited by a document. It does not predict optional material or
ask the worker to retain a fragment list. This proof executes precisely the
same forwarding action per callback; regrouping its transport slices only
moves the boundary between the flushed prefix and the pending suffix. -/
theorem forwardFragments_ok {limit : Nat} (positive : 0 < limit)
    {pending : IO.Ref (PendingPayload limit)} {send : ByteArray → IO Unit}
    {observe : World → PendingPayload limit → ByteArray → Prop}
    (service : FragmentService pending send observe) (fragments : List ByteArray)
    {s : World} {before : PendingPayload limit} {prior : ByteArray} (start : observe s before prior) :
    ∃ tail t flushed,
      rowsIO (forwardFragment positive pending send) fragments s = .ok () t ∧
      observe t tail (prior ++ flushed) ∧
      flushed ++ tail.val = before.val ++ fragments.foldr (· ++ ·) ByteArray.empty := by
  induction fragments generalizing s before prior with
  | nil => exact ⟨before, s, ByteArray.empty, rfl, by simpa using start, by simp⟩
  | cons fragment rest ih =>
    obtain ⟨middle, w, first, wrote, firstView, firstBytes⟩ :=
      forwardFragment_ok positive service fragment start
    obtain ⟨tail, t, later, done, finalView, laterBytes⟩ := ih firstView
    refine ⟨tail,t,first ++ later,?_,?_,?_⟩
    · simp only [rowsIO, bindIO_apply, wrote, done]
    · simpa only [ByteArray.append_assoc] using finalView
    · rw [List.foldr_cons, ByteArray.append_assoc, laterBytes, ← ByteArray.append_assoc,
        firstBytes, ByteArray.append_assoc]

/-- The final drain reads and sends the actual short suffix, and never
submits an empty chunk. Together with `forwardFragments_ok` this accounts
for every logical byte before the separate terminal frame. -/
private theorem flushTail_ok {limit : Nat}
    {pending : IO.Ref (PendingPayload limit)} {send : ByteArray → IO Unit}
    {observe : World → PendingPayload limit → ByteArray → Prop}
    (get : ∀ s before sent, observe s before sent →
      ∃ t, (pending.get : IO (PendingPayload limit)) s = .ok before t ∧ observe t before sent)
    {s : World} {tail : PendingPayload limit} {prior : ByteArray}
    (short : ∀ w, observe w tail prior → 0 < tail.val.size →
      ∃ t, send tail.val w = .ok () t ∧ observe t tail (prior ++ tail.val))
    (start : observe s tail prior) :
    ∃ t, flushTail pending send s = .ok () t ∧ observe t tail (prior ++ tail.val) := by
  obtain ⟨afterRead, read, view⟩ := get s tail prior start
  by_cases empty : tail.val.size = 0
  · have noBytes := ByteArray.size_eq_zero_iff.mp empty
    refine ⟨afterRead, ?_, by simpa [noBytes] using view⟩
    simp [flushTail, bindIO_apply, read, ByteArray.isEmpty, noBytes, pureIO_apply]
  · obtain ⟨t, sent, done⟩ := short afterRead view (Nat.pos_of_ne_zero empty)
    have noBytes : tail.val ≠ ByteArray.empty := mt ByteArray.size_eq_zero_iff.mpr empty
    refine ⟨t, ?_, done⟩
    simp [flushTail, bindIO_apply, read, ByteArray.isEmpty, noBytes, sent]

/-- For the callback sequence reached by one document, adequate full and
short payload writes reconstruct the same complete logical byte string
under every positive transport limit. The terminal boundary itself is
separate and verified by `emit_completed`. -/
theorem forwardFragments_complete {limit : Nat} (positive : 0 < limit)
    {pending : IO.Ref (PendingPayload limit)} {send : ByteArray → IO Unit}
    {observe : World → PendingPayload limit → ByteArray → Prop}
    (service : FragmentService pending send observe)
    (short : ∀ s tail prior, observe s tail prior → 0 < tail.val.size →
      ∃ t, send tail.val s = .ok () t ∧ observe t tail (prior ++ tail.val))
    (fragments : List ByteArray)
    {s : World} {prior : ByteArray} (start : observe s ⟨ByteArray.empty, positive⟩ prior) :
    ∃ tail t, (rowsIO (forwardFragment positive pending send) fragments >>= fun _ =>
      flushTail pending send) s = .ok () t ∧
      observe t tail (prior ++ fragments.foldr (· ++ ·) ByteArray.empty) := by
  obtain ⟨tail, middle, flushed, wrote, seen, exactBytes⟩ :=
    forwardFragments_ok positive service fragments start
  obtain ⟨t, drained, observed⟩ := flushTail_ok service.get
    (fun w => short w tail (prior ++ flushed)) seen
  refine ⟨tail,t,?_,?_⟩
  · simp only [bindIO_apply, wrote, drained]
  · simpa only [ByteArray.append_assoc, exactBytes, ByteArray.empty_append] using observed

end Zcash.Runtime.NU8ReportRefinement
