module

public import Init.Data.ByteArray.Lemmas
public import Init.System.ST
import all Init.System.ST
import Init.Omega

@[expose] public section
namespace Zcash.Runtime.NU8ReportProducer

/-- The arithmetic and slice used by the live frame writer. The offset is
relative to this source fragment, not to the report. -/
@[inline] def fill (limit : Nat) (fragment : ByteArray) (offset : Nat)
    (pending : ByteArray) : Nat × ByteArray :=
  let stop := min fragment.size (offset + limit - pending.size)
  (stop, pending ++ fragment.extract offset stop)

theorem fill_spec {limit offset : Nat} {fragment pending : ByteArray}
    (offsetIn : offset < fragment.size) (room : pending.size < limit) :
    let next := fill limit fragment offset pending
    offset < next.1 ∧ next.1 ≤ fragment.size ∧ next.2.size ≤ limit ∧
      (next.2.size < limit → next.1 = fragment.size) ∧
      pending ++ fragment.extract offset fragment.size =
        next.2 ++ fragment.extract next.1 fragment.size := by
  dsimp only [fill]
  let stop := min fragment.size (offset + limit - pending.size)
  change offset < stop ∧ stop ≤ fragment.size ∧
    (pending ++ fragment.extract offset stop).size ≤ limit ∧
    ((pending ++ fragment.extract offset stop).size < limit → stop = fragment.size) ∧ _
  have advancing : offset < stop := by dsimp [stop]; omega
  have within : stop ≤ fragment.size := Nat.min_le_left ..
  refine ⟨advancing, within, ?_, ?_, ?_⟩
  · simp only [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left within]
    dsimp [stop]
    omega
  · simp only [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left within]
    dsimp [stop]
    omega
  · rw [ByteArray.append_assoc,
      ← ByteArray.extract_eq_extract_append_extract stop (Nat.le_of_lt advancing) within]

/-- The production consumer of an arbitrary fragment. A following slice is
not formed or sent until the current callback returns. The short payload is
returned to the caller for the next fragment; only the terminal drain sends
it without filling it. -/
def writeFragment {m : Type → Type} [Monad m] (limit : Nat) (positive : 0 < limit)
    (send : ByteArray → m Unit) (fragment : ByteArray) (offset : Nat)
    (pending : {p : ByteArray // p.size < limit}) : m {p : ByteArray // p.size < limit} :=
  if offsetIn : offset < fragment.size then
    let next := fill limit fragment offset pending.val
    if room : next.2.size < limit then
      pure ⟨next.2, room⟩
    else do
      send next.2
      writeFragment limit positive send fragment next.1 ⟨ByteArray.empty, by simpa⟩
  else
    pure pending
termination_by fragment.size - offset
decreasing_by
  have advancing := (fill_spec offsetIn pending.property).1
  have within := (fill_spec offsetIn pending.property).2.1
  omega

private theorem extract_end {fragment : ByteArray} {offset : Nat} (h : fragment.size ≤ offset) :
    fragment.extract offset fragment.size = ByteArray.empty :=
  ByteArray.extract_eq_empty_iff.mpr (by simpa)

/-- Constructive adequacy for the actual fragment consumer, specialized by
`σ := IO.RealWorld` and `ε := IO.Error` at the worker. The premise concerns
only the reached sink callback on a full payload. It does not assume the
fragment completes, a terminal receipt, or any worker return. The predicate
can keep the start-of-report owner and snapshot fixed and record only the
fully accepted bytes; a failed write must not add a *logical* frame. -/
theorem writeFragment_success_bounded {ε σ : Type} {limit ceiling : Nat} (positive : 0 < limit)
    (send : ByteArray → EST ε σ Unit) (accepted : ST.Internal.Void σ → ByteArray → Prop)
    (available : ∀ s prior payload, accepted s prior → payload.size = limit →
      (prior ++ payload).size ≤ ceiling → ∃ t, send payload s = .ok () t ∧ accepted t (prior ++ payload))
    (fragment : ByteArray) (offset : Nat) (pending : {p : ByteArray // p.size < limit})
    (s : ST.Internal.Void σ) (prior : ByteArray) (initial : accepted s prior)
    (extent : prior.size + (pending.val ++ fragment.extract offset fragment.size).size ≤ ceiling) :
    ∃ tail t flushed,
      writeFragment limit positive send fragment offset pending s = .ok tail t ∧
      accepted t (prior ++ flushed) ∧
      flushed ++ tail.val = pending.val ++ fragment.extract offset fragment.size := by
  rw [writeFragment]
  split
  next inBounds =>
    let next := fill limit fragment offset pending.val
    obtain ⟨advance, within, bounded, exhausted, exactBytes⟩ := fill_spec inBounds pending.property
    change _ = next.2 ++ fragment.extract next.1 fragment.size at exactBytes
    dsimp only
    split
    next room =>
      have atEnd : next.1 = fragment.size := exhausted room
      refine ⟨⟨next.2, room⟩, s, ByteArray.empty, rfl, by simpa, ?_⟩
      simpa [atEnd] using exactBytes.symm
    next full =>
      have size : next.2.size = limit := Nat.le_antisymm bounded (Nat.le_of_not_gt full)
      have total := congrArg ByteArray.size exactBytes
      simp only [ByteArray.size_append] at total extent
      have covered : (prior ++ next.2).size ≤ ceiling := by
        simp only [ByteArray.size_append]
        omega
      obtain ⟨t, sent, advanced⟩ := available s prior next.2 initial size covered
      obtain ⟨tail, u, flushed, ran, acceptedBytes, suffix⟩ :=
        writeFragment_success_bounded positive send accepted available fragment next.1
          ⟨ByteArray.empty, by simpa⟩ t (prior ++ next.2) advanced (by
            simp only [ByteArray.empty_append, ByteArray.size_append]
            omega)
      refine ⟨tail, u, next.2 ++ flushed, ?_, ?_, ?_⟩
      · simp only [Bind.bind, EST.bind]
        dsimp only [next] at sent ran
        rw [sent]
        exact ran
      · simpa only [ByteArray.append_assoc] using acceptedBytes
      · rw [ByteArray.append_assoc, suffix, ByteArray.empty_append, ← exactBytes]
  next outOfBounds =>
    exact ⟨pending, s, ByteArray.empty, rfl, by simpa,
      by simp [extract_end (Nat.le_of_not_gt outOfBounds)]⟩
termination_by fragment.size - offset
decreasing_by omega

theorem writeFragment_success {ε σ : Type} {limit : Nat} (positive : 0 < limit)
    (send : ByteArray → EST ε σ Unit) (accepted : ST.Internal.Void σ → ByteArray → Prop)
    (available : ∀ s prior payload, accepted s prior → payload.size = limit →
      ∃ t, send payload s = .ok () t ∧ accepted t (prior ++ payload))
    (fragment : ByteArray) (offset : Nat) (pending : {p : ByteArray // p.size < limit})
    (s : ST.Internal.Void σ) (prior : ByteArray) (initial : accepted s prior) :
    ∃ tail t flushed,
      writeFragment limit positive send fragment offset pending s = .ok tail t ∧
      accepted t (prior ++ flushed) ∧
      flushed ++ tail.val = pending.val ++ fragment.extract offset fragment.size :=
  writeFragment_success_bounded positive send accepted
    (fun s prior payload havePrefix full _ => available s prior payload havePrefix full)
    fragment offset pending s prior initial (Nat.le_refl _)

/-- Even when the sink refuses a frame there are no later callbacks. Its
accepted bytes are an ordered prefix of this same fragment, with any earlier
pending bytes in front. Here `observes` counts complete *successful* writes;
physical bytes of a torn record are not counted as complete frames. -/
theorem writeFragment_failure {ε σ : Type} {limit : Nat} (positive : 0 < limit)
    (send : ByteArray → EST ε σ Unit) (observes : ST.Internal.Void σ → ByteArray → Prop)
    (writes : ∀ s prior payload, observes s prior → payload.size = limit →
      match send payload s with
      | .ok _ t => observes t (prior ++ payload)
      | .error _ t => observes t prior)
    (fragment : ByteArray) (offset : Nat) (pending : {p : ByteArray // p.size < limit})
    (s : ST.Internal.Void σ) (prior : ByteArray) (initial : observes s prior)
    (e : ε) (t : ST.Internal.Void σ)
    (failed : writeFragment limit positive send fragment offset pending s = .error e t) :
    ∃ flushed unread, observes t (prior ++ flushed) ∧
      flushed ++ unread = pending.val ++ fragment.extract offset fragment.size := by
  rw [writeFragment] at failed
  split at failed
  next inBounds =>
    let next := fill limit fragment offset pending.val
    obtain ⟨advance, within, bounded, _, exactBytes⟩ := fill_spec inBounds pending.property
    change _ = next.2 ++ fragment.extract next.1 fragment.size at exactBytes
    dsimp only at failed
    split at failed
    next =>
      change EST.Out.ok _ _ = _ at failed
      contradiction
    next full =>
      have size : next.2.size = limit := Nat.le_antisymm bounded (Nat.le_of_not_gt full)
      have recorded := writes s prior next.2 initial size
      simp only [Bind.bind, EST.bind] at failed
      dsimp only [next] at recorded
      cases step : send (fill limit fragment offset pending.val).2 s with
      | error err w =>
        rw [step] at recorded failed
        cases failed
        exact ⟨ByteArray.empty, pending.val ++ fragment.extract offset fragment.size,
          by simpa using recorded, by simp⟩
      | ok _ w =>
        rw [step] at recorded failed
        obtain ⟨flushed, unread, acceptedBytes, suffix⟩ :=
          writeFragment_failure positive send observes writes fragment next.1
            ⟨ByteArray.empty, by simpa⟩ w (prior ++ next.2) recorded e t failed
        refine ⟨next.2 ++ flushed, unread, ?_, ?_⟩
        · simpa only [ByteArray.append_assoc] using acceptedBytes
        · rw [ByteArray.append_assoc, suffix, ByteArray.empty_append, ← exactBytes]
  next =>
    change EST.Out.ok _ _ = _ at failed
    contradiction
termination_by fragment.size - offset
decreasing_by omega

/-- Replay exactly the frozen spool extent. At most one page is live inside
this consumer. A surprising empty read is a failure, never an end-of-report
marker and never a request to read any physical suffix. -/
def readPrefix {m : Type → Type} [Monad m] (read : Nat → m ByteArray) (eof : m Unit)
    (write : ByteArray → m Unit) (cap remaining : Nat) : m Unit :=
  if remaining = 0 then pure () else do
    let page ← read (min remaining cap)
    if page.size = 0 then eof else
      write page >>= fun _ => readPrefix read eof write cap (remaining - page.size)
termination_by remaining
decreasing_by omega

/-- Adequacy of the actual spool replay loop. `cursor` records only the
promised unread prefix and the bytes already sent. The physical file may
also contain newer rows or a torn append past that prefix. Only bounded
reads of the demanded count and writes of those reached pages are needed. -/
theorem readPrefix_success {ε σ : Type} (read : Nat → EST ε σ ByteArray)
    (eof : EST ε σ Unit) (write : ByteArray → EST ε σ Unit)
    (cap : Nat) (positive : 0 < cap)
    (cursor : ST.Internal.Void σ → ByteArray → ByteArray → Prop)
    (readable : ∀ s sent unread n, cursor s sent unread → 0 < n → n ≤ unread.size →
      ∃ page rest t, read n s = .ok page t ∧
        0 < page.size ∧ page.size ≤ n ∧ page ++ rest = unread ∧ cursor t sent rest)
    (writable : ∀ s sent unread page, cursor s sent unread → 0 < page.size → page.size ≤ cap →
      ∃ t, write page s = .ok () t ∧ cursor t (sent ++ page) unread)
    (s : ST.Internal.Void σ) (sent unread : ByteArray) (initial : cursor s sent unread) :
    ∃ t, readPrefix read eof write cap unread.size s = .ok () t ∧
      cursor t (sent ++ unread) ByteArray.empty := by
  rw [readPrefix]
  split
  next empty =>
    have erasure := ByteArray.size_eq_zero_iff.mp empty
    subst unread
    exact ⟨s, rfl, by simpa using initial⟩
  next nonempty =>
    let n := min unread.size cap
    have nonzero : 0 < n := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero nonempty, positive⟩
    obtain ⟨page, rest, t, readNow, pagePos, fits, exactBytes, remaining⟩ :=
      readable s sent unread n initial nonzero (Nat.min_le_left ..)
    obtain ⟨u, wrote, continued⟩ :=
      writable t sent rest page remaining pagePos (Nat.le_trans fits (Nat.min_le_right ..))
    have extent := congrArg ByteArray.size exactBytes
    simp only [ByteArray.size_append] at extent
    obtain ⟨v, finish, observed⟩ :=
      readPrefix_success read eof write cap positive cursor readable writable
        u (sent ++ page) rest continued
    refine ⟨v, ?_, ?_⟩
    · simp only [Bind.bind, EST.bind]
      dsimp only [n] at readNow
      rw [readNow]
      simp only [ite_eq_right (Nat.ne_of_gt pagePos), EST.bind, wrote]
      rw [show unread.size - page.size = rest.size by omega, finish]
    · simpa only [ByteArray.append_assoc, exactBytes] using observed
termination_by unread.size
decreasing_by
  have sizes := congrArg ByteArray.size exactBytes
  simp only [ByteArray.size_append] at sizes
  omega

end Zcash.Runtime.NU8ReportProducer
