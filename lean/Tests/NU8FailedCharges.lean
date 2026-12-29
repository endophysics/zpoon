module

import Zcash.Runtime.NU8FailedCharges

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8BatchPublication

/-- Ordinary allocation, isolation and read/write laws for the reached cell
suffice, without assuming that any future read contains owner hooks. -/
example {d : Deployment} {site : WorkerSite} {c : Configuration} {start fresh : World}
    (allocated : c.FreshLifetime d site start fresh)
    (refLaws : ∀ {α} (ref : IO.Ref α) (initial : α),
      site.Enters d (IO.mkRef initial : IO (IO.Ref α)) start →
      (IO.mkRef initial : IO (IO.Ref α)) start = .ok ref fresh →
      ∃ value : World → α, value fresh = initial ∧
        (∀ {β} {x : IO β} {s}, AwayFromLifetime d site x → site.Enters d x s → value (workerExit (x s)) = value s) ∧
        (∀ {s}, site.Enters d (ref.get : IO α) s → match (ref.get : IO α) s with
          | .ok seen t => seen = value s ∧ value t = value s
          | .error _ t => value t = value s) ∧
        (∀ written {s}, site.Enters d (ref.set written : IO Unit) s → match (ref.set written : IO Unit) s with
          | .ok _ t => value t = written
          | .error _ t => value t = value s)) :
    Nonempty (LifetimeModel d site c fresh) := by
  obtain ⟨α, ref, initial, decode, empty, allocation, readSite, readResult, writeAction⟩ := c.lifetime_reference d
  obtain ⟨entered, freshReturn⟩ := allocation.mp allocated
  obtain ⟨snapshot, initialized, isolate, read, write⟩ := refLaws ref initial entered freshReturn
  refine ⟨⟨decode ∘ snapshot, (congrArg decode initialized).trans empty,
    fun op reached => congrArg decode (isolate op reached), ?_, ?_⟩⟩
  · intro s reached
    rw [readResult]
    have law := read (readSite.mp reached)
    cases returned : (ref.get : IO α) s <;> simp only [returned] at law ⊢
    · exact ⟨congrArg decode law.1, congrArg decode law.2⟩
    · exact congrArg decode law
  · intro p token s reached
    obtain ⟨payload, decoded, action⟩ := writeAction token
    rw [action] at reached ⊢
    have law := write payload reached
    cases returned : (ref.set payload : IO Unit) s <;> simp only [returned] at law ⊢
    · exact (congrArg decode law).trans decoded
    · exact congrArg decode law

/-- Both typed failure and success yield the reached timeline beginning at
the scope of this particular frame. -/
example {d : Deployment} {session : Nat} {logs : IO.Ref (Array Json)} {q : Scope} {s t : World}
    {result : Except Failure (Ready q)} (frame : FailureFrame d session logs q s)
    (returned : selectedAttempt d.providers session logs q s = .ok result t) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧ (d.lock.state s).Charges (d.lock.state t) cs :=
  (worker_wire_timeline frame returned).charges frame

/-- A typed refusal still embeds each reached debit into the closed session
at its original sequence; no successful Ready or publication is required. -/
example {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    {logs : IO.Ref (Array Json)} {q : Scope} {s t : World} {reason : Failure}
    (closed : Closed d path) (frame : FailureFrame d workerSession logs q s)
    (refused : selectedAttempt d.providers workerSession logs q s = .ok (.error reason) t)
    (later : (d.lock.state t).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs, reached, _, embedded⟩ := closed.worker_failure_charges frame refused later
  exact ⟨cs, reached, embedded⟩

#print axioms worker_wire_timeline
#print axioms Closed.worker_failure_charges
