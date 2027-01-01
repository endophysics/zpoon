module

import Zcash.Runtime.NU8LateCharges

open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime Zcash.Runtime.NU8BatchPublication

/-- Ordinary allocation, isolation and read/write laws for the reached cell
suffice, without assuming that any future read contains owner hooks. -/
example {d : Deployment} {site : WorkerSite} {c : Configuration} {start fresh : World}
    (allocated : c.FreshLifetime d site start fresh)
    (refLaws : ∀ {α} (ref : IO.Ref α) (initial : α),
      site.Enters d .allocate (IO.mkRef initial : IO (IO.Ref α)) start →
      (IO.mkRef initial : IO (IO.Ref α)) start = .ok ref fresh →
      ∃ value : World → α, value fresh = initial ∧
        (∀ {kind β} {x : IO β} {s}, AwayFromLifetime d site kind x → site.Enters d kind x s →
          value (workerExit (x s)) = value s) ∧
        (∀ {s}, site.Enters d (.load c) (ref.get : IO α) s → match (ref.get : IO α) s with
          | .ok seen t => seen = value s ∧ value t = value s
          | .error _ t => value t = value s) ∧
        (∀ {p} (token : NU8BatchOwner.Token p) written {s},
          site.Enters d (.install c token) (ref.set written : IO Unit) s →
          match (ref.set written : IO Unit) s with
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
    have law := write token payload reached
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

/-- A typed Sapling allocation refusal needs only the three actual passive
history steps. Even a failing wire for the same deployment in another world
does not impose a wire-return obligation on this visit. -/
example {d : Deployment} {session : Nat} {logs : IO.Ref (Array Json)} {q : Scope}
    {start opened refusedAt finish other otherDone : World}
    (enabled : NU8BatchOwner.mode d.handle start = .ok (some mode) opened)
    (compatible : (d.providers.localRedJubjub && d.providers.localSapling.isSome) = false)
    (refused : d.providers.sapling.allocateJob opened = .ok (.error reason) refusedAt)
    (closed : workerClose d refusedAt = .ok () finish)
    (modeHistory : PassiveAt d (NU8BatchOwner.mode d.handle) start)
    (roundHistory : PassiveAt d d.providers.sapling.allocateJob opened)
    (closeHistory : PassiveAt d (workerClose d) refusedAt)
    (token : NU8BatchOwner.Token plan) (limits log config)
    (failedElsewhere : NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) (config.saplingGate d.providers plan) other = .error fault otherDone) :
    ∃ frame : FailureFrame d session logs q start,
      reachedWorkerWire frame = [] ∧ (d.lock.state start).Charges (d.lock.state finish) [] ∧
        ¬ (WorkerSite.mk session logs q start).Enters d (.wire token limits log config)
          (NU8BatchWire.run d.handle token limits d.providers.shielded log
            (workerFull d config) (workerResidual d config) (config.saplingGate d.providers plan)) other := by
  let site : WorkerSite := ⟨session, logs, q, start⟩
  have ops := WorkerSite.sapling_refusal_operations (s := site) enabled compatible refused
  have law : ∀ op ∈ site.operations d, op.kind = .passive ∧ PassiveAt d op.action op.start := by
    intro op seen
    rw [ops] at seen
    rcases List.mem_cons.mp seen with rfl | seen
    · exact ⟨rfl, modeHistory⟩
    rcases List.mem_cons.mp seen with rfl | seen
    · exact ⟨rfl, roundHistory⟩
    cases List.mem_singleton.mp seen
    exact ⟨rfl, closeHistory⟩
  let frame : FailureFrame d session logs q start := ScopedFailureFrame.ofPassiveOperations law
  have timeline := worker_wire_timeline frame (WorkerSite.sapling_refusal_return (s := site) enabled compatible refused closed)
  have noCalls : reachedWorkerWire frame = [] := by
    cases calls : reachedWorkerWire frame with
    | nil => rfl
    | cons call rest =>
      have seen : call ∈ reachedWorkerWire frame := by rw [calls]; exact .head _
      have reached := timeline.entered seen
      exact (WorkerOperationKind.noConfusion (show call.operationKind = .passive from (law _ reached).1))
  obtain ⟨cs, trace, charges⟩ := timeline.charges frame
  have zero {calls : List (FailedWireCall d)} {cs} (trace : CommandCharges d calls cs)
      (empty : calls = []) : cs = [] := by
    cases trace with
    | nil => rfl
    | wire => simp at empty
  refine ⟨frame, noCalls, zero trace noCalls ▸ charges, ?_⟩
  intro demands
  obtain ⟨_, _, ran⟩ := frame.wireReturns token limits log config demands
  rw [failedElsewhere] at ran
  cases ran

/-- A streamed sink's IO failure does not erase the worker's reached
reservations or renumber their entries in the original closed session. -/
example {d : Deployment} {session : OwnedSession cap} {path : session.Coordinates}
    {site : WorkerSite action (some emit)} {fault : IO.Error} {finish : World}
    (closed : Closed d path) (frame : ScopedFailureFrame d site)
    (failed : recordedAttempt d.providers site.session site.logs emit action site.scope site.start =
      .error fault finish)
    (later : (d.lock.state finish).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedRecordedWorkerWire frame) cs ∧
      (d.lock.state site.start).Charges (d.lock.state finish) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  have rest : (d.lock.state (workerExit (recordedAttempt d.providers site.session site.logs emit
      action site.scope site.start))).Continues (d.lock.state d.last) := by
    simpa only [failed,workerExit] using later
  simpa only [failed,workerExit] using closed.recorded_worker_charges frame rest

/-- Failing original member of a singleton partition: all draws admitted
by that actual chunk force fallback, and retirement cannot restore its credit. -/
example {live : NU8Capacity.World → Prop} {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {t : NU8BatchOwner.Token p} (io : NU8BatchOwner.LocalOperations live lock t)
    (retry : NU8BatchOwner.RetiredOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : NU8BatchOwner.Idle lock t .conditional s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (member : [m] ∈ h.groupChunks g) (invalid : m.individual = false) :
    ∃ (site : Nat) (u z : World) (cs : List NU8BatchOwner.Charge),
      NU8BatchOwner.runChecked h t g s = .ok (.error (.rejected (.actionSpend g.occurrence .ironwood site))) u ∧
      NU8BatchOwner.runChecked h t g u = .ok (.error (.stale "SpendAuth batch stale generation")) z ∧
      NU8BatchOwner.ReachedCharges h t g u [] ∧ (lock.state s).Charges (lock.state z) cs ∧
      NU8BatchOwner.ConditionalRows (lock.state z).trace (lock.state s).owner.issued.size
        (h.groupChunks g) (some site) := by
  obtain ⟨site,u,z,cs,refusal,stale,_,zero,paid,_,_,_,rows⟩ :=
    io.fallback_then_stale retry session opened hs room quota admitted
      ⟨_,member,NU8BatchOwner.singleton_forcesFallback invalid⟩
  exact ⟨site,u,z,cs,refusal,stale,zero,paid,rows⟩

#print axioms NU8BatchOwner.LocalOperations.fallback_then_stale
#print axioms NU8BatchWire.BeforeLocal.run_refuses
#print axioms Closed.checked_wire_debits

#print axioms NU8BatchOwner.LockModel.run_underfunded_audit
#print axioms worker_wire_timeline
#print axioms Closed.worker_failure_charges
#print axioms Closed.recorded_worker_charges
