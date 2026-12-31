import Zcash.Runtime.NU8CapacityMoney

namespace NU8CapacityConsumer
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8ResourceTransport

/-- The consumer can negotiate the exact modeled vector. It does not have
to obtain an accepted block first, supply a preflight result, or assume that
an arbitrary fixed transport/retention limit happens to be sufficient. -/
theorem exact_edge {m s generation raw source b live world}
    (domain : SupportedSource m s generation raw source)
    (allowed : SourceAllowed m s generation raw source b.build) (start : live world) :
    ∃ trees mmr jobs records projected, SourceHistory.Canonical m s generation raw source trees mmr ∧
      Obligations m (scope s generation raw) (source.fill trees mmr) jobs b.build records ∧
      (MixedShielded.jobs jobs).mapM (project jobs.prepared) = .ok projected ∧
      ∀ input report,
        (∀ row pool, MixedShielded.Job.old row pool ∈ MixedShielded.jobs jobs →
          Transport.OldWireWindow row raw.raw.size pool) →
        Services live m b (scope s generation raw) (source.fill trees mmr) →
        (∀ candidate, Demanded (scope s generation raw) (source.fill trees mmr) candidate →
          Delivered (Transport.capacity (need m s generation raw source (Transport.wire input report projected records)))
            jobs records → Service live (b.collect candidate jobs) (.ok records)) →
        At (validateM b (scope s generation raw)) world (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (source.fill trees mmr).after s ∧
            Source m (scope s generation raw) out.after) := by
  obtain ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,run⟩ := streamed_complete domain allowed start
  refine ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,?_⟩
  intro input report physical providers collect
  exact run input report _ (Transport.OldCoordinates.of_windows physical) (Covers.refl _) providers collect

/-- The production modern selector can take the exact modeled vector for a
V7-only plan. Its callback and deadline confirmation are part of the actual
invocation, and no ABI bound on the V7 request rows is supplied by the caller. -/
theorem exact_recorded_modern {m s g raw i live p action session old attempts memo budget supervisor atWorld}
    (domain : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i p.scripts.pq.identity)
    (attemptRoom : g < budget) (ready : p.sapling.supervision = some supervisor)
    (compatible : (p.localRedJubjub && p.localSapling.isSome) = false) (individualOnly : p.redpallas = none)
    (profile : Zcash.Runtime.NU8AttemptCapacity.Profile p (scope s g raw))
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects p live)
    (individual : Zcash.Runtime.NU8AttemptCapacity.Individual p live)
    (confirm : Zcash.Runtime.NU8AttemptCapacity.Live live supervisor.confirm)
    (start : live atWorld) :
    ∃ trees mmr jobs records rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity records ∧
      (MixedShielded.jobs jobs).mapM (project jobs.prepared) = .ok rows ∧
      ∀ input report selectedRows parallel,
      (∀ r pool, MixedShielded.Job.old r pool ∉ MixedShielded.jobs jobs) →
      (Covers (workerNeed m s g raw i (Transport.wire input report rows records) jobs parallel selectedRows)
        (attemptSpool selectedRows) → ∀ row, Service live (attempts.record row) true) →
      (∀ (a : Zcash.Runtime.NU8AttemptCapacity.Setup) obs, a.job = effects.round →
        Services live m (a.backend p action session obs) (scope s g raw) (i.fill trees mmr)) →
      (∀ a c, Demanded (scope s g raw) (i.fill trees mmr) c →
        Delivered (Transport.capacity (workerNeed m s g raw i (Transport.wire input report rows records)
          jobs parallel selectedRows)) jobs records →
        Nonempty (Zcash.Runtime.NU8AttemptCapacity.Delivery live a p action session c jobs records)) →
      At ((Zcash.Runtime.NU8Capacity.Selection.recordedValidators old p action attempts id (fun _ => none)
        memo budget).modern session (scope s g raw)) atWorld
        (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧
          Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,run⟩ :=
    Zcash.Runtime.NU8Capacity.Selection.reached_source (session := session) (old := old)
      (action := action) (attempts := attempts) (memo := memo) domain allowed attemptRoom ready compatible
      individualOnly profile effects individual confirm start
  refine ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,?_⟩
  intro input report selectedRows parallel modern spool services delivered
  exact run input report selectedRows parallel _ (Transport.OldCoordinates.of_modern modern)
    (Covers.refl _) spool services delivered

/-- The selected native batch returns one response per original owner slot
and its whole inventory fits the source-derived byte reserve. -/
theorem exact_batch_packets {plan limits native trace s t packets}
    {requests : List (Zcash.Runtime.NU8BatchWire.Request plan)}
    (ran : Zcash.Runtime.NU8BatchWire.collectNative limits native requests trace s = .ok (.ok packets) t) :
    packets.length = requests.length ∧
      Zcash.Runtime.NU8MixedShieldedWire.retainedExtent packets ≤
        Zcash.Runtime.NU8BatchWire.nativeReplyCapacity requests :=
  BatchSchedule.native_retained ran (Covers.refl _)

/-- Report interruption is independent of the selected state. The same
exact installed result remains the witness when the consumer loses output. -/
theorem interrupted_output {publish : IO α} {report : α → IO Unit} {world : World}
    {installed : α → World → Prop}
    (ran : At publish world installed)
    (closed : ∀ a t, installed a t → ∃ error u, report a t = .error error u) :
    ∃ a t e u, publish world = .ok a t ∧ installed a t ∧
      Zcash.Runtime.NU8Report.publishThenReport publish report world = .error e u :=
  report_stopped ran closed

open Zcash.Experimental.NU8.Selection Monetary

/-- A failed speculative suffix can have reached several private installs.
The returned generation advances through the failed check, but monetary
readback uses exactly the incumbent's selected opening spine. -/
theorem failed_replacement_keeps_money {m p book key tip base s t stop} {v : Validators IO}
    {boundary : Boundary m p}
    (winner : nominate book = .ok tip) (ticketOwner : key = ticket book tip)
    (cut : rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base)
    (stopped : Stopped Controller.generation (checkM v) (@install)
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) 0 s t stop)
    (reason : stop.reason = .modern (.operational "partial response"))
    (incumbent : SelectedSpine boundary book.current.session book.current.active) :
    At (publishM v book key) s (fun result _ =>
      Nonempty (SelectedSpine boundary book.current.session result.book.current.active)) := by
  have reached := Zcash.Runtime.NU8Capacity.Selection.publish_stopped winner ticketOwner cut stopped
  have blocked : classify stop.reason ≠ .published := by
    rw [reason]
    exact (by decide : Zcash.Chain.Historical.Selection.Status.blocked ≠ .published)
  exact refused_money (v := v) (book := book) (key := key) ⟨_,t,reached,blocked⟩ incumbent

end NU8CapacityConsumer
