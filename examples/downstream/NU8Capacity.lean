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
      ((∀ row pool, MixedShielded.Job.old row pool ∈ MixedShielded.jobs jobs →
          Transport.OldWireWindow row raw.raw.size pool) →
        Services live m b (scope s generation raw) (source.fill trees mmr) →
        (∀ candidate, Demanded (scope s generation raw) (source.fill trees mmr) candidate →
          Delivered (Transport.capacity (need m s generation raw source (Transport.edgeWire projected records)))
            jobs records → Service live (b.collect candidate jobs) (.ok records)) →
        At (validateM b (scope s generation raw)) world (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (source.fill trees mmr).after s ∧
            Source m (scope s generation raw) out.after)) := by
  obtain ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,run⟩ := streamed_complete domain allowed start
  refine ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,?_⟩
  intro physical providers collect
  exact run _ (Transport.OldCoordinates.of_windows physical) (Covers.refl _) providers collect

/-- The production modern selector can take source-derived capacities for a
V7-only plan. Its callback and deadline confirmation are part of the actual
invocation, and no ABI bound on the V7 request rows is supplied by the caller. -/
theorem exact_recorded_modern {m s g raw i live p action session old attempts memo budget supervisor atWorld}
    (domain : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i p.scripts.pq.identity)
    (attemptRoom : g < budget) (ready : p.sapling.supervision = some supervisor)
    (compatible : (p.localRedJubjub && p.localSapling.isSome) = false) (individualOnly : p.redpallas = none)
    (profile : Zcash.Runtime.NU8AttemptCapacity.Profile p (scope s g raw))
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects p live)
    (confirm : Zcash.Runtime.NU8AttemptCapacity.Live live supervisor.confirm)
    (start : live atWorld) :
    ∃ trees mmr jobs records rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity records ∧
      (MixedShielded.jobs jobs).mapM (project jobs.prepared) = .ok rows ∧
      ∀ job (host : Resources.RouteCapacity.Vector),
      (∀ r pool, MixedShielded.Job.old r pool ∉ MixedShielded.jobs jobs) →
      Zcash.Runtime.NU8Capacity.Selection.ModernRun p live atWorld job →
      Covers host (workerNeed m s g raw i p session job jobs records rows) →
      Zcash.Runtime.NU8Capacity.Selection.ModernSpool live attempts
        (Zcash.Runtime.NU8Capacity.Selection.modernPreparation old p action memo budget session (scope s g raw))
        atWorld host →
      (CoveredWorker host p m (scope s g raw) i.block session job jobs records →
        ∀ u, Zcash.Runtime.NU8Capacity.Selection.ModernStart atWorld u →
          WorkerPrimitives live p action m (scope s g raw) (i.fill trees mmr) session job u) →
      (CoveredWorker host p m (scope s g raw) i.block session job jobs records →
        ∀ u, Zcash.Runtime.NU8Capacity.Selection.ModernStart atWorld u →
          WorkerCollectors live p action (scope s g raw) (i.fill trees mmr) session job jobs records u) →
      At ((Zcash.Runtime.NU8Capacity.Selection.recordedValidators old p action attempts id (fun _ => none)
        memo budget).modern session (scope s g raw)) atWorld
        (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧
          Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,run⟩ :=
    Zcash.Runtime.NU8Capacity.Selection.reached_source (session := session) (old := old)
      (action := action) (attempts := attempts) (memo := memo) domain allowed attemptRoom ready compatible
      individualOnly profile effects confirm start
  refine ⟨trees,mmr,jobs,records,rows,canonical,obligations,projection,?_⟩
  intro job host modern allocated room spool primitives collectors
  exact run job host ⟨allocated, Transport.OldCoordinates.of_modern modern, room, spool, primitives, collectors⟩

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

open Zcash.Runtime.NU8Capacity.Selection Parallel.SpendBatch

/-- At the automatic replay limit, a publication from the last historical
predecessor needs exactly the negotiated command vector. The monetary law
uses the same selected validators, not a second run with a different key. -/
theorem covered_publication_money {m params root paid tip ss line budget full s live supervisor demand}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget full)
    (domain : SupportedBook m root paid ss.book tip) (auto : ss.capacity = none)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : e.providers.sapling.supervision = some supervisor)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (individual : e.providers.redpallas = none)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (confirm : Zcash.Runtime.NU8AttemptCapacity.Live live supervisor.confirm)
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (EdgeSupply e (ss.book.current.generation + budget) m live) tip.path
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (facts : let v := e.validators (ss.book.current.generation + budget)
             ∀ result t, publishM v ss.book (ticket ss.book tip) s = .ok result t →
               ∀ call a w, LiveBook.PublishCall v ss.book (ticket ss.book tip) s t call a w → call.Facts m paid)
    (initial : live s)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (safe : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book
        (ticket ss.book tip) s = .ok result t →
      ¬ TranscriptBad ((LiveBook.entries ss.book result).map OwnedEntry.observation)) :
    let v := e.validators (ss.book.current.generation + budget)
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (publishM v ss.book (ticket ss.book tip)) s (fun result _ =>
      ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  obtain ⟨_,committed,selected⟩ := publish_recorded_source e replay command domain (.inl auto) budgetRoom
    (Covers.refl (publicationNeed line ss.book tip demand)) ready compatible individual effects confirm sources facts initial
  have money := selected_monetary (selected.weaken fun _ _ h => h.2.1) laws current eligibleSpines safe
  exact ⟨committed,money.weaken fun _ _ h => h.1⟩

end NU8CapacityConsumer
