import Zcash.Runtime.NU8CapacityMoney

namespace NU8CapacityConsumer
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8ResourceTransport

open Zcash.Runtime.NU8Capacity.Selection

/-- The selected individual constructors cover the source inventory at
these exact occurrences. Even a locally checked job needs no assumed
successful collector or result from a previously issued attempt. -/
theorem exact_edge {m s generation raw source build keys action} (session : Nat)
    (domain : SupportedSource m s generation raw source)
    (allowed : SourceAllowed m s generation raw source build)
    (localProofs : ∀ trees mmr jobs original,
      Admitted m (scope s generation raw) (source.fill trees mmr) jobs build original →
        Zcash.Runtime.NU8SelectedEvidence.Realization m keys action jobs) :
    ∃ trees mmr jobs original selected, SourceHistory.Canonical m s generation raw source trees mmr ∧
      Admitted m (scope s generation raw) (source.fill trees mmr) jobs build original ∧
      Zcash.Runtime.NU8SelectedEvidence.Selected m keys action session (scope s generation raw)
        (source.fill trees mmr) jobs build original selected := by
  obtain ⟨trees,mmr,jobs,original,canonical,sourceOK⟩ := domain.admitted allowed
  obtain ⟨selected,ready⟩ := (localProofs _ _ _ _ sourceOK).admitted session sourceOK
  exact ⟨trees,mmr,jobs,original,selected,canonical,sourceOK,ready⟩

/-- The actual selected V7 worker, including its owned trace references,
reached supervisor confirmation, selected native payloads and mandatory
spool. The script, bundle and recovery hypotheses are on producer inputs. -/
theorem exact_recorded_modern {m s g raw i live action session old attempts memo budget supervisor atWorld}
    {p : Zcash.Runtime.NU8Acceptance.Providers}
    (domain : SupportedSource m s g raw i)
    (allowed : SourceAllowed m s g raw i p.scripts.pq.identity)
    (attemptRoom : g < budget) (ready : p.sapling.supervision = some supervisor)
    (compatible : (p.localRedJubjub && p.localSapling.isSome) = false) (ordinary : p.redpallas = none)
    (profile : Zcash.Runtime.NU8AttemptCapacity.Profile p (scope s g raw))
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects p live)
    (localProofs : ∀ trees mmr plan original,
      Admitted m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity original →
        Zcash.Runtime.NU8SelectedEvidence.Realization m p.localSapling action plan)
    (confirm : ∀ sup, p.sapling.supervision = some sup →
      ModernConfirmation live p action session (scope s g raw) atWorld sup)
    (start : live atWorld) :
    ∃ trees mmr jobs records rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity records ∧
      (MixedShielded.jobs jobs).mapM (project jobs.prepared) = .ok rows ∧
      ∀ job (host : Resources.RouteCapacity.Vector) cut width,
      (∀ r pool, MixedShielded.Job.old r pool ∉ MixedShielded.jobs jobs) →
      ModernRun p live atWorld job →
      Covers host (serial (workerNeed m s g raw i p action session job jobs records rows)
        (spoolRowNeed cut width)) →
      SpoolSupply live attempts (modernPreparation old p action memo budget session (scope s g raw))
        atWorld cut width (host .attemptSpoolBytes) →
      (CoveredWorker host p action m (scope s g raw) i.block session job jobs records →
        ∀ u, ModernStart atWorld u →
          WorkerPrimitives live p action m (scope s g raw) (i.fill trees mmr) session job u ∧
          WorkerInputs m effects.refs p action (scope s g raw) (i.fill trees mmr) session job jobs records u) →
      At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
        atWorld (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧
          Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,jobs,prior,records,canonical,_,selected⟩ := exact_edge session domain allowed localProofs
  obtain ⟨rows,shape⟩ := projected jobs.prepared selected.admitted.obligations.shielded
  refine ⟨trees,mmr,jobs,records,rows,canonical,selected.admitted.obligations,shape,?_⟩
  intro job host cut width modern allocated room spool service
  exact reached_source_at (job := job) (host := host) domain allowed selected.admitted shape attemptRoom ready
    compatible ordinary profile effects
    ⟨allocated,Transport.OldCoordinates.of_modern modern,room.trans (left _ _),spool.modern (room.trans (right _ _)),
      fun cover u opened => (service cover u opened).1,
      fun cover u opened => WorkerInputs.delivered selected (service cover u opened).2,confirm⟩ start

open Zcash.Runtime in
/-- The selected payloads are admitted against the actual byte settings
and the reached owner's remaining credit, before sending any packet. -/
theorem exact_batch_packets {p : NU8Acceptance.Providers} {check : NU8AttemptCapacity.Action}
    {bp : Parallel.Plan} {limits : NU8MixedShieldedWire.Limits} {h : NU8BatchOwner.Handle}
    {lock : NU8BatchOwner.LockModel h} {s} {host : Resources.RouteCapacity.Vector}
    (items : Transport.MixedItems bp.mixed bp.shielded
      (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound))
    (owner : Transport.MixedOwners bp.mixed)
    (room : Covers host (Transport.batchMixedExtent bp p.localSapling.isSome check.isSome []).vector)
    (requests : limits.requestBytes = 0 ∨ host .requestBytes ≤ limits.requestBytes)
    (replies : limits.outputBytes = 0 ∨ host .replyBytes ≤ limits.outputBytes)
    (issued : (lock.state s).owner.issued.size ≤ h.cap)
    (credit : Covers (BatchSchedule.available h lock s)
      (BatchSchedule.reservation h (BatchSchedule.groups bp check.isSome p.localSapling.isSome))) :
    (∃ slots, bp.shielded.zipIdx.mapM (if check.isSome then
        NU8BatchWire.requestLocalAction bp limits p.localSapling.isSome else
        NU8BatchWire.request bp limits p.localSapling.isSome) = .ok slots ∧
      NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet slots = true) ∧
    NU8AttemptCapacity.batchGroups p check bp limits =
        .ok (BatchSchedule.groups bp check.isSome p.localSapling.isSome) ∧
      NU8AttemptCapacity.Funded h lock (BatchSchedule.groups bp check.isSome p.localSapling.isSome) s := by
  obtain ⟨slots,selected,admitted⟩ := Transport.batchAdequate (plan := bp) (limits := limits)
    (localSapling := p.localSapling.isSome) (localAction := check.isSome) (rows := []) items owner
    (Transport.MixedQuotas.of_host room requests replies)
  obtain ⟨packets,built,admit⟩ := Transport.batchProducer_admits selected admitted
  exact ⟨⟨packets,built,admit⟩,BatchSchedule.source_funded (p := p) (check := check)
    (bp := bp) (limits := limits) (lock := lock) (rows := packets) (by cases check <;> exact built) issued credit⟩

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

open Parallel.SpendBatch

/-- At the automatic replay limit, a publication from the last historical
predecessor uses the negotiated command and observation vectors. The monetary law
uses the same selected validators, not a second run with a different key. -/
theorem covered_publication_money {m params root paid tip ss line budget full s live supervisor demand}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget full)
    (domain : SupportedBook m root paid ss.book tip) (auto : ss.capacity = none)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : e.providers.sapling.supervision = some supervisor)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (noCompare : e.providers.redpallas = none)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (EdgeSupply e (ss.book.current.generation + budget) m effects.refs (inputs .attemptSpoolBytes)) tip.path
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (facts : let v := e.validators (ss.book.current.generation + budget)
             ∀ result t, publishM v ss.book (ticket ss.book tip) s = .ok result t →
               ∀ call a w, LiveBook.PublishCall v ss.book (ticket ss.book tip) s t call a w → call.Facts m paid)
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget full s installed replay invocation inputs)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (safe : ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book
        (ticket ss.book tip) s = .ok result t →
      ¬ TranscriptBad ((LiveBook.entries ss.book result).map OwnedEntry.observation)) :
    let v := e.validators (ss.book.current.generation + budget)
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ result : Result, next = {ss with book := result.book, saved := none} ∧
        (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ inputs (.work axis)) ∧
        ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  obtain ⟨_,committed,selected⟩ := publish_recorded_source e replay command domain (.inl auto) budgetRoom
    funded ready compatible noCompare effects sources facts initial
  have money := selected_monetary (selected.weaken fun _ _ h => h.2.1) laws current eligibleSpines safe
  have served := serve_publication (post := fun result =>
      (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ inputs (.work axis)) ∧
      ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
        PublicationReplay (e.validators (ss.book.current.generation + budget)) ss.book
          (ticket ss.book tip) result current out) command (capacity_default ss tip auto)
    ((At.unique selected money).weaken (fun _ _ h => ⟨h.1.2.1,h.1.2.2.2.2.1,h.2.1⟩)) output
  exact ⟨committed,served.weaken fun _ _ ⟨r,h,next,_⟩ => ⟨r,next,h⟩⟩

end NU8CapacityConsumer
