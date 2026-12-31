import Zcash.Runtime.NU8CapacityMoney

namespace NU8CapacityConsumer
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity Zcash.Runtime.NU8ResourceTransport

open Zcash.Runtime.NU8Capacity.Selection

open Zcash.Validation.Historical Zcash.Runtime.Historical Zcash.Pools.Transparent.Script in
open Zcash.Runtime.NU8HistoricalScriptContexts in
/-- On the historical prefix, a native response resumes the reached hash
at its exact original site. Neither frame fit nor a successful `Backend.call`
is a premise. The selected primitive service still owns delivery and bytes. -/
theorem prefix_hash_turn {sha raw projection prepared j tx input wire events verdict} {coin : Output}
    (source : MixedBlockProjection.Source sha Zcash.Primitives.Blake2b256.Model.hash
      ⟨raw, 0, raw.size⟩ projection)
    (selected : ScriptExecution.selected projection prepared j = some tx)
    (selectedInput : tx.supported.inputs[input]? = some wire)
    (run : VM.Evaluation (ScriptExecution.context tx input wire) (wire.scriptSig.extract tx.bytes)
      coin.scriptPubKey events verdict) {ordinal site algorithm bytes output}
    (reached : events[ordinal]? = some (.hash site algorithm bytes output))
    (job : Nat) (bounded : job < 2 ^ 64) (height : j.height < 2 ^ 64)
    (profile : Zcash.Primitives.Sha256.Digest)
    (owner : j.profileSha256 = Protocol.hexOfBytes profile.val)
    (backend : ScriptBackend.Backend) :
    let ctx := eventContext (origin j) job j.txIndex (ScriptExecution.version tx) tx.branch input ordinal
    let pending := VM.Event.hash site algorithm bytes .empty
    ScriptBackend.FrameFits [ScriptBackend.eventWire ctx pending] ∧
      ∀ result w t, ScriptBackend.nativeEventExchange backend ctx pending w = .ok #[result] t →
        ScriptBackend.decodeResult algorithm.width result = .ok output →
        backend.call ctx pending w = .ok (.hash site algorithm bytes output) t := by
  have fit := Zcash.Runtime.NU8HistoricalScriptCapacity.prefix_ordinary_site source selected
    selectedInput run reached job bounded height profile owner
  exact ⟨ScriptBackend.event_fits_frames fit.1,
    fun _ _ _ delivered decoded => ScriptBackend.call_hash_complete fit.1 delivered decoded⟩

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
    (sessionWidth : session < 2 ^ 64)
    (attemptRoom : g < budget) (ready : p.sapling.supervision = some supervisor)
    (compatible : (p.localRedJubjub && p.localSapling.isSome) = false) (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode p action)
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
          Source m (scope s g raw) out.after ∧ out.assurance.entries = []) := by
  obtain ⟨trees,mmr,jobs,prior,records,canonical,_,selected⟩ := exact_edge session domain allowed localProofs
  obtain ⟨rows,shape⟩ := projected jobs.prepared selected.admitted.obligations.shielded
  refine ⟨trees,mmr,jobs,records,rows,canonical,selected.admitted.obligations,shape,?_⟩
  intro job host cut width modern allocated room spool service
  exact reached_source_at (job := job) (host := host) domain allowed selected.admitted shape attemptRoom ready
    compatible mode profile effects
    ⟨allocated,Transport.OldCoordinates.of_modern modern,room.trans (left _ _),spool.modern (room.trans (right _ _)),
      fun cover u opened => (service cover u opened).1,
      fun cover u opened => WorkerInputs.delivered selected sessionWidth domain.generationABI (service cover u opened).2,
      confirm⟩ start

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

open Zcash.Runtime Zcash.Runtime.NU8AttemptCapacity Zcash.Runtime.NU8ScriptSupply in
open Zcash.Runtime.NU8ParallelScriptOwnership (LocalTask) in
open Authorization in
/-- The issued nonempty pool reaches its sample from a VM run, local task
ownership and reached primitive responses, not from a predicted task result. -/
theorem pooled_old_input {live id origin prepared r path profile pool j row prim s cap}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok [j])
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (wave : Wave live pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) cap)
    (owner : LocalTask path profile (wave.ready j))
    (turn : ∀ backend observed, owner.Opened backend observed → ∀ i e, row.events[i]? = some e →
      FramedPrimitive (owner.owned backend observed) backend
        (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (width : 0 < pool.plan.owner.limits.workers) (hs : live s)
    (enough : cap = 0 ∨ oldNeed ⟨Legacy.binding prepared.flight.context.profile prepared.request,[row]⟩ ≤ cap) :
    At (NU8ParallelPool.run pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldTask path origin prepared.request.parameters.job j profile) cap) s
      (fun out t => live t ∧ ∃ rows, out = .ok rows ∧
        let b := Legacy.binding prepared.flight.context.profile prepared.request
        NU8ParallelVM.oldPrefix b cap rows = .ok ⟨b,[row]⟩) := by
  refine (old_singleton ctx planned source wave owner turn width hs).weaken ?_
  rintro _ _ ⟨rfl,done⟩
  exact ⟨done,_,rfl,(old_singleton_prefix _ _ _).trans (if_pos enough)⟩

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

/-- A historical occurrence followed immediately by activation. The second
source and its price are attached to the first actual installed child. -/
theorem historical_then_activation {m e limit live c x y s price next after}
    (refs : Zcash.Runtime.NU8AttemptCapacity.References live) (disk : Nat)
    (lane : route c.active.image = .ok .historical)
    (first : HistoricalEdges e limit m live disk c x s price after)
    (empty : y.block.receipts.isEmpty = true)
    (second : ∀ (ok : Checked c x) t, checkM (e.validators limit) c x s = .ok (.ok ok) t →
      after ok.image.past → route (install ok).active.image = .ok .activation ∧
        ∃ post, EdgeSupply e limit m True refs disk (install ok) y t next post) :
    Itinerary (e.validators limit) (HistoricalEdges e limit m live disk)
      (EdgeSupply e limit m True refs disk) c [x,y] s (serial price next) := by
  refine .historical lane first (fun _ _ => next) (fun _ _ => Covers.refl _) ?_
  intro ok t reached past
  obtain ⟨activation,post,services⟩ := second ok t reached past
  exact .single (.inl activation) empty services

/-- At the automatic replay limit, individual and strict-audit edges can
publish the exact monetary snapshot without a probabilistic exclusion.
The retained cut and eligible contenders cannot contain conditional rows. -/
theorem covered_publication_money {m params root paid tip ss line budget s live supervisor demand}
    {boundary : Boundary m params} (e : Endpoint) (replay : Zcash.Runtime.NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget true)
    (domain : SupportedBook m root paid ss.book tip) (auto : ss.capacity = none)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (ready : e.providers.sapling.supervision = some supervisor)
    (compatible : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (mode : Zcash.Runtime.NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : Zcash.Runtime.NU8AttemptCapacity.Effects e.providers live)
    (settlement : RetainedSettlement m root ss.book tip)
    (inputs : Resources.RouteCapacity.Vector) (funded : Covers inputs (publicationNeed line ss.book tip demand))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (HistoricalEdges e (ss.book.current.generation + budget) m live (inputs .attemptSpoolBytes))
        (EdgeSupply e (ss.book.current.generation + budget) m True effects.refs (inputs .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (historicalCut : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base → base.image.recent = [])
    (initial : live s) {installed invocation}
    (output : ReportSupply e ss line (ticket ss.book tip) budget true s installed replay invocation inputs)
    (laws : SelectionLaws boundary (e.validators (ss.book.current.generation + budget)) (publicationInputs ss.book))
    (current : SelectedSpine boundary ss.book.current.session ss.book.current.active)
    (eligibleSpines : ∀ t ∈ eligible ss.book, Nonempty (SelectedSpine boundary ss.book.current.session t.path))
    (eligibleClean : ∀ t ∈ eligible ss.book, t.path.image.batchEntries = []) :
    let v := e.validators (ss.book.current.generation + budget)
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ result : Result, next = {ss with book := result.book, saved := none} ∧
        (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ inputs (.work axis)) ∧
        result.book.current.active.image.batchEntries = [] ∧
        ∃ out : SelectedReadback boundary result.book.current.session result.book.current.active,
          PublicationReplay v ss.book (ticket ss.book tip) result current out) := by
  obtain ⟨committed,served⟩ := publish_recorded_money e replay command domain (.inl auto) budgetRoom
    funded ready compatible mode effects _ (historical_delivery m e _ effects.refs) settlement sources
    (fun base cut _ => by simp [Image.batchEntries,historicalCut base cut]) initial
    output laws current eligibleSpines (.deterministic trivial eligibleClean)
  exact ⟨committed,served.weaken fun _ _ ⟨r,next,admin,clean,money⟩ =>
    ⟨r,next,admin,clean trivial,money⟩⟩

#print axioms pooled_old_input
#print axioms historical_then_activation
#print axioms historical_delivery
#print axioms replayTo_historical_complete
#print axioms publish_empty_replacement
#print axioms publish_activation_replacement
#print axioms covered_publication_money

end NU8CapacityConsumer
