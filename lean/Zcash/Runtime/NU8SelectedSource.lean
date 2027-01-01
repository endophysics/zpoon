module

public import Zcash.Runtime.NU8WorkerSupply
public import Zcash.Runtime.NU8HistoricalTariffReplay
public import Zcash.Runtime.NU8BatchSelectedSource
public import Zcash.Runtime.NU8MeasuredSpool
public import Zcash.Runtime.ReportRefinementMeasured
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
import all Zcash.Runtime.NU8ReportRefinementSelected

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Lean Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection Zcash.Runtime.Historical

/-- The selected services are fixed for the command. Neither the provider
choice nor the per-command ledger changes on the second edge. -/
structure Endpoint where
  historical : BranchProbe.Providers
  providers : NU8Acceptance.Providers
  action : NU8AttemptCapacity.Action
  attempts : Report.Attempts
  memo : Option (IO.Ref ProtocolSinsemilla.Memo)

def Endpoint.validators (e : Endpoint) (limit : Nat) : Validators IO :=
  recordedValidators e.historical e.providers e.action e.attempts id (fun _ => none) e.memo limit

/-- The selected session reports the very same owner and historical root
used by its deployed providers and its retained eligibility evidence. -/
structure ReportOrigin (e : Endpoint) (replay : NU8Prefix.Replay) (ss : NU8Selection.Session)
    (root : Zcash.Chain.Historical.Branch.Path) : Prop where
  owner : ss.batch = e.providers.batch
  anchor : replay.controller.active = root

/-- Enabled and individual checks have different coefficient and wire
schedules. Both are indexed by the same source, actual parent, entry
world and selected invocation. A conditional reserve is per edge, not a
fresh security quota: the owner state is read at the reached wire call. -/
inductive SelectedServices (deterministic : Prop) {live : World → Prop} (refs : NU8AttemptCapacity.References live)
    (p : NU8Acceptance.Providers) (action : NU8AttemptCapacity.Action) (m : Meaning) (q : Scope)
    (block : Block.Result) (x : Prescription) (s : World) (session job : Nat) (plan : MixedShielded.Plan)
    (r : Answers) : Vector → Prop where
  | individual (run : ModernRun p live s job)
      (inputs : ∀ host, CoveredIndividual host p action m q block session job plan r →
        ∀ u, ModernStart s u → WorkerPrimitives live p action m q x session job u ∧
          WorkerInputs m refs p action q x session job plan r u) :
      SelectedServices deterministic refs p action m q block x s session job plan r
        (workerShieldedNeed p action session plan r)
  | batch {h mode extra} (lock : NU8BatchOwner.LockModel h)
      (audit : deterministic → mode = .strict)
      (run : ∀ u, ModernStart s u → live u → NU8AttemptCapacity.BatchSelection p h mode live u ∧
        (∀ entry, NU8BatchOwner.mode h u = .ok (some mode) entry →
          Nonempty (NU8AttemptCapacity.RoundSetup p live entry job)))
      (inputs : ∀ host, CoveredWorker host p action m q block session job plan r →
        ∀ u, ModernStart s u → NU8AttemptCapacity.BatchPrimitives live p h mode action session m q x u job ∧
          BatchWorkerInputs m refs p h mode lock action session q x plan r u job)
      (capacity : ∀ u, ModernStart s u → ReachedBatchCapacity live p h mode lock action session q x plan r u job extra)
      (lifetime : ∀ u, ModernStart s u → NU8AttemptCapacity.BatchLifecycle live p h mode lock action session q x plan u job) :
      SelectedServices deterministic refs p action m q block x s session job plan r extra

/-- A source transition at this exact prefix, with transport and operating
conditions for *its* jobs. No premise about a successful validation, a
successful replay, or a retained child's equality with the expected tip.
Services receive the canonical prescription and source-derived authorization
demand; their caller does not supply an admitted replacement. -/
def EdgeSupply (recipes : SourcePlan) (e : Endpoint) (limit : Nat) (m : Meaning) (deterministic : Prop) {live : World → Prop}
    (refs : NU8AttemptCapacity.References live) (diskBytes : Nat)
    (c : Controller) (x : Request) (s : World) (price : Vector) (after : State → Prop) : Prop :=
  let p := e.providers
  let parent := c.active.image.phase.view
  let raw := x.block.source
  let q := modernScope c x
  ∃ i : SourceHistory.Input,
    recipes x.rank = .modern (coordinates i) ∧ SupportedSource m parent c.generation raw i ∧
    SourceAllowed m parent c.generation raw i p.scripts.pq.identity ∧
    ∀ trees mmr plan original,
      SourceHistory.Canonical m parent c.generation raw i trees mmr →
      Admitted m q (i.fill trees mmr) plan p.scripts.pq.identity original →
      NU8SelectedEvidence.Realization m p.localSapling e.action plan ∧
      ∀ r, NU8SelectedEvidence.Selected m p.localSapling e.action c.session q
        (i.fill trees mmr) plan p.scripts.pq.identity original r →
      ∃ job cut width extra,
        NU8AttemptCapacity.Profile p q ∧ c.session < 2 ^ 64 ∧
        price = serial (workerBaseNeed m parent c.generation raw i p e.action c.session job plan r)
          (serial (spoolRowNeed cut width) extra) ∧
        after = (fun child => child = (i.fill trees mmr).after parent ∧ Source m q child) ∧
        SpoolSupply live e.attempts
          (modernPreparation e.historical p e.action e.memo limit c.session q) s cut width diskBytes ∧
        (∀ supervisor, p.sapling.supervision = some supervisor →
          ModernConfirmation live p e.action c.session q s supervisor) ∧
        SelectedServices deterministic refs p e.action m q i.block (i.fill trees mmr) s c.session job plan r extra

/-- Actual priced prefix on the original ranked replacement, including a
refused last dispatch. The final world and progress are from this publication. -/
def PublicationDispatch (m : Meaning) (v : Validators IO) (book : Book) (tip : Tip) (s : World)
    (demand : Vector) (result : Result) (t : World) : Prop :=
  ∃ base r parents cost,
    rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base ∧
    ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
      (replacement book.current.active tip.path) 0 s r t demand parents cost ∧
    result = finish book tip (settle book.current (replacement book.current.active tip.path).length r)

theorem PublicationDispatch.budget {m v line book tip s demand result t host}
    (ran : PublicationDispatch m v book tip s demand result t)
    (cover : Covers host (publicationNeed line book tip demand)) (meter : Resources.Replacement.Host m) :
    ∃ base r parents cost,
      ReplayTariff m v ⟨base,book.current.generation,book.current.session⟩
        (replacement book.current.active tip.path) 0 s r t demand parents cost ∧
      Resources.Replacement.budget meter (replacement book.current.active tip.path) parents = cost ∧
      ∀ axis, administrationAt book tip result.progress axis + cost axis ≤ host (.work axis) := by
  obtain ⟨base,r,parents,cost,_,priced,rfl⟩ := ran
  exact ⟨base,r,parents,cost,priced,priced.budget meter,publication_replay_covered cover priced⟩

/-- Produce one reached modern edge from original source, actual services and
selected capacity. This is also the activation turn of a longer itinerary. -/
theorem delivered_modern {recipes} {e : Endpoint} {limit m deterministic live} {host : Vector}
    (ready : ModernReady e.providers)
    (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (actionMode : NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : NU8AttemptCapacity.Effects e.providers live) :
    ∀ c x t price after, EdgeSupply recipes e limit m deterministic effects.refs
        (host .attemptSpoolBytes) c x t price after → live t → c.generation < limit →
      Covers host price → At ((e.validators limit).modern c.session (modernScope c x)) t
        (fun r u => live u ∧ ∃ ok, r = .ok ok ∧ after ok.after ∧
          SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source (.modern ok.after) ∧
          (deterministic → ok.assurance.entries = [])) := by
  intro c x t price after edge active enough funded
  obtain ⟨i,indexed,d,valid,supply⟩ := edge
  obtain ⟨trees,mmr,plan,original,canon,admitted⟩ := d.admitted valid
  obtain ⟨localSource,deliver⟩ := supply trees mmr plan original canon admitted
  obtain ⟨r,selected⟩ := localSource.admitted c.session admitted
  obtain ⟨job,cut,width,extra,profile,sessionWidth,rfl,rfl,spool,confirm,services⟩ := deliver r selected
  have step : SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source
      (.modern ((i.fill trees mmr).after c.active.image.phase.view)) := by
    rw [indexed]
    exact .modern d.original.facts canon admitted.construction
  have paidRow := spool.modern
    (host := host) (funded.trans ((right _ _).trans (left _ _)))
  cases services with
  | individual rounds inputs =>
    have checked := reached_source_at (old := e.historical) (action := e.action) (session := c.session)
      (attempts := e.attempts) (memo := e.memo) (job := job) (host := host)
      d valid selected.admitted enough ready noConflict actionMode profile effects
      ⟨rounds,worker_with_spool funded,paidRow,fun h u start => (inputs host h u start).1,
        fun h u start => WorkerInputs.delivered selected sessionWidth d.generationABI (inputs host h u start).2,
        confirm⟩ active
    exact checked.weaken fun _ _ ⟨alive,out,result,after,source,individual⟩ =>
      ⟨alive,out,result,⟨after,source⟩,after.symm ▸ step,fun _ => individual⟩
  | @batch h mode extra lock audit rounds inputs capacity lifetime =>
    have checked := reached_batch_source_at (m := m) (old := e.historical) (action := e.action) (session := c.session)
      (attempts := e.attempts) (memo := e.memo) (job := job) (host := host) (lock := lock) (mode := mode)
      d valid selected.admitted enough ready noConflict actionMode profile effects
      ⟨rounds,funded.trans (left _ _),paidRow,fun h u start => (inputs host h u start).1,
        fun h u start => BatchWorkerInputs.delivered selected.admitted sessionWidth d.generationABI (inputs host h u start).2,
        fun u start => (capacity u start).weaken (funded.trans ((right _ _).trans (right _ _))),
        lifetime,confirm⟩ active
    exact checked.weaken fun _ _ ⟨alive,out,result,after,source,strict,_⟩ =>
      ⟨alive,out,result,⟨after,source⟩,after.symm ▸ step,fun yes => strict (audit yes)⟩

/-- The rewind restores the checked common ancestor from the retained book.
From there the original occurrences, actual issued worlds and budget
determine the historical and activation/modern calls. The result is the
CLI's actual commit readout and the selected source and charge evidence used
by monetary consumers. -/
theorem publish_recorded_source {m recipes receiptMode root paid tip ss line budget full s live demand} {host : Vector}
    {deterministic : Prop}
    (e : Endpoint) (replay : NU8Prefix.Replay)
    (command : PublishCommand ss line (ticket ss.book tip) budget full)
    (domain : SupportedBook m recipes root paid ss.book tip)
    (owner : ss.batch = e.providers.batch) (anchor : replay.controller.active = root)
    (operatorRoom : ss.capacity = none ∨ ∃ n, ss.capacity = some n ∧ host .replayEdges ≤ n)
    (budgetRoom : (replacement ss.book.current.active tip.path).length ≤ budget)
    (cover : Covers host (publicationNeed line ss.book tip demand))
    (ready : ModernReady e.providers)
    (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
    (actionMode : NU8AttemptCapacity.ActionMode e.providers e.action)
    (effects : NU8AttemptCapacity.Effects e.providers live)
    (historical : HistoricalEdgeSupply)
    (historicalDelivery : HistoricalDelivery receiptMode m (e.validators (ss.book.current.generation + budget))
      (ss.book.current.generation + budget) historical live host e.historical.execution.isSome)
    (pastPrice : ∀ c x w price after, route c.active.image = .ok .historical →
      historical c x w price after → EdgeAllowance m c x price)
    (modernPrice : ∀ c x w price after,
      (route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern) →
      x.block.receipts.isEmpty = true →
      EdgeSupply recipes e (ss.book.current.generation + budget) m deterministic effects.refs
        (host .attemptSpoolBytes) c x w price after → EdgeAllowance m c x price)
    (registered : RegisteredInputs ss.book 0 (Zcash.Experimental.NU8.Selection.sequence ss.book.current.active))
    (sources : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      Itinerary (e.validators (ss.book.current.generation + budget))
        (RankedHistory recipes receiptMode historical e.historical.execution.isSome)
        (EdgeSupply recipes e (ss.book.current.generation + budget) m deterministic effects.refs (host .attemptSpoolBytes))
        ⟨base,ss.book.current.generation,ss.book.current.session⟩
        (replacement ss.book.current.active tip.path) s demand)
    (retained : ∀ base, rewind ss.book.current.session ss.book.current.generation ss.book.current.active
        (handles ss.book.current.active tip.path) = .ok base →
      deterministic → base.image.batchEntries = [])
    (initial : live s) :
    let v := e.validators (ss.book.current.generation + budget)
    line.utf8ByteSize + 1 ≤ host .inputFrameBytes ∧
    At (operated replay ss line e.historical e.providers e.attempts e.memo e.action) s
      (fun result t => live t ∧ result.2 = true ∧ result.1.saved = none) ∧
    At (publishM v ss.book (ticket ss.book tip)) s (fun result t => live t ∧ result.status = .published ∧
      Matches result.book.current.active tip.path ∧
      result.progress = (replacement ss.book.current.active tip.path).length ∧
      (∀ axis, administrationAt ss.book tip result.progress axis + demand (.work axis) ≤ host (.work axis)) ∧
      (deterministic → result.book.current.active.image.batchEntries = []) ∧
      SourceSpine m recipes root result.book.current.active ∧
      RegisteredInputs result.book 0 (Zcash.Experimental.NU8.Selection.sequence result.book.current.active) ∧
      result.book.tips = ss.book.tips ∧ result.book.journal = ss.book.journal ∧ ReportOrigin e replay ss root ∧
      PublicationDispatch m v ss.book tip s demand result t) := by
  have settlement := RetainedSettlement.ofHistory domain.history domain.nominated registered
  obtain ⟨base,cut⟩ := selected_rewind ss.book tip domain.live
  obtain ⟨prior,common⟩ := settlement.rewind domain.history domain.nominated cut
  have routeRoom : Covers host (schedule [selectionStorage ss.book, selectionReplay ss.book tip, demand]) :=
    cover.trans (schedule_member (by simp))
  have room : (ticket ss.book tip).withinCapacity (ss.capacityFor (ticket ss.book tip)) = true := by
    rcases operatorRoom with auto | ⟨n,selected,enough⟩
    · exact capacity_default ss tip auto
    · exact capacity_supplied selected (routeRoom.trans (schedule_member (by simp))) enough
  have rebuild := (sources base cut).rebuild (n := 0) (budget := ss.book.current.generation + budget)
    (deterministic := deterministic)
    (live := live) (host := host) (routeRoom.trans (schedule_member (by simp)))
    (Nat.add_le_add_left budgetRoom _) pastPrice modernPrice historicalDelivery
    (delivered_modern ready noConflict actionMode effects) initial prior (retained base cut)
  have published := settle_complete
    (post := fun path => SourceSpine m recipes root path ∧ (deterministic → path.image.batchEntries = []))
    domain.nominated rfl cut (rebuild.weaken fun _ _ ⟨alive,out,ran,history,originals,clean,_⟩ =>
      ⟨alive,out,ran,settlement.matches common originals history,history,clean⟩)
  have ok := published.weaken fun _ _ h => And.intro h.1 h.2.1
  have observed := operate_publish_covered (r := replay) (old := e.historical) (p := e.providers)
    (attempts := e.attempts) (action := e.action) (memo := e.memo) command room ok
  refine ⟨publication_command_covered cover,observed,?_⟩
  have billed := publication_replay_tariff domain.nominated rfl cut
    (rebuild.weaken fun _ _ ⟨alive,_,_,_,_,_,priced⟩ => ⟨alive,priced⟩)
  exact (At.unique published billed).weaken (fun _ _
    ⟨⟨alive,ok,matched,progress,tips,journal,history,clean⟩,_,result,parents,cost,priced,installed⟩ =>
    ⟨alive,ok,matched,progress,publication_admin_covered cover progress.le,clean,history,
      RegisteredInputs.installed domain.history domain.nominated matched journal tips,tips,journal,⟨owner,anchor⟩,base,result,parents,cost,cut,priced,installed⟩)

/-- The CLI operation, install and report sequence, with its private response
projected away only after the terminal frame. The standard owner-bound
publisher remains the only source of the result. -/
@[no_expose] def servedPublication (e : Endpoint) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (ss : NU8Selection.Session)
    (line : String) (invocation : Nat) : IO NU8Selection.Session := do
  let result ← Report.publishThenReport (do
    let result ← NU8Selection.operate replay ss line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action
    installed.set result.1
    return result) fun (next,response) =>
      NU8Selection.report replay next response invocation (line.utf8ByteSize + 1) (some e.attempts)
  return result.1

open ReportRefinement in
/-- The selected post-install snapshot has a stable replay source, usable
file handles and a writable sink. Frame sizes follow from the common
fragment schedule rather than separate per-frame assumptions. -/
def ReportSupply (e : Endpoint) (ss : NU8Selection.Session) (line : String) (key : Ticket)
    (budget : Nat) (full : Bool) (s : World) (installed : IO.Ref NU8Selection.Session)
    (replay : NU8Prefix.Replay) (invocation : Nat) (host : Vector) : Prop :=
  ∀ result t, publishM (e.validators (ss.book.current.generation + budget)) ss.book key s =
        .ok result t → result.status = .published →
      ∃ u, (installed.set {ss with book := result.book, saved := none} : IO Unit) t = .ok () u ∧
        let plan := selectPublicationReport replay ss key.rank full result invocation (line.utf8ByteSize + 1)
          (some e.attempts) (NU8Selection.publicationPlan e.historical.execution ss.book key budget result)
        ∃ fragments, ReportCountAvailable plan u fragments ∧
          Covers host (reportNeed plan (traceExtent plan fragments)) ∧
          ReportReplayDeliveryAvailable plan u fragments
            ⟨host .observationFrameBytes,host .observationBytes,host .observationPayloadBytes⟩

open ReportRefinement in
/-- Apply the selected-source result at the actual CLI installation point.
The report capacity is negotiated on this immutable post-install snapshot;
no pre-publication report is assumed to have its size or its owner. -/
theorem serve_publication {e : Endpoint} {ss line key budget full s} {post : Result → World → Prop}
    {installed : IO.Ref NU8Selection.Session} {replay invocation} {host : Vector}
    (command : PublishCommand ss line key budget full)
    (room : key.withinCapacity (ss.capacityFor key) = true)
    (selected : At (publishM (e.validators (ss.book.current.generation + budget)) ss.book key) s
      (fun r t => r.status = .published ∧ post r t))
    (storage : ReportSupply e ss line key budget full s installed replay invocation host) :
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ (result : Result) (publishedAt : World),
        publishM (e.validators (ss.book.current.generation + budget)) ss.book key s = .ok result publishedAt ∧
        next = {ss with book := result.book, saved := none} ∧ result.status = .published ∧ post result publishedAt ∧
        let plan := selectPublicationReport replay ss key.rank full result invocation (line.utf8ByteSize + 1)
          (some e.attempts) (NU8Selection.publicationPlan e.historical.execution ss.book key budget result)
        ∃ u extent, plan.DemandAt u extent ∧ extent.wireBytes ≤ host .observationBytes ∧
          extent.bytes ≤ host .observationPayloadBytes ∧ extent.frames ≤ host .observationFrames ∧
          (Report.completeFrame plan.outcome extent.bytes extent.highWater).utf8ByteSize ≤
            host .observationFrameBytes) := by
  obtain ⟨result,t,ran,published,fact⟩ := selected
  obtain ⟨u,written,fragments,counted,covered,sink⟩ := storage result t ran published
  have measured := selectedReport_measure_traced counted
  obtain ⟨z,delivered⟩ := selectedReport_deliver_measured counted sink measured
    ⟨covered .observationFrameBytes,covered .observationBytes,covered .observationPayloadBytes⟩
  have run : NU8Selection.operate replay ss line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action s = .ok (NU8Selection.publishResponse ss key.rank full result
        (NU8Selection.publicationPlan e.historical.execution ss.book key budget result)) t := by
    simp only [operate_publish command,room,Bool.true_eq_false,and_false,↓reduceIte]
    apply bind_run ran
    rfl
  refine ⟨_,z,?_,result,t,ran,rfl,published,fact,u,_,measured,covered .observationBytes,
    covered .observationPayloadBytes,covered .observationFrames,
    (measuredReport_last_frame (SelectedReport.demand_is_measured measured)).trans
      (covered .observationFrameBytes)⟩
  unfold servedPublication Report.publishThenReport
  apply bind_run (t := z)
  · apply bind_run (t := u) (a := NU8Selection.publishResponse ss key.rank full result
        (NU8Selection.publicationPlan e.historical.execution ss.book key budget result))
    · apply bind_run run
      apply bind_run written
      rfl
    · apply bind_run delivered
      rfl
  · rfl

end Zcash.Runtime.NU8Capacity.Selection
