import Zcash.Runtime.Historical.LocalHistoryReadback
import Zcash.Runtime.Historical.LocalHistoryQuote
import Zcash.Runtime.Historical.LocalSource

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open WorkerDocument
open LocalDelivery (Capacity TreeFunded occurrenceCapacity pathBacking)
open Zcash.Runtime.Report
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood

private abbrev Concrete := WorkerLocalExecution.interpretations

private theorem selectedDelivery {sdk providers} (selected : LocalSource.StartupSelection sdk providers) :
    LocalDelivery.Selection LocalDecision.check sdk providers :=
  ⟨selected.startup,selected.script,selected.challenge,_,selected.sapling⟩

private theorem concreteMeaning : LocalDelivery.Meaning Concrete := ⟨rfl,rfl,rfl,rfl⟩

/-- The selected source produces the exact check and its authorization
inventory, without consulting the world, spool or sink. -/
structure CheckMeasurement (providers : Providers) (equihash : Bool) (c : Controller) (input : Input) (after : State) where
  plan : LocalPlan Concrete providers equihash false c.active.state (LocalSource.candidate input) after
  finished : Finished providers.checkAction
  quoted : finishLocalProofs providers.checkAction providers.actionMode providers.localSapling Concrete.blake
    Concrete.sinsemilla Concrete.pedersen plan.scope plan.finishedRows plan.sprout = .ok finished

def CheckMeasurement.checked {providers equihash c input after}
    (quote : CheckMeasurement providers equihash c input after) : Checked c (LocalSource.candidate input) :=
  quotedChecked quote.plan quote.quoted

def CheckMeasurement.rows {providers equihash c input after} (quote : CheckMeasurement providers equihash c input after)
    (context : AttemptContext) (decision : Checked c (LocalSource.candidate input) → List ByteArray) : CommandRows :=
  ⟨[(AttemptTrace.canonical context c (LocalSource.candidate input) (.ok quote.checked)).fragments],
    decision quote.checked⟩

def CheckMeasurement.need {providers equihash c input after} (quote : CheckMeasurement providers equihash c input after)
    (context : AttemptContext) (decision : Checked c (LocalSource.candidate input) → List ByteArray) : Capacity :=
  (commandOverhead (pathBacking c.active) 0 ((quote.rows context decision).quota 0)).serial
    (occurrenceCapacity quote.plan)

theorem CheckMeasurement.spool {providers equihash c input after}
    (quote : CheckMeasurement providers equihash c input after)
    (context : AttemptContext) (decision : Checked c (LocalSource.candidate input) → List ByteArray) :
    (quote.need context decision).spool = (quote.rows context decision).quota 0 :=
  Nat.add_zero _

noncomputable def checkMeasurement {sdk providers after} {c : Controller} {input : Input} (equihash : Bool)
    (selected : LocalSource.StartupSelection sdk providers) (source : LocalSource.Allowed sdk c.active.state input after) :
    CheckMeasurement providers equihash c input after :=
  Classical.choice (show Nonempty (CheckMeasurement providers equihash c input after) from by
    obtain ⟨plan⟩ := source.localPlan selected equihash false
    obtain ⟨finished,quoted,_⟩ := LocalDelivery.finish_unindexed plan
    exact ⟨⟨plan,finished,quoted⟩⟩)

/-- The actual check uses the occurrence for which resources were reserved,
and produces exactly the checked value used to size both mandatory rows. -/
theorem one_attempt {sdk providers live equihash limit tail after s job context} {capacity : Capacity}
    {c : Controller} {input : Input} {decision : Checked c (LocalSource.candidate input) → List ByteArray}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (quote : CheckMeasurement providers equihash c input after)
    (funded : (quote.need context decision).Covers capacity)
    (initial : LocalLive (TreeFunded providers live) capacity.spool .ready c
      (LocalSource.candidate input :: tail) job 0 s)
    (room : c.generation < limit) :
    At (attemptWith providers limit (configured providers equihash false) c (LocalSource.candidate input)) s
      (fun result t => result = .ok quote.checked ∧
        TreeFunded providers live (.checked (LocalSource.candidate input)) c tail (job + 1) 0 t ∧
        (install quote.checked).active.state = after ∧ (install quote.checked).generation = c.generation + 1 ∧
        providers.wireJobs (quote.checked.result.receipts.map (·.job)) = [] ∧
        Observed Concrete providers (recorded quote.checked) ∧
        (quote.rows context decision).quota 0 ≤ capacity.spool ∧
        ∃ remainder, Debit [occurrenceCapacity quote.plan]
          (capacity.spend (commandOverhead (pathBacking c.active) 0 ((quote.rows context decision).quota 0)))
          1 [] remainder) := by
  let chosen := selectedDelivery selected
  obtain ⟨ok,t,ran,next,result,child,_,noteJob,finished,noteRoom,model,same,sapling,action⟩ :=
    LocalDelivery.attempt_exact chosen concreteMeaning host quote.plan initial room
  rw [LocalDelivery.localModel_unindexed quote.plan initial.2.1.next.1 noteRoom] at model
  have equal := Except.ok.inj (model.symm.trans quote.quoted)
  subst finished
  have exactCheck : ok = quote.checked := checked_eq quote.plan quote.quoted same sapling action
  subst ok
  have wire := LocalDelivery.wire_receipts chosen quote.plan
  rw [← result] at wire
  have charged := funded.split
  exact ⟨_,t,ran,rfl,next.1,child,rfl,wire,
    WorkerLocalExecution.configured_attempt (.ofStartup selected.startup) selected.startup.sprout ⟨s,t,ran⟩,
    charged.1.2.2.2.2.2.1,_,Debit.next .start charged.2⟩

theorem allowed_invariant {sdk providers before input after}
    (selected : LocalSource.StartupSelection sdk providers) (source : LocalSource.Allowed sdk before input after)
    (parent : StateInvariant before) : StateInvariant after := by
  obtain ⟨plan⟩ := source.localPlan selected false false
  obtain ⟨scope,prepared,representation⟩ := source.preparation
  have same := Except.ok.inj (representation.symm.trans plan.prepared)
  have original : MixedBlockValidation.PreparedSource Concrete.sha Concrete.blake before (LocalSource.cursor input)
      input.receivedAt plan.scope := same ▸ prepared.original
  obtain ⟨out,finished,result⟩ := LocalDelivery.finish_unindexed plan
  have preparation := MixedBlockValidation.prepare_success_preparation _ _ _ _ _ _ plan.prepared
  have proved := (finishLocalProofs_source original preparation finished).invariant parent
  exact ((congrArg MixedBlockValidation.Accepted.after result).trans plan.after_eq) ▸ proved

theorem SourceSpine.checkedInvariant {sdk providers root tip}
    (history : SourceSpine (LocalSource.Allowed sdk) root tip)
    (selected : LocalSource.StartupSelection sdk providers) (initial : StateInvariant root) :
    StateInvariant tip.state := by
  have walk {base fresh tip} (journal : Suffix base fresh tip)
      (start : StateInvariant base.state)
      (accepted : ∀ e ∈ fresh, LocalSource.Allowed sdk e.before e.source e.after) : StateInvariant tip.state := by
    induction journal with
    | here => exact start
    | @next earlier parent issued input result _ ih =>
      exact allowed_invariant selected (accepted ⟨issued,input,parent.state,result⟩ (by simp))
        (ih fun e mem => accepted e (List.mem_append_left _ mem))
  exact walk history.records initial (fun e mem => history.accepted e (List.mem_reverse.mp mem))

private def Ordinary (sdk : JoinSplitPlan.Ed25519Deployment) (before : State) (x : Candidate) (after : State) :=
  LocalSource.Allowed sdk before x.source after ∧ x.receipts = []

private theorem ordinary_route {sdk final} {c : Controller} {inputs : List Input}
    (route : Route (LocalSource.Allowed sdk) c.active.state (inputs.map LocalSource.candidate) final) :
    Itinerary (Ordinary sdk) c.active.state (inputs.map LocalSource.candidate) final := by
  apply route.withCandidates
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem realizeOrdinary {sdk providers equihash before x after}
    (selected : LocalSource.StartupSelection sdk providers) (source : Ordinary sdk before x after) :
    WorkerAttempt.LocalSource Concrete providers equihash false before x after :=
  source.1.localPlanFor selected equihash source.2

noncomputable def prefixMeasurement {sdk providers final} {c : Controller} {inputs : List Input}
    (context : AttemptContext) (equihash : Bool)
    (selected : LocalSource.StartupSelection sdk providers)
    (route : Route (LocalSource.Allowed sdk) c.active.state (inputs.map LocalSource.candidate) final) :
    AttemptMeasurement Concrete providers equihash false context c (inputs.map LocalSource.candidate) final :=
  measureRoute (ordinary_route route) (realizeOrdinary selected)

noncomputable def prefixNeed {sdk providers final} {c : Controller} {inputs : List Input}
    (context : AttemptContext) (equihash : Bool) (bytes : Nat)
    (selected : LocalSource.StartupSelection sdk providers)
    (route : Route (LocalSource.Allowed sdk) c.active.state (inputs.map LocalSource.candidate) final) :
    Capacity :=
  let quote := prefixMeasurement context equihash selected route
  quote.need (pathBacking c.active) bytes (quote.rows.foldl rowCharge bytes)

/-- A supplied checked cut admits every finite source itinerary under the
source-derived reservation for its computation, backing and exact attempt
spool. A generation or output quota is not part of the validity relation. -/
theorem checked_prefix {sdk providers live equihash final s job bytes context spool failed} {capacity : Capacity}
    {c : Controller} {inputs : List Input}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (parent : StateInvariant c.active.state)
    (route : Route (LocalSource.Allowed sdk) c.active.state (inputs.map LocalSource.candidate) final)
    (initial : TreeFunded providers live .ready c (inputs.map LocalSource.candidate) job bytes s)
    (issuances : inputs.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (funded : (prefixNeed context equihash bytes selected route).Covers capacity)
    (storage : QuotedStorage providers live context spool failed capacity.spool
      (attemptWith providers (c.generation + (inputs.map LocalSource.candidate).length)
        (configured providers equihash false))) :
    let blocks := inputs.map LocalSource.candidate
    let checker := attemptWith providers (c.generation + blocks.length) (configured providers equihash false)
    At (switchM (persistAttempt context spool failed checker) c [] blocks) s (fun out t =>
      out.failure = none ∧ out.progress = inputs.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max inputs.length 1 ∧ StateInvariant out.published.active.state ∧
      TreeFunded providers live .ready ⟨out.published.active,c.generation + inputs.length⟩ [] (job + inputs.length)
        (prefixNeed context equihash bytes selected route).spool t ∧
      (let quote := prefixMeasurement context equihash selected route
       ∃ balance, Debit quote.costs (capacity.spend
         (commandOverhead (pathBacking c.active) bytes (quote.rows.foldl rowCharge bytes))) inputs.length [] balance) ∧
      ∃ fresh, Suffix c.active fresh out.published.active ∧ fresh.map Edge.source = inputs ∧
        ∀ e ∈ fresh, LocalSource.Allowed sdk e.before e.source e.after ∧ Observed Concrete providers e) := by
  let blocks := inputs.map LocalSource.candidate
  let origin : ReplayOrigin := ⟨c,[],blocks,job,bytes,s⟩
  let measure := prefixMeasurement context equihash selected route
  let rows : CommandRows := ⟨measure.rows,[]⟩
  have step : CheckedDelivery (LocalLive (TreeFunded providers live) (rows.quota bytes) .ready)
      (fun input => LocalLive (TreeFunded providers live) (rows.quota bytes) (.checked input))
      (Ordinary sdk) (fun _ => True) origin.limit
      (attemptWith providers origin.limit (configured providers equihash false)) :=
    LocalDelivery.checked_from (selectedDelivery selected) concreteMeaning host (realizeOrdinary selected)
  have readback := checkedDelivery_configured (.ofStartup selected.startup) selected.startup.sprout step
  have checked := checkedDelivery_project (source := LocalSource.Allowed sdk) readback (fun proof => proof.1)
  have count : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job := by
    simpa only [blocks,List.length_map] using issuances
  refine (measured_cut (origin := origin) (rows := rows) (terminal := measure.terminal)
    (selectedDelivery selected) concreteMeaning host rfl (ordinary_route route) measure.quote checked
    initial count (overhead := commandOverhead (pathBacking c.active) bytes (measure.rows.foldl rowCharge bytes))
    (Nat.le_refl _) funded storage).weaken ?_
  rintro out t ⟨ok,count,state,_,generation,ready,fresh,suffix,original,seen⟩
  refine ⟨ok,?_,state,?_,invariant_of_suffix suffix parent (fun e mem => (seen e mem).2.1),
    ?_,?_,fresh,suffix,?_,seen⟩
  · simpa only [origin,blocks,List.length_map] using count
  · simpa only [origin,blocks,List.length_map] using generation
  · simpa only [ReplayOrigin.terminal, ReplayOrigin.limit, origin, blocks, List.length_map, rows, measure, prefixNeed,
      AttemptMeasurement.spool]
      using ready.1.1.1
  · obtain ⟨remaining,balance,debit,_,quote⟩ := ready.1.1.2
    have empty := quote.noCosts
    have issued : job + origin.blocks.length - origin.job = inputs.length := by simp [origin,blocks]
    exact ⟨balance,issued ▸ empty ▸ debit⟩
  · simpa [origin,blocks,Function.comp_def,LocalSource.candidate] using original

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
