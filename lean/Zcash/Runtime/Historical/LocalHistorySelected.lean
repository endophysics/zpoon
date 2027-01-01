import Zcash.Runtime.Historical.LocalHistoryReadback
import Zcash.Runtime.Historical.LocalHistoryQuote
import Zcash.Runtime.Historical.LocalSource

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open WorkerDocument
open Zcash.Runtime.Report
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood

private abbrev Concrete := WorkerLocalExecution.interpretations

private theorem selectedDelivery {sdk providers} (selected : LocalSource.StartupSelection sdk providers) :
    LocalDelivery.Selection LocalDecision.check sdk providers :=
  ⟨selected.startup,selected.script,selected.challenge,_,selected.sapling⟩

private theorem concreteMeaning : LocalDelivery.Meaning Concrete := ⟨rfl,rfl,rfl,rfl⟩

/-- Acceptance of the concrete local attempt on the exact candidate input.
The returned state transition, local producer observations and empty wire
schedule all refer to the same `Checked` value. -/
theorem one_attempt {sdk providers live equihash quota limit tail after s job bytes} {c : Controller} {input : Input}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (allowed : LocalSource.Allowed sdk c.active.state input after)
    (initial : LocalLive live quota .ready c (LocalSource.candidate input :: tail) job bytes s)
    (room : c.generation < limit) :
    At (attemptWith providers limit (configured providers equihash false) c (LocalSource.candidate input)) s
      (fun result t => ∃ ok : Checked c (LocalSource.candidate input), result = .ok ok ∧
        live (.checked (LocalSource.candidate input)) c tail (job + 1) bytes t ∧
        (install ok).active.state = after ∧ (install ok).generation = c.generation + 1 ∧
        providers.wireJobs (ok.result.receipts.map (·.job)) = [] ∧
        Observed Concrete providers (recorded ok)) := by
  obtain ⟨plan⟩ := allowed.localPlan selected equihash false
  let chosen := selectedDelivery selected
  obtain ⟨ok,t,ran,next,result,child,_,_⟩ :=
    LocalDelivery.attempt_exact chosen concreteMeaning host plan initial room
  have wire := LocalDelivery.wire_receipts chosen plan
  rw [← result] at wire
  exact ⟨_,t,ran,ok,rfl,next.1,child,rfl,wire,
    WorkerLocalExecution.configured_attempt (.ofStartup selected.startup) selected.startup.sprout ⟨s,t,ran⟩⟩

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

/-- The selected source, not a received verdict schedule, determines the
input spans, resolved prevout costs, proof jobs and logical parent backing.
The backend indexes the demand; no exchange must have been run. -/
noncomputable def measureOccurrence {sdk providers before input after}
    (selected : LocalSource.StartupSelection sdk providers) (source : LocalSource.Allowed sdk before input after)
    (backend : Backend Transport) (noteJob : Nat) : OccurrenceNeed :=
  occurrenceNeed Concrete backend noteJob (Classical.choice (source.localPlan selected false false))

theorem measureOccurrence_local {sdk providers before input after backend noteJob}
    (selected : LocalSource.StartupSelection sdk providers) (source : LocalSource.Allowed sdk before input after) :
    (measureOccurrence selected source backend noteJob).preparation.wire = 0 ∧
      (measureOccurrence selected source backend noteJob).historyRequests ≤ 2 * HistoryStaged.maxRounds :=
  occurrenceNeed_local _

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
    Nat := (prefixMeasurement context equihash selected route).rows.foldl rowCharge bytes

/-- A supplied checked cut admits every finite source itinerary under the
exact attempt-spool capacity derived from that itinerary. A generation or
output quota is not part of the validity relation. -/
theorem checked_prefix {sdk providers live equihash final s job bytes context spool failed capacity}
    {c : Controller} {inputs : List Input}
    (selected : LocalSource.StartupSelection sdk providers) (host : LocalDelivery.Host providers live)
    (parent : StateInvariant c.active.state)
    (route : Route (LocalSource.Allowed sdk) c.active.state (inputs.map LocalSource.candidate) final)
    (initial : live .ready c (inputs.map LocalSource.candidate) job bytes s)
    (issuances : inputs.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job)
    (funded : prefixNeed context equihash bytes selected route ≤ capacity)
    (storage : QuotedStorage live context spool failed capacity) :
    let blocks := inputs.map LocalSource.candidate
    let checker := attemptWith providers (c.generation + blocks.length) (configured providers equihash false)
    At (switchM (persistAttempt context spool failed checker) c [] blocks) s (fun out t =>
      out.failure = none ∧ out.progress = inputs.length ∧ out.published.active.state = final ∧
      out.published.generation = c.generation + max inputs.length 1 ∧ StateInvariant out.published.active.state ∧
      live .ready ⟨out.published.active,c.generation + inputs.length⟩ [] (job + inputs.length)
        (prefixNeed context equihash bytes selected route) t ∧
      ∃ fresh, Suffix c.active fresh out.published.active ∧ fresh.map Edge.source = inputs ∧
        ∀ e ∈ fresh, LocalSource.Allowed sdk e.before e.source e.after ∧ Observed Concrete providers e) := by
  let blocks := inputs.map LocalSource.candidate
  let origin : ReplayOrigin := ⟨c,[],blocks,job,bytes,s⟩
  let measure := prefixMeasurement context equihash selected route
  let rows : CommandRows := ⟨measure.rows,[]⟩
  have step : CheckedDelivery (LocalLive live (rows.quota bytes) .ready)
      (fun input => LocalLive live (rows.quota bytes) (.checked input)) (Ordinary sdk) (fun _ => True) origin.limit
      (attemptWith providers origin.limit (configured providers equihash false)) :=
    LocalDelivery.checked_from (selectedDelivery selected) concreteMeaning host (realizeOrdinary selected)
  have readback := checkedDelivery_configured (.ofStartup selected.startup) selected.startup.sprout step
  have checked := checkedDelivery_project (source := LocalSource.Allowed sdk) readback (fun proof => proof.1)
  have count : blocks.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound job := by
    simpa only [blocks,List.length_map] using issuances
  refine (measured_cut (origin := origin) (rows := rows) (terminal := measure.terminal)
    (selectedDelivery selected) concreteMeaning host rfl (ordinary_route route) measure.quote checked
    initial count funded storage).weaken ?_
  rintro out t ⟨ok,count,state,_,generation,ready,fresh,suffix,original,seen⟩
  refine ⟨ok,?_,state,?_,invariant_of_suffix suffix parent (fun e mem => (seen e mem).2.1),
    ?_,fresh,suffix,?_,seen⟩
  · simpa only [origin,blocks,List.length_map] using count
  · simpa only [origin,blocks,List.length_map] using generation
  · simpa only [ReplayOrigin.terminal, ReplayOrigin.limit, origin, blocks, List.length_map, rows, measure, prefixNeed]
      using ready.1.1.1
  · simpa [origin,blocks,Function.comp_def,LocalSource.candidate] using original

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
