import Zcash.Runtime.NU8SelectionSession
import Zcash.Runtime.NU8SelectionSessionHistory
import Zcash.Runtime.NU8SourceSupplyConcrete
import Zcash.Runtime.NU8SourceHistoricalDelivery
import Zcash.Runtime.NU8SourceHistoricalFinish
import Zcash.Runtime.Historical.LocalOriginalFailuresAction
import Zcash.Runtime.NU8AcceptanceSessionLocal

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)
open Zcash.Experimental.NU8.Selection.LiveBook (Call)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication
open ReportRefinement (AttemptCut)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical hiding State

/-- Pinned local interpretations and the immutable selected checker. The
attempt spool and its capacity are intentionally not part of this profile. -/
structure LocalSelectorProfile (m : Meaning) (e : Endpoint) where
  sdk : JoinSplitPlan.Ed25519Deployment
  sapling : SaplingGroth16.Keys
  phgr : PHGR.SelectedKey
  groth : Groth16.SelectedSproutKey
  historical : SourceHistorical.LocalProfile m e.historical sdk sapling phgr groth
  modern : NU8SourceSupply.LocalProfile e.providers Ironwood.LocalDecision.check
  action : e.action = some Ironwood.LocalDecision.check
  meanings : NU8SourceOperating.ConcreteMeanings m

abbrev LocalSelectorProfile.authorization {m e} (_ : LocalSelectorProfile m e) :
    NU8SourceSupply.ActionRules m Ironwood.LocalDecision.check := .concrete m

/-- Select the concrete primitive interpretation of the same installed
Sapling keys and the immutable local Action checker. -/
def LocalSelectorProfile.concrete {e : Endpoint} {sdk sapling phgr groth residual}
    (modern : NU8SourceSupply.LocalProfile e.providers Ironwood.LocalDecision.check)
    (historical : SourceHistorical.LocalProfile (NU8SourceSupply.concreteMeaning modern.keys residual)
      e.historical sdk sapling phgr groth)
    (action : e.action = some Ironwood.LocalDecision.check) :
    LocalSelectorProfile (NU8SourceSupply.concreteMeaning modern.keys residual) e :=
  ⟨sdk,sapling,phgr,groth,historical,modern,action,NU8SourceSupply.concreteMeaning.operations modern.keys residual⟩

/-- Each command opens its own spool, not a new verification profile. -/
def LocalSelectorProfile.withAttempts {m e} (profile : LocalSelectorProfile m e) (spool : Report.Attempts) :
    LocalSelectorProfile m {e with attempts := spool} :=
  ⟨profile.sdk,profile.sapling,profile.phgr,profile.groth,profile.historical,profile.modern,profile.action,profile.meanings⟩

private theorem historicalWitness {m e parent raw scope sprout completion child}
    (profile : LocalSelectorProfile m e)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      parent raw scope sprout completion child) :
    ∃ result, result.completion = completion ∧ result.after = child ∧
      SourceHistorical.Allowed m profile.sdk profile.sapling profile.phgr profile.groth
        ⟨⟨parent,[]⟩,0⟩ ⟨raw,[]⟩ scope result :=
  edge.allowed profile.historical profile.meanings.recovery

/-- Canonical historical source representation at an original parent.
The equality proof works with only parent state and original input;
neither the issuance number nor the controller's record stack is an
input to this source computation. -/
noncomputable def LocalSelectorProfile.historicalResult {m e parent raw scope sprout completion child}
    (profile : LocalSelectorProfile m e)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      parent raw scope sprout completion child) : MixedBlockValidation.Accepted :=
  (historicalWitness profile edge).choose

theorem LocalSelectorProfile.historicalResult_spec {m e parent raw scope sprout completion child}
    (profile : LocalSelectorProfile m e)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      parent raw scope sprout completion child) :
    (profile.historicalResult edge).completion = completion ∧ (profile.historicalResult edge).after = child := by
  obtain ⟨folded,after,_⟩ := (historicalWitness profile edge).choose_spec
  exact ⟨folded,after⟩

noncomputable def LocalSelectorProfile.recipeAt {m e parent raw scope sprout completion child}
    (profile : LocalSelectorProfile m e)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      parent raw scope sprout completion child) : Recipe :=
  let result := profile.historicalResult edge
  .historical (.actionFull true) result.checked.scope result.receipts true

theorem LocalSelectorProfile.recipeAt_withAttempts {m e parent raw scope sprout completion child}
    (profile : LocalSelectorProfile m e) (spool : Report.Attempts)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      parent raw scope sprout completion child) :
    (profile.withAttempts spool).recipeAt edge = profile.recipeAt edge := rfl

/-- Reissue the source result at any actual controller with this parent
state. Only the executable lower boundary attaches the real generation
and retained pre-history to its resulting historical check. -/
theorem LocalSelectorProfile.historicalAllowed {m e scope sprout completion child}
    {c : Branch.Controller} {x : Branch.Candidate}
    (profile : LocalSelectorProfile m e)
    (edge : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
      c.active.state x.source scope sprout completion child)
    (empty : x.receipts = []) :
    SourceHistorical.Allowed m profile.sdk profile.sapling profile.phgr profile.groth c x scope
      (profile.historicalResult edge) := by
  have source := (historicalWitness profile edge).choose_spec.2.2
  exact ⟨source.core,empty,source.sapling,source.action,source.joinsplit,source.state,source.finish⟩

private theorem LocalSelectorProfile.sprout {m e} (profile : LocalSelectorProfile m e) : e.localSprout = true := by
  simp [Endpoint.localSprout,profile.historical.execution]

private theorem LocalSelectorProfile.receipt {m e} (profile : LocalSelectorProfile m e) :
    e.receiptMode = .actionFull true := by
  simpa only [Endpoint.receiptMode,profile.sprout,↓reduceIte,profile.action,Option.map_some,SourceHistorical.policy]
    using profile.historical.receiptMode

/-- The selected charged case supplies the real scoped retirement frame,
not an assertion that the eventual output rows are paid. Individual and
strict deterministic checks need no owner budget for a conditional row. -/
inductive SelectorLocalPayment (e : Endpoint) (deterministic : Prop) (paid : OwnedEntry → Prop)
    (book : Book) (budget : Nat) (c : Controller) (x : Request) (s : World) : Prop where
  | clean (selected : deterministic)
  | charged (d : Deployment) (log : IO.Ref (Array Json)) (providers : e.providers = d.providers)
      (meaning : ∀ entry, d.Paid entry → paid entry)
      (retirement : ∀ {out t}
        (ran : (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ (some Ironwood.LocalDecision.check)
          e.attempts book).modern c.session (modernScope c x) s = .ok (.ok out) t),
        ActionCallRetirement d ⟨e.historical,log,e.memo,budget⟩ Ironwood.LocalDecision.check e.attempts book
          (.modern c.session (modernScope c x) out) s t ran)

theorem SelectorLocalPayment.paid {e : Endpoint} {m deterministic paid live budget s price i}
    {recipes : SourcePlan} {book : Book} {c : Controller} {x : Request}
    {effects : NU8AttemptCapacity.Effects e.providers live} {host : Vector}
    (profile : LocalSelectorProfile m e)
    (source : NU8SourceSupply.SourceCandidate m profile.modern profile.authorization
      c.active.image.phase.view c.generation x.block.source i)
    (ranked : recipes x.rank = .modern (coordinates i))
    (services : NU8SourceOperating.Selection.RecordedServices (live := live) effects.refs e Ironwood.LocalDecision.check
      m deterministic (book.current.generation + budget) (host .attemptSpoolBytes) c x s i price)
    (initial : live s) (room : c.generation < book.current.generation + budget) (funded : Covers host price)
    (payment : SelectorLocalPayment e deterministic paid book budget c x s) :
    ∀ out t, (e.validators (book.current.generation + budget)).modern c.session (modernScope c x) s =
      .ok (.ok out) t → ∀ entry ∈ out.assurance.entries, paid entry := by
  intro out t ran
  cases payment with
  | clean chosen =>
    obtain ⟨_,_,_,ready⟩ := NU8SourceOperating.Selection.recorded_complete profile.modern source ranked
      effects services initial room funded
    obtain ⟨_,_,observed,_,result,rfl,_,_,_,clean⟩ := ready
    have same := Except.ok.inj (EST.Out.ok.inj (observed.symm.trans ran)).1
    rw [← same]
    simp [clean chosen]
  | charged d log providers meaning retirement =>
    exact fun entry h => meaning entry (recorded_local_modern_paid (log := log) (oldBook := book)
      (budget := budget) (c := c) (x := x) providers profile.action ran retirement entry h)

open NU8SourceOperating in
/-- Resource and owner effects on the genuine reached worker, before any
local producer or authorization collector runs. -/
inductive LocalSelectorLane {live : World → Prop} (refs : NU8AttemptCapacity.References live)
    (p : NU8Acceptance.Providers) (m : Meaning) (deterministic : Prop) (q : Scope)
    (x : Prescription) (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) (s : World) : Vector → Prop where
  | individual (host : ∀ u, ModernStart s u →
      IndividualHost refs p Ironwood.LocalDecision.check m q x session job plan r u) :
      LocalSelectorLane refs p m deterministic q x session job plan r s
        (workerShieldedNeed p (some Ironwood.LocalDecision.check) session plan r)
  | batch {h mode lock extra} (audit : deterministic → mode = .strict)
      (host : ∀ u, ModernStart s u →
        BatchHostAt refs p Ironwood.LocalDecision.check h mode lock m q x session job plan r u)
      (room : ∀ u, ModernStart s u →
        LocalBatchRoom live p h mode lock Ironwood.LocalDecision.check session q x plan r u job extra) :
      LocalSelectorLane refs p m deterministic q x session job plan r s extra

structure LocalSelectorModernTurns {live : World → Prop} (refs : NU8AttemptCapacity.References live)
    (e : Endpoint) (m : Meaning) (deterministic : Prop) (limit diskBytes : Nat)
    (c : Controller) (x : Request) (s : World) (i : SourceHistory.Input) (price : Vector) : Prop where
  sessionWidth : c.session < 2 ^ 64
  pedersen : NU8AttemptCapacity.Profile e.providers (modernScope c x)
  effects : ∀ trees mmr plan original r,
    SourceHistory.Canonical m c.active.image.phase.view c.generation x.block.source i trees mmr →
    NU8SelectedEvidence.Selected m e.providers.localSapling (some Ironwood.LocalDecision.check)
      c.session (modernScope c x) (i.fill trees mmr) plan e.providers.scripts.pq.identity original r →
    ∃ job cut width extra,
      price = serial (workerBaseNeed m c.active.image.phase.view c.generation x.block.source i e.providers
        (some Ironwood.LocalDecision.check) c.session job plan r) (serial (spoolRowNeed cut width) extra) ∧
      SpoolSupply live e.attempts (modernPreparation e.historical e.providers (some Ironwood.LocalDecision.check)
        e.memo limit c.session (modernScope c x)) s cut width diskBytes ∧
      LocalSelectorLane refs e.providers m deterministic (modernScope c x) (i.fill trees mmr)
        c.session job plan r s extra

theorem LocalSelectorModernTurns.lower {live refs e m deterministic limit disk c x s i price}
    (turns : LocalSelectorModernTurns (live := live) refs e m deterministic limit disk c x s i price)
    (profile : LocalSelectorProfile m e) :
    NU8SourceOperating.Selection.RecordedServices refs e Ironwood.LocalDecision.check m deterministic limit disk c x s i price := by
  refine ⟨profile.action,turns.sessionWidth,turns.pedersen,?_⟩
  intro trees mmr plan original r canonical realization selected
  obtain ⟨job,cut,width,extra,price,spool,mode⟩ := turns.effects trees mmr plan original r canonical selected
  refine ⟨job,cut,width,extra,price,spool,?_⟩
  cases mode with
  | individual host =>
    exact NU8SourceOperating.individualServices profile.modern profile.meanings selected host
  | batch audit host room =>
    exact NU8SourceOperating.batchServices profile.modern profile.meanings selected realization audit host room

/-- A valid original occurrence over one fixed session profile. These are
source rules and host provisions, neither `EdgeSupply` nor a successful
checker or collector assertion. -/
inductive LocalSelectorCandidate (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (profile : LocalSelectorProfile m e) (deterministic : Prop) {live : World → Prop}
    (effects : NU8AttemptCapacity.Effects e.providers live) (host : Vector) (book : Book)
    (budget : Nat) (paid : OwnedEntry → Prop) (c : Controller) (x : Request) (s : World) : Vector → Prop where
  | historical {scope sprout completion child cut width work}
      (lane : route c.active.image = .ok .historical)
      (empty : x.block.receipts = [])
      (valid : SourceHistorical.OriginalEdge profile.sdk profile.sapling profile.phgr profile.groth
        (historicalParent c).active.state x.block.source scope sprout completion child)
      (indexed : recipes x.rank = profile.recipeAt valid)
      (turns : SourceHistorical.EdgeTurns e (book.current.generation + budget) c x s live cut width
        (host .attemptSpoolBytes))
      (bounds : SourceHistorical.StagedBounds x.block.source)
      (reserve : ∀ tag, Covers work (HistoricalWork.edge m.sha (.local profile.sdk) tag
        ⟨c.generation+1,x.block.source,(historicalParent c).active.state,profile.historicalResult valid⟩)) :
      LocalSelectorCandidate e m recipes profile deterministic effects host book budget paid c x s
        (historicalEdgeNeed x cut width work)
  | modern {i price}
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (valid : NU8SourceSupply.SourceCandidate m profile.modern profile.authorization
        c.active.image.phase.view c.generation x.block.source i)
      (indexed : recipes x.rank = .modern (coordinates i))
      (turns : LocalSelectorModernTurns effects.refs e m deterministic (book.current.generation + budget)
        (host .attemptSpoolBytes) c x s i price)
      (payment : SelectorLocalPayment e deterministic paid book budget c x s) :
      LocalSelectorCandidate e m recipes profile deterministic effects host book budget paid c x s price

/-- Lower one valid candidate into the retained selector and derive that
its real check succeeds at adequate resources. -/
theorem LocalSelectorCandidate.checked {e m recipes profile deterministic live effects host book budget paid c x s price root}
    (source : LocalSelectorCandidate e m recipes profile deterministic (live := live) effects host book budget paid c x s price)
    (room : c.generation < book.current.generation + budget) (funded : Covers host price) (initial : live s) :
    SelectorEdgeSupply e m recipes deterministic effects host (book.current.generation + budget) paid c x s price ∧
      At (checkM (e.validators (book.current.generation + budget)) c x) s
        (fun r t => live t ∧ ∃ ok, r = .ok ok ∧ SelectorEdgeOutcome m recipes root paid r) := by
  cases source with
  | historical lane empty valid indexed turns bounds reserve =>
    have edge := SourceHistorical.rankedEdge profile.historical profile.action
      (profile.historicalAllowed valid empty) indexed turns bounds reserve
    rw [← profile.receipt,← profile.sprout] at edge
    have outer := SelectorEdgeSupply.historical (paid := paid) (deterministic := deterministic) (effects := effects)
      lane room edge
    have success := historical_step (v := e.validators (book.current.generation + budget))
      (p := fun _ _ => True) lane
      ((historical_delivery m e _ effects.refs c x s _ _ edge initial room funded).weaken
        fun _ _ ⟨_,out,ran,_⟩ => ⟨out,ran,trivial⟩)
    exact ⟨outer,((outer.run (root := root) funded initial).unique success).weaken fun _ _
      ⟨⟨alive,step⟩,ok,_,got,_,_⟩ => ⟨alive,ok,got,step⟩⟩
  | modern lane empty valid indexed turns payment =>
    have services := turns.lower profile
    obtain ⟨_,_,_,edge⟩ := NU8SourceOperating.Selection.edgeSupply profile.modern valid indexed services
    have mode := profile.action.symm ▸ profile.modern.actionMode
    have outer := SelectorEdgeSupply.modern lane empty room profile.modern.ready profile.modern.noConflict mode edge
      (payment.paid profile valid indexed services initial room funded)
    have success := modern_step (v := e.validators (book.current.generation + budget)) (p := fun _ _ => True) lane empty
      ((delivered_modern profile.modern.ready profile.modern.noConflict mode effects c x s price _ edge initial room funded).weaken
        fun _ _ ⟨_,out,ran,_⟩ => ⟨out,ran,trivial⟩)
    exact ⟨outer,((outer.run (root := root) funded initial).unique success).weaken fun _ _
      ⟨⟨alive,step⟩,ok,_,got,_,_⟩ => ⟨alive,ok,got,step⟩⟩

/-- A historical quota guard still makes an attempt record. Its spool
service and source-fingerprint tariff are not modern quota preflight. -/
structure LocalSelectorHistoricalQuota (e : Endpoint) {live : World → Prop}
    (limit : Nat) (c : Controller) (x : Request) (s : World) (disk : Nat) where
  cut : AttemptCut
  width : Nat
  lane : route c.active.image = .ok .historical
  short : limit ≤ c.generation
  trace : FreshTraceRead live s
  spool : SpoolSupply live e.attempts
    (historicalPreparation e.historical e.providers e.action e.memo limit c.session (historicalParent c) x.block)
    s cut width disk

def LocalSelectorHistoricalQuota.need {e live limit c x s disk}
    (quota : LocalSelectorHistoricalQuota e (live := live) limit c x s disk) : Vector :=
  historicalQuotaNeed x quota.cut quota.width

theorem LocalSelectorHistoricalQuota.run {e m live limit c x s} {host : Vector}
    (quota : LocalSelectorHistoricalQuota e (live := live) limit c x s (host .attemptSpoolBytes))
    (profile : LocalSelectorProfile m e) (refs : NU8AttemptCapacity.References live)
    (cover : Covers host quota.need) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error (.historical .attemptBudget) ∧ SelectorStopCause.Reached e limit c x s t .historicalQuota) := by
  obtain ⟨_,u,ran,alive,rfl,recorded⟩ :=
    reached_historical_quota profile.historical.execution refs quota.trace quota.short initial
      (quota.spool.modern (cover.trans (left _ _)))
  exact ⟨_,u,selector_historical_refuses quota.lane ran,alive,rfl,.historicalQuota quota.lane quota.short recorded⟩

/-- The selected historical Action refusal is a preauthorization failure,
    with a reached issuer and diagnostic append but no residual proof work. -/
structure LocalHistoricalActionStop (e : Endpoint) (live : World → Prop) (limit : Nat)
    (c : Controller) (x : Request) (s : World) (disk : Nat) (m : Meaning)
    (why : Ironwood.LocalAuthorization.Error) where
  cut : AttemptCut
  width : Nat
  config : ExecutionConfig
  scope : MixedBlockValidation.Prepared
  lane : route c.active.image = .ok .historical
  room : c.generation < limit
  input : HistoricalPrepare.Inputs m.sha (historicalParent c).active.state
    ⟨x.block.source.raw,0,x.block.source.raw.size⟩ x.block.source.receivedAt scope
  sprout : ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready
  source : BranchProbe.LocalOriginalFailuresAction.Failure scope why
  selected : HistoricalLocalMode m e.historical config (NU8Acceptance.historicalAction Ironwood.LocalDecision.check)
  supported : config.supportsEra scope.prepared.era = true
  allocate : ∀ t, (∃ rows, (IO.mkRef (#[] : Array Lean.Json) : IO (IO.Ref (Array Lean.Json))) s = .ok rows t) →
    live t → HistoricalLocalBackendTurns e.historical live t
  bounds : SourceHistorical.StagedBounds x.block.source
  spool : SpoolSupply live e.attempts
    (historicalPreparation e.historical e.providers e.action e.memo limit c.session (historicalParent c) x.block)
    s cut width disk

def LocalHistoricalActionStop.need {e live limit c x s disk m why}
    (stop : LocalHistoricalActionStop e live limit c x s disk m why) : Vector :=
  historicalQuotaNeed x stop.cut stop.width

def LocalHistoricalActionStop.cause {e live limit c x s disk m why}
    (stop : LocalHistoricalActionStop e live limit c x s disk m why) : SelectorStopCause :=
  .historicalAction Ironwood.LocalDecision.check stop.scope (BranchProbe.LocalOriginalFailuresAction.AtSite stop.scope) why

theorem LocalHistoricalActionStop.run {e live limit c x s m why profileMeaning} {host : Vector}
    (stop : LocalHistoricalActionStop e live limit c x s (host .attemptSpoolBytes) m why)
    (profile : LocalSelectorProfile profileMeaning e) (refs : NU8AttemptCapacity.References live)
    (cover : Covers host stop.need) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error (.historical (.localAction why)) ∧ stop.cause.Reached e limit c x s t) := by
  have source : SourceHistorical.ActionRefusal m (historicalParent c) x.block Ironwood.LocalDecision.check stop.scope
      (BranchProbe.LocalOriginalFailuresAction.AtSite stop.scope) why :=
    ⟨stop.input,stop.sprout,stop.source,fun bad => bad.occurrence_error⟩
  have prepared := prepared_local_historical (p := e.providers) (action := e.action) (memo := e.memo)
    (budget := limit) (session := c.session) (c := historicalParent c) (x := x.block)
    (post := fun result => result = .error (.localAction why))
    stop.selected.execution refs (fun t trace alive => by
      rw [profile.action]
      exact source.attempt stop.selected stop.supported (stop.allocate t trace alive)
        (fun _ ran => stop.bounds.forPlan ran) stop.room) initial
  have selected := reached_historical (post := fun result => result = .error (.localAction why))
    prepared (stop.spool.modern (cover.trans (left _ _)))
  obtain ⟨_,u,ran,alive,rfl⟩ := selected
  have actual : (e.validators limit).historical c.session (historicalParent c) x.block s =
      .ok (.error (.localAction why)) u := ran
  exact ⟨_,u,selector_historical_refuses stop.lane actual,alive,rfl,.historicalAction stop.lane source⟩

/-- Lifetime exhaustion occurs inside the admitted selected batch, not at
    the generation guard. Its staged supplier selects an actually short
    owner on the original schedule; the row still has to be spooled. -/
structure LocalSelectorOwnerQuota (e : Endpoint) (live : World → Prop)
    (limit : Nat) (c : Controller) (x : Request) (s : World) (disk : Nat)
    (requested available issued : Nat) where
  cut : AttemptCut
  width : Nat
  lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern
  empty : x.block.receipts.isEmpty = true
  room : c.generation < limit
  services : ∀ u, ModernStart s u → live u →
    NU8AcceptanceSession.OwnerQuotaWorkerServices e.providers Ironwood.LocalDecision.check (modernScope c x)
      c.session live u (NU8BatchOwner.lifetimeQuota requested available issued)
  spool : SpoolSupply live e.attempts
    (modernPreparation e.historical e.providers e.action e.memo limit c.session (modernScope c x)) s cut width disk

def LocalSelectorOwnerQuota.need {e live limit c x s disk requested available issued}
    (stop : LocalSelectorOwnerQuota e live limit c x s disk requested available issued) : Vector :=
  schedule [selectorEarlyWork (modernScope c x),selectorDiagnosticNeed x.block.source.raw,spoolRowNeed stop.cut stop.width]

theorem LocalSelectorOwnerQuota.run {e m live limit c x s requested available issued} {host : Vector}
    (stop : LocalSelectorOwnerQuota e live limit c x s (host .attemptSpoolBytes) requested available issued)
    (profile : LocalSelectorProfile m e) (effects : NU8AttemptCapacity.Effects e.providers live)
    (cover : Covers host stop.need) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error (SelectorStopCause.ownerQuota requested available issued).reason ∧
        (SelectorStopCause.ownerQuota requested available issued).Reached e limit c x s t) := by
  let why := NU8BatchOwner.lifetimeQuota requested available issued
  let reached := ∃ u, ModernStart s u ∧ live u ∧
    NU8AcceptanceSession.OwnerQuotaWorkerServices e.providers Ironwood.LocalDecision.check (modernScope c x) c.session live u why
  have pq : e.providers.scripts.pq.mode.localHash = true := by
    simp [profile.modern.pq_eq,V7PQ.VerifyMode.localHash]
  have room : (modernScope c x).input.job < limit := stop.room
  have prepared := selector_prepare_local (old := e.historical) (action := e.action) (memo := e.memo)
    (session := c.session) (post := fun result => result = .error why ∧ reached) room pq effects.refs
    (fun rows extra u started alive outputs => by
      rw [profile.action]
      have work := stop.services u started alive
      exact (NU8AcceptanceSession.owner_quota_worker profile.modern effects work outputs alive).weaken
        (fun _ _ ⟨hl,declined⟩ => ⟨hl,declined,u,started,alive,work⟩)) initial
  obtain ⟨_,u,ran,alive,failed,entered⟩ := reached_modern (post := fun result => result = .error why ∧ reached)
    room prepared (stop.spool.modern (cover.trans (schedule_member (by simp))))
  rw [failed] at ran
  have actual : (e.validators limit).modern c.session (modernScope c x) s = .ok (.error why) u := ran
  exact ⟨_,u,selector_modern_refuses stop.lane stop.empty actual,alive,rfl,
    .ownerQuota stop.lane stop.empty profile.action entered⟩

/-- Stops on the selected route. Preflight refusals issue no modern
    checker; the historical branches include their mandatory diagnostic. -/
inductive LocalSelectorStop (e : Endpoint) (live : World → Prop) (limit : Nat)
    (c : Controller) (x : Request) (s : World) (disk : Nat) : Vector → SelectorStopCause → Prop where
  | route {reason} (bad : route c.active.image = .error reason) :
      LocalSelectorStop e live limit c x s disk zero (.route reason)
  | quota (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (short : limit ≤ c.generation) :
      LocalSelectorStop e live limit c x s disk zero (.modernQuota (modernScope c x).input.job limit)
  | historicalQuota (quota : LocalSelectorHistoricalQuota e (live := live) limit c x s disk) :
      LocalSelectorStop e live limit c x s disk quota.need .historicalQuota
  | ownerQuota {requested available issued : Nat}
      (stop : LocalSelectorOwnerQuota e live limit c x s disk requested available issued) :
      LocalSelectorStop e live limit c x s disk stop.need (.ownerQuota requested available issued)
  | historicalAction {m why} (stop : LocalHistoricalActionStop e live limit c x s disk m why) :
      LocalSelectorStop e live limit c x s disk stop.need stop.cause

theorem LocalSelectorStop.run {e m live limit c x s price cause} {host : Vector}
    (stop : LocalSelectorStop e live limit c x s (host .attemptSpoolBytes) price cause)
    (profile : LocalSelectorProfile m e) (effects : NU8AttemptCapacity.Effects e.providers live)
    (cover : Covers host price) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error cause.reason ∧ cause.Reached e limit c x s t) := by
  cases stop with
  | route bad => exact ⟨_,s,selector_route_refuses bad,initial,rfl,.route bad⟩
  | quota lane empty short =>
    have noCheck : (e.validators limit).modern c.session (modernScope c x) s =
        .ok (.error (attemptQuota (modernScope c x).input.job limit)) s :=
      modern_attempt_refused (old := e.historical) (p := e.providers) (memo := e.memo)
        (action := e.action) (attempts := e.attempts) (session := c.session) (q := modernScope c x) s short
    exact ⟨_,s,selector_modern_refuses lane empty noCheck,initial,rfl,.modernQuota lane short⟩
  | historicalQuota quota => exact quota.run profile effects.refs cover initial
  | historicalAction stop => exact stop.run profile effects.refs cover initial
  | ownerQuota stop => exact stop.run profile effects cover initial

/-- An original candidate can fail its independent admission/economic/header
rules inside the selected worker. Its exact diagnostic row is appended
before the selector reports the corresponding refusal. -/
structure LocalSelectorRejection (e : Endpoint) {live : World → Prop}
    (effects : NU8AttemptCapacity.Effects e.providers live)
    (limit : Nat) (c : Controller) (x : Request) (s : World) (disk : Nat) where
  why : Acceptance.Failure
  cut : AttemptCut
  width : Nat
  lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern
  empty : x.block.receipts.isEmpty = true
  room : c.generation < limit
  source : NU8AcceptanceSession.EarlyRefusal (modernScope c x) why
  pedersen : NU8AttemptCapacity.Profile e.providers (modernScope c x)
  mode : ∀ u, ModernStart s u → live u →
    NU8AcceptanceSession.EarlyMode e.providers Ironwood.LocalDecision.check (modernScope c x) c.session live u
  milestone : ∀ (a : NU8AttemptCapacity.Setup) rows stage,
    Service live ((a.backend e.providers (some Ironwood.LocalDecision.check) c.session rows).milestone stage) ()
  close : NU8AttemptCapacity.Live live (NU8AttemptCapacity.closeRefused e.providers)
  spool : SpoolSupply live e.attempts
    (modernPreparation e.historical e.providers e.action e.memo limit c.session (modernScope c x)) s cut width disk

def LocalSelectorRejection.need {e live effects limit c x s disk}
    (reject : LocalSelectorRejection e (live := live) effects limit c x s disk) : Vector :=
  schedule [selectorEarlyWork (modernScope c x),selectorDiagnosticNeed x.block.source.raw,
    spoolRowNeed reject.cut reject.width]

theorem LocalSelectorRejection.coversPreparation {e live effects limit c x s disk host}
    (reject : LocalSelectorRejection e (live := live) effects limit c x s disk)
    (cover : Covers host reject.need) (supported : Supported (modernScope c x))
    (unit : Resources.Attempt.UnitOfWork) :
    (Resources.Attempt.prepare Digest.sha (modernScope c x)).spent unit ≤ host (.work unit) :=
  selectorEarlyWork_preparation supported (cover.trans (schedule_member (by simp))) unit

private theorem earlyCause {e limit c x s t why}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (source : NU8AcceptanceSession.EarlyRefusal (modernScope c x) why) :
    (SelectorStopCause.early why).Reached e limit c x s t := by
  apply SelectorStopCause.Reached.early lane empty
  cases source with
  | outside outside => exact .inl ⟨outside,rfl⟩
  | economics supported refused => exact .inr (.inl ⟨supported,refused⟩)
  | header supported staged refused => exact .inr (.inr ⟨supported,_,staged,refused⟩)

theorem LocalSelectorRejection.run {e m live effects limit c x s} {host : Vector}
    (reject : LocalSelectorRejection e (live := live) effects limit c x s (host .attemptSpoolBytes))
    (profile : LocalSelectorProfile m e)
    (cover : Covers host reject.need) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error (.modern reject.why) ∧ (.early reject.why : SelectorStopCause).Reached e limit c x s t) := by
  have pq : e.providers.scripts.pq.mode.localHash = true := by
    simp [profile.modern.pq_eq,V7PQ.VerifyMode.localHash]
  have room : (modernScope c x).input.job < limit := reject.room
  have prepared : At (modernPreparation e.historical e.providers e.action e.memo limit c.session (modernScope c x)) s
      (fun paired t => live t ∧ paired.1 = .error reject.why) := by
    apply selector_prepare_local (old := e.historical) (action := e.action) (memo := e.memo)
      (session := c.session) (post := fun result => result = .error reject.why) room pq effects.refs ?_ initial
    intro rows extra u started alive outputs
    rw [profile.action]
    exact reject.source.worker profile.modern effects reject.pedersen (reject.mode u started alive)
      reject.milestone reject.close outputs alive
  have selected := reached_modern (post := fun result => result = .error reject.why)
    room prepared (reject.spool.modern (cover.trans (schedule_member (by simp))))
  obtain ⟨result,u,ran,alive,failed⟩ := selected
  rw [failed] at ran
  have actual : (e.validators limit).modern c.session (modernScope c x) s =
      .ok (.error reject.why) u := ran
  exact ⟨_,u,selector_modern_refuses reject.lane reject.empty actual,alive,rfl,
    earlyCause reject.lane reject.empty reject.source⟩

/-- Failed authorization/finalization uses the reached worker services
    and mandatory record append. The measured selector reserve below is
    for the original preparation and diagnostics, not a successor. -/
structure LocalSelectorLateRejection (e : Endpoint) (m : Meaning) (live : World → Prop)
    (limit : Nat) (c : Controller) (x : Request) (s : World) (disk : Nat) where
  why : Acceptance.Failure
  cut : AttemptCut
  width : Nat
  lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern
  empty : x.block.receipts.isEmpty = true
  room : c.generation < limit
  authority : NU8AcceptanceSession.LateAuthority
  selected : authority.Selected e.providers Ironwood.LocalDecision.check
  interprets : authority.Interprets m
  source : NU8AcceptanceSession.LateRefusal authority (modernScope c x) why
  services : ∀ u, ModernStart s u → live u →
    NU8AcceptanceSession.LateWorkerServices e.providers Ironwood.LocalDecision.check (modernScope c x)
      c.session live u why
  spool : SpoolSupply live e.attempts
    (modernPreparation e.historical e.providers e.action e.memo limit c.session (modernScope c x)) s cut width disk

def LocalSelectorLateRejection.need {e m live limit c x s disk}
    (reject : LocalSelectorLateRejection e m live limit c x s disk) : Vector :=
  schedule [selectorEarlyWork (modernScope c x),selectorDiagnosticNeed x.block.source.raw,
    spoolRowNeed reject.cut reject.width]

theorem LocalSelectorLateRejection.run {e m live limit c x s} {host : Vector}
    (reject : LocalSelectorLateRejection e m live limit c x s (host .attemptSpoolBytes))
    (profile : LocalSelectorProfile m e) (effects : NU8AttemptCapacity.Effects e.providers live)
    (cover : Covers host reject.need) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error (.modern reject.why) ∧
        (.late m reject.authority reject.why : SelectorStopCause).Reached e limit c x s t) := by
  have pq : e.providers.scripts.pq.mode.localHash = true := by
    simp [profile.modern.pq_eq,V7PQ.VerifyMode.localHash]
  have room : (modernScope c x).input.job < limit := reject.room
  have prepared : At (modernPreparation e.historical e.providers e.action e.memo limit c.session (modernScope c x)) s
      (fun paired t => live t ∧ paired.1 = .error reject.why) := by
    apply selector_prepare_local (old := e.historical) (action := e.action) (memo := e.memo)
      (session := c.session) (post := fun result => result = .error reject.why) room pq effects.refs ?_ initial
    intro rows extra u started alive outputs
    rw [profile.action]
    exact reject.source.worker profile.modern reject.selected effects (reject.services u started alive) outputs alive
  have selected := reached_modern (post := fun result => result = .error reject.why)
    room prepared (reject.spool.modern (cover.trans (schedule_member (by simp))))
  obtain ⟨result,u,ran,alive,failed⟩ := selected
  rw [failed] at ran
  have actual : (e.validators limit).modern c.session (modernScope c x) s =
      .ok (.error reject.why) u := ran
  exact ⟨_,u,selector_modern_refuses reject.lane reject.empty actual,alive,rfl,
    .late reject.lane reject.empty profile.action reject.selected reject.interprets reject.source⟩

inductive LocalSelectorIntent where
  | complete
  | interrupted (cause : SelectorStopCause) (progress : Nat)

def LocalSelectorIntent.advance : LocalSelectorIntent → LocalSelectorIntent
  | .complete => .complete
  | .interrupted cause progress => .interrupted cause (progress+1)

/-- A finite private suffix indexed by its source intent and expected
private progress, not by a return from replay. A valid tail continues at
the actual checked predecessor. A refusal has no tail service. -/
inductive LocalSelectorSuffix (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (profile : LocalSelectorProfile m e) (deterministic : Prop) {live : World → Prop}
    (effects : NU8AttemptCapacity.Effects e.providers live) (host : Vector) (book : Book)
    (budget : Nat) (paid : OwnedEntry → Prop) (root : Branch.Path) :
    Controller → List Request → World → Vector → LocalSelectorIntent → Prop where
  | done : LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root c [] s zero .complete
  | halt (stop : LocalSelectorStop e live (book.current.generation + budget) c x s
      (host .attemptSpoolBytes) price cause) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
        c (x :: xs) s (serial price zero) (.interrupted cause 0)
  | reject (reason : LocalSelectorRejection e effects (book.current.generation + budget) c x s (host .attemptSpoolBytes)) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
        c (x :: xs) s (serial reason.need zero) (.interrupted (.early reason.why) 0)
  | rejectLate (reason : LocalSelectorLateRejection e m live (book.current.generation + budget) c x s
      (host .attemptSpoolBytes)) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
        c (x :: xs) s (serial reason.need zero) (.interrupted (.late m reason.authority reason.why) 0)
  | next {c x xs s price envelope good}
      (source : LocalSelectorCandidate e m recipes profile deterministic effects host book budget paid c x s price)
      (room : c.generation < book.current.generation + budget)
      (cost : Checked c x → World → Vector) (bound : ∀ ok t, Covers envelope (cost ok t))
      (later : ∀ ok t, checkM (e.validators (book.current.generation + budget)) c x s = .ok (.ok ok) t →
        RetainedPath m recipes root paid c.session (install ok).active → live t →
        LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
          (install ok) xs t (cost ok t) good) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root c (x :: xs) s
        (serial price envelope) good.advance

private theorem stoppedNoChild {e : Endpoint} {limit c x s reason} {live : World → Prop}
    (refused : At (checkM (e.validators limit) c x) s (fun r t => live t ∧ r = .error reason))
    {ok : Checked c x} {t} (ran : checkM (e.validators limit) c x s = .ok (.ok ok) t) : False := by
  obtain ⟨_,_,checked,_,rfl⟩ := refused
  cases (EST.Out.ok.inj (checked.symm.trans ran)).1

/-- Source constructor for a historical stop after one private child. The
budget comparison at H2 comes from H1's `install`, not from a supplied
return or a separately guessed generation. -/
theorem LocalSelectorSuffix.historicalQuotaAfterChecked {e m recipes profile deterministic live effects host
    book paid root c h1 h2 s price cut width}
    (atBook : c.generation = book.current.generation)
    (first : LocalSelectorCandidate e m recipes profile deterministic (live := live) effects host book 1 paid c h1 s price)
    (second : ∀ (ok : Checked c h1) t,
      checkM (e.validators (book.current.generation + 1)) c h1 s = .ok (.ok ok) t →
      RetainedPath m recipes root paid c.session (install ok).active → live t →
      route (install ok).active.image = .ok .historical ∧ FreshTraceRead live t ∧
        SpoolSupply live e.attempts
          (historicalPreparation e.historical e.providers e.action e.memo (book.current.generation + 1)
            (install ok).session (historicalParent (install ok)) h2.block) t cut width (host .attemptSpoolBytes)) :
    LocalSelectorSuffix e m recipes profile deterministic effects host book 1 paid root c [h1,h2] s
      (serial price (serial (historicalQuotaNeed h2 cut width) zero)) (.interrupted .historicalQuota 1) := by
  refine .next (good := .interrupted .historicalQuota 0) first (by omega)
    (fun _ _ => serial (historicalQuotaNeed h2 cut width) zero) (fun _ _ => Covers.refl _) ?_
  intro ok t ran reached alive
  obtain ⟨lane,trace,spool⟩ := second ok t ran reached alive
  exact .halt (.historicalQuota ⟨cut,width,lane,by simp only [install,atBook,Nat.le_refl],trace,spool⟩)

private theorem localStopRefusal {e : Endpoint} {limit c x s cause} {live : World → Prop}
    (ran : At (checkM (e.validators limit) c x) s (fun r t =>
      live t ∧ r = .error cause.reason ∧ SelectorStopCause.Reached e limit c x s t cause)) :
    At (checkM (e.validators limit) c x) s (fun r t => live t ∧ r = .error cause.reason) :=
  ran.weaken fun _ _ h => ⟨h.1,h.2.1⟩

theorem LocalSelectorSuffix.lower {e m recipes profile deterministic live effects host book budget paid root c xs s price good}
    (source : LocalSelectorSuffix e m recipes profile deterministic (live := live) effects host book budget paid root c xs s price good)
    (funded : Covers host price) (initial : live s) :
    SelectorSuffix e m recipes deterministic effects host (book.current.generation + budget) paid root c xs s price := by
  induction source with
  | done => exact .done
  | halt stop =>
    have refused := localStopRefusal (stop.run profile effects (funded.trans (left _ _)) initial)
    exact .next (.refused refused) (fun _ _ => zero) (fun _ _ => Covers.refl _)
      (fun _ _ ran _ _ => (stoppedNoChild refused ran).elim)
  | reject reason =>
    have refused := (reason.run profile (funded.trans (left _ _)) initial).weaken
      (q := fun r t => live t ∧ r = .error (.modern reason.why)) fun _ _ h => ⟨h.1,h.2.1⟩
    exact .next (.refused refused) (fun _ _ => zero) (fun _ _ => Covers.refl _)
      (fun _ _ ran _ _ => (stoppedNoChild refused ran).elim)
  | rejectLate reason =>
    have refused := localStopRefusal (cause := .late m reason.authority reason.why)
      (reason.run profile effects (funded.trans (left _ _)) initial)
    exact .next (.refused refused) (fun _ _ => zero) (fun _ _ => Covers.refl _)
      (fun _ _ ran _ _ => (stoppedNoChild refused ran).elim)
  | next item room cost bound later ih =>
    exact .next (item.checked (root := root) room (funded.trans (left _ _)) initial).1 cost bound
      (fun ok t ran fresh active => ih ok t ran fresh active (funded.trans ((right _ _).trans (bound ok t))) active)

/-- Every funded valid step passes; the provision of a later edge is
requested only in the world returned by its prior step. -/
theorem LocalSelectorSuffix.success {e m recipes profile deterministic live effects host book budget paid root c xs s price good n}
    (source : LocalSelectorSuffix e m recipes profile deterministic (live := live) effects host book budget paid root c xs s price good)
    (valid : good = .complete) (funded : Covers host price) (initial : live s)
    (prior : RetainedPath m recipes root paid c.session c.active) :
    At (rebuildM (e.validators (book.current.generation + budget)) c n xs) s
      (fun r t => live t ∧ ∃ out, r = .ok out ∧ RetainedPath m recipes root paid c.session out.active ∧
        sequence out.active = sequence c.active ++ xs.map requestOriginal) := by
  induction source generalizing n with
  | done => exact At.pure ⟨initial,_,rfl,prior,by simp⟩
  | halt | reject | rejectLate => cases valid
  | @next c x xs s price envelope good source room cost bound later ih =>
    have tailValid : good = .complete := by cases good <;> cases valid; rfl
    obtain ⟨_,u,ran,alive,ok,rfl,authorized⟩ :=
      (source.checked (root := root) room (funded.trans (left _ _)) initial).2
    have child := authorized prior
    obtain ⟨result,t,rest,kept,out,rfl,retained,originals⟩ := ih ok u ran child alive
      (n := n+1) tailValid (funded.trans ((right _ _).trans (bound ok u))) alive child
    refine ⟨_,t,selector_rebuild_cons ran rest,kept,out,rfl,retained,?_⟩
    simpa only [sequence_install,List.map_cons,List.append_assoc,List.singleton_append] using originals

theorem LocalSelectorSuffix.interrupted {e m recipes profile deterministic live effects host book budget paid root c xs s price intent}
    (source : LocalSelectorSuffix e m recipes profile deterministic (live := live) effects host book budget paid root c xs s price intent)
    {cause k} (interrupted : intent = .interrupted cause k)
    (funded : Covers host price) (initial : live s)
    (prior : RetainedPath m recipes root paid c.session c.active) :
    ∃ t, live t ∧ SelectorInterruption e (book.current.generation + budget) m recipes root paid c xs s t cause k := by
  induction source generalizing cause k with
  | done => cases interrupted
  | halt stop =>
    cases interrupted
    obtain ⟨_,t,ran,alive,rfl,reached⟩ := stop.run profile effects (funded.trans (left _ _)) initial
    exact ⟨t,alive,.here ran reached⟩
  | reject reason =>
    cases interrupted
    obtain ⟨_,t,ran,alive,rfl,reached⟩ := reason.run profile (funded.trans (left _ _)) initial
    exact ⟨t,alive,.here ran reached⟩
  | rejectLate reason =>
    cases interrupted
    obtain ⟨_,t,ran,alive,rfl,reached⟩ := reason.run profile effects (funded.trans (left _ _)) initial
    exact ⟨t,alive,.here ran reached⟩
  | @next c x xs s price envelope good source room cost bound later ih =>
    cases good with
    | complete => cases interrupted
    | interrupted why progress =>
      cases interrupted
      obtain ⟨_,u,ran,alive,ok,rfl,authorized⟩ :=
        (source.checked (root := root) room (funded.trans (left _ _)) initial).2
      have child := authorized prior
      obtain ⟨t,alive,rest⟩ := ih ok u ran child alive rfl
        (funded.trans ((right _ _).trans (bound ok u))) alive child
      exact ⟨t,alive,.next ok ran child rest⟩

/-- The allocated replacement resources concern the exact suffix selected
by the current book. Earlier retained evidence is supplied by the session
induction, not by this source plan. -/
structure LocalSelectorReplacement (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (profile : LocalSelectorProfile m e) (deterministic : Prop) {live : World → Prop}
    (effects : NU8AttemptCapacity.Effects e.providers live) (host : Vector) (book : Book)
    (tip : Tip) (budget : Nat) (paid : OwnedEntry → Prop) (root : Branch.Path) (line : String) (s : World) where
  liveFrames : LiveFrames book.current.session book.current.generation book.current.active
  sessionABI : book.current.session < 2 ^ 64
  generationABI : book.current.generation + (replacement book.current.active tip.path).length ≤ 2 ^ 64
  demand : Vector
  funded : Covers host (publicationNeed line book tip demand)
  intent : LocalSelectorIntent
  suffix : ∀ base, rewind book.current.session book.current.generation book.current.active
    (handles book.current.active tip.path) = .ok base →
    LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) s demand intent

private theorem LocalSelectorReplacement.cover {e m recipes profile deterministic live effects host book tip budget paid root line s}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip budget paid root line s) :
    Covers host plan.demand := plan.funded.trans ((schedule_member
      (show schedule [selectionStorage book, selectionReplay book tip, plan.demand] ∈ _ by simp)).trans
      (schedule_member (by simp)))

theorem LocalSelectorReplacement.lower {e m recipes profile deterministic live effects host book tip budget paid root line s}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip budget paid root line s)
    (prior : SelectorHistory m recipes root paid book) (nominated : nominate book = .ok tip) (initial : live s) :
    SelectorReplacementSupply e m recipes deterministic effects host paid root book tip budget line s :=
  ⟨⟨prior.retained,nominated,plan.liveFrames,plan.sessionABI,plan.generationABI⟩,prior.originals,
    plan.demand,plan.funded,fun base cut => (plan.suffix base cut).lower plan.cover initial⟩

/-- On the all-valid funded path, the incumbent cannot remain installed
merely because some eligible contender ties the winner. The real selection
policy decides the tie, and the newly checked suffix matches that tip's
original sequence and exact consensus phase. -/
theorem LocalSelectorReplacement.publishes {e m recipes profile deterministic live effects host book tip budget paid root line s}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip budget paid root line s)
    (valid : plan.intent = .complete) (prior : SelectorHistory m recipes root paid book)
    (nominated : nominate book = .ok tip) (initial : live s) :
    At (publishM (e.validators (book.current.generation + budget)) book (ticket book tip)) s
      (fun r t => live t ∧ r.status = .published ∧ Matches r.book.current.active tip.path ∧
        r.book.current.active.image.phase = tip.path.image.phase ∧
        Chain.Historical.Selection.Best score Tip.rank (eligible book) tip ∧
        SourceSpine m recipes root r.book.current.active) := by
  obtain ⟨base,cut⟩ := selected_rewind book tip plan.liveFrames
  have settlement := RetainedSettlement.ofHistory prior.retained nominated prior.originals
  obtain ⟨_,common⟩ := settlement.rewind prior.retained nominated cut
  have rebuilt := (plan.suffix base cut).success (n := 0) valid plan.cover initial
    (prior.retained.current.selectorRewind cut)
  have installed := settle_complete (post := fun path => SourceSpine m recipes root path) nominated rfl cut
    (rebuilt.weaken fun _ _ ⟨alive,out,accepted,observed,originals⟩ =>
      ⟨alive,out,accepted,settlement.matches common originals observed.spine,observed.spine⟩)
  exact installed.weaken fun r _ ⟨alive,status,found,_,_,_,source⟩ => ⟨alive,status,found,
    source.consensus settlement.selected found.1, Registry.winner_best (Registry.nomination nominated).1,source⟩

theorem LocalSelectorReplacement.interrupts {e m recipes profile deterministic live effects host book tip budget paid root line s k cause}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip budget paid root line s)
    (planned : plan.intent = .interrupted cause k) (prior : SelectorHistory m recipes root paid book)
    (nominated : nominate book = .ok tip) (initial : live s) :
    At (publishM (e.validators (book.current.generation + budget)) book (ticket book tip)) s
      (fun r t => live t ∧ ∃ base,
        rewind book.current.session book.current.generation book.current.active
          (handles book.current.active tip.path) = .ok base ∧
        SelectorInterruption e (book.current.generation + budget) m recipes root paid
          ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) s t cause k ∧
        r = ⟨{book with current := {book.current with generation := book.current.generation + k + 1}},
          classify cause.reason,k⟩) := by
  obtain ⟨base,cut⟩ := selected_rewind book tip plan.liveFrames
  obtain ⟨t,alive,work⟩ := (plan.suffix base cut).interrupted planned plan.cover initial
    (prior.retained.current.selectorRewind cut)
  have stopped := work.stopped 0
  exact ⟨_,t,publish_stopped nominated rfl cut stopped,alive,base,cut,work,by simp⟩

/-- The conservative generation advance charges both H1 and H2, but
restores the original installed controller and eligibility registry. -/
def historicalQuotaBook (book : Book) : Book :=
  {book with current := {book.current with generation := book.current.generation + 2}}

def HistoricalQuotaAfterOne (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) (tip : Tip) (h1 h2 : Request)
    (s t : World) (r : Result) : Prop :=
  r = ⟨historicalQuotaBook book,.blocked,1⟩ ∧
  ∃ (base : Path) (u : World) (h1ok : Checked ⟨base,book.current.generation,book.current.session⟩ h1),
    rewind book.current.session book.current.generation book.current.active (handles book.current.active tip.path) =
      .ok base ∧
    checkM (e.validators (book.current.generation + 1))
      ⟨base,book.current.generation,book.current.session⟩ h1 s = .ok (.ok h1ok) u ∧
    RetainedPath m recipes root paid book.current.session (install h1ok).active ∧
    HistoricalQuotaRecorded e.historical e.providers e.action e.attempts e.memo
      (book.current.generation + 1) book.current.session (historicalParent (install h1ok)) h2.block u t

/-- A one-slot historical replacement really checks H1 and reaches the
over-budget H2 diagnostic. The private H1 child is not the installed book. -/
theorem LocalSelectorReplacement.historicalQuotaAfterOne {e m recipes profile deterministic live effects host
    book tip paid root line s h1 h2}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip 1 paid root line s)
    (planned : plan.intent = .interrupted .historicalQuota 1)
    (originals : replacement book.current.active tip.path = [h1,h2])
    (prior : SelectorHistory m recipes root paid book) (nominated : nominate book = .ok tip) (initial : live s) :
    At (publishM (e.validators (book.current.generation + 1)) book (ticket book tip)) s (fun r t =>
      live t ∧ HistoricalQuotaAfterOne e m recipes root paid book tip h1 h2 s t r) := by
  apply (plan.interrupts planned prior nominated initial).weaken
  rintro r t ⟨alive,base,cut,work,rfl⟩
  rw [originals] at work
  cases work with
  | next h1ok ran source tail =>
    cases tail with
    | here _ reason =>
      cases reason with
      | historicalQuota _ _ recorded =>
        exact ⟨alive,rfl,base,_,h1ok,cut,ran,source,recorded⟩

/-- Read the exact common original sequence and fresh replay from a
successful publication, without a second check or a reconstructed child. -/
theorem LocalSelectorReplacement.common {e m recipes profile deterministic live effects host book tip budget paid root line s t r}
    (_plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host book tip budget paid root line s)
    (prior : SelectorHistory m recipes root paid book) (nominated : nominate book = .ok tip)
    (ran : publishM (e.validators (book.current.generation + budget)) book (ticket book tip) s = .ok r t)
    (success : r.status = .published) :
    ∃ (base : Path) (next : Controller),
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      sequence base = (sequence tip.path).take (cut book.current.active tip.path) ∧
      Replayed (@install) (fun c x ok => ObservedEdge (e.validators (book.current.generation + budget)) c x ok.image)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
      r.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next) := by
  obtain ⟨other,base,next,selected,_,rewound,replayed,installed,_,_⟩ := publishIO ran success
  cases Except.ok.inj (selected.symm.trans nominated)
  have settlement := RetainedSettlement.ofHistory prior.retained selected prior.originals
  exact ⟨base,next,rewound,(settlement.rewind prior.retained selected rewound).2,replayed,installed⟩

/-- The selected publication's actual report installs the source-derived
winner. Capacity refusal is excluded only for this sufficiently funded
command, not for other commands in the same session. -/
theorem LocalSelectorReplacement.serve {e m recipes profile deterministic live effects host tip budget paid root
    line s replay installed invocation full} {ss : NU8Selection.Session}
    (plan : LocalSelectorReplacement e m recipes profile deterministic (live := live) effects host ss.book tip budget paid root line s)
    (valid : plan.intent = .complete) (prior : SelectorHistory m recipes root paid ss.book)
    (nominated : nominate ss.book = .ok tip) (initial : live s)
    (command : PublishCommand ss line (ticket ss.book tip) budget full)
    (room : (ticket ss.book tip).withinCapacity (ss.capacityFor (ticket ss.book tip)) = true)
    (sink : ReportSupply e ss line (ticket ss.book tip) budget full s installed replay invocation host) :
    At (servedPublication e replay installed ss line invocation) s (fun next _ =>
      ∃ (r : Result) (done : World),
        publishM (e.validators (ss.book.current.generation + budget)) ss.book (ticket ss.book tip) s = .ok r done ∧
        next = {ss with book := r.book, saved := none} ∧ r.status = .published ∧
        Matches r.book.current.active tip.path ∧ r.book.current.active.image.phase = tip.path.image.phase ∧
        Chain.Historical.Selection.Best score Tip.rank (eligible ss.book) tip ∧
        SourceSpine m recipes root r.book.current.active) := by
  apply (serve_publication command room
    ((plan.publishes valid prior nominated initial).weaken fun _ _ ⟨_,status,facts⟩ => ⟨status,facts⟩)
    sink).weaken
  rintro next _ ⟨r,done,ran,same,status,facts,_⟩
  exact ⟨r,done,ran,same,status,facts⟩

/-- The selected publication's source result lives at the operation cuts:
a stale comparison did no work, a live ticket can exhaust its private
suffix, and a publication identifies the fresh winning replacement. -/
def SelectorPublicationSource (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) (saved : Ticket)
    (budget : Nat) (s t : World) (r : Result) : Prop :=
  SelectorPublicationOutcome e m recipes root paid book saved budget s t r ∧
    ((¬ ∃ tip, nominate book = .ok tip ∧ saved = ticket book tip) ∧ r = ⟨book,.stale,0⟩ ∧ t = s ∨
    r.status = .published ∨
    ∃ (tip : Tip) (base : Path) (cause : SelectorStopCause) (k : Nat),
      nominate book = .ok tip ∧ saved = ticket book tip ∧
      rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base ∧
      SelectorInterruption e (book.current.generation + budget) m recipes root paid
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) s t cause k ∧
      r = ⟨{book with current := {book.current with generation := book.current.generation + k + 1}},
        classify cause.reason,k⟩)

/-- Registry and checked outcomes need no failed source occurrence. If the
actual selector check refused, retain the cause at that precise dispatch. -/
def SelectorCompletionSource (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) (key : Owner) (x : Request)
    (budget : Nat) (s t : World) (r : Book × Chain.Historical.Selection.Status) : Prop :=
  SelectorCompletionOutcome e m recipes root paid book key x budget s t r ∧
  ∀ parent why, checkedAt book key x = .ok parent →
    checkM (e.validators (book.current.generation + budget)) (parentAt book parent) x s = .ok (.error why) t →
    ∃ cause : SelectorStopCause, cause.reason = why ∧ cause.Reached e (book.current.generation + budget)
      (parentAt book parent) x s t

theorem SelectorCompletionSource.refusal {e m recipes root paid book key x budget s t r}
    (source : SelectorCompletionSource e m recipes root paid book key x budget s t r)
    (failed : r.2 ≠ .checked) :
    (checkedAt book key x = .error r.2 ∧ r.1 = book ∧ t = s) ∨
    ∃ (parent : Tip) (cause : SelectorStopCause),
      checkedAt book key x = .ok parent ∧ r = (attempted book,classify cause.reason) ∧
      cause.Reached e (book.current.generation + budget) (parentAt book parent) x s t := by
  obtain ⟨outcome,reached⟩ := source
  cases outcome with
  | registry status lookup world => exact .inl ⟨lookup,rfl,world⟩
  | refused parent reason lookup ran =>
    obtain ⟨cause,same,source⟩ := reached parent reason lookup ran
    exact .inr ⟨parent,cause,lookup,by rw [same],source⟩
  | checked => exact (failed rfl).elim

def selectorSourceObservations (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : OwnedEntry → Prop) : SelectorObservations where
  check := fun e state key x budget s r t =>
    SelectorCompletionSource e m recipes root paid state.book key x budget s t r
  publish := fun e state saved budget s r t =>
    SelectorPublicationSource e m recipes root paid state.book saved budget s t r

/-- Per-command source and narrow operating services. Checked parents and the
publication registry come from the already reached source prefix. The
operator may request observation, planning, capacity changes or stale
work without giving a future validation plan for a command that won't run. -/
structure LocalSelectorLine (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) (root : Branch.Path) (paid : OwnedEntry → Prop)
    (live : World → Prop) (host : Vector) (state : NU8Selection.Session) (input : SelectorInput) (s : World) where
  profile : LocalSelectorProfile m e
  effects : NU8AttemptCapacity.Effects e.providers live
  frame : input.width ≤ host .inputFrameBytes
  check : ∀ rank original budget, input.command = .check rank original budget → input.key = owner state.book →
    ∀ parent, checkedAt state.book input.key ⟨rank,⟨original,[]⟩⟩ = .ok parent →
      let c := parentAt state.book parent
      let x : Request := ⟨rank,⟨original,[]⟩⟩
      (∃ price cause, Covers host price ∧
        LocalSelectorStop e live (state.book.current.generation + budget) c x s (host .attemptSpoolBytes) price cause) ∨
      (∃ rejection : LocalSelectorRejection e effects (state.book.current.generation + budget) c x s
          (host .attemptSpoolBytes), Covers host rejection.need) ∨
      (∃ rejection : LocalSelectorLateRejection e m live (state.book.current.generation + budget) c x s
          (host .attemptSpoolBytes), Covers host rejection.need) ∨
        ∃ price, Covers host price ∧ c.generation < state.book.current.generation + budget ∧
          LocalSelectorCandidate e m recipes profile deterministic effects host state.book budget paid c x s price
  publish : ∀ claim budget saved, input.command = .publish claim budget → input.key = owner state.book →
    state.saved = some saved → claim = saved.owner → ¬ state.capacityRefused saved →
    ∀ tip, nominate state.book = .ok tip → saved = ticket state.book tip →
      Nonempty (LocalSelectorReplacement e m recipes profile deterministic effects host state.book tip budget paid root input.line s)
  mode : ∀ mode handle, input.command = .batchMode mode → input.key = owner state.book →
    state.batch = some handle → At (NU8BatchOwner.setMode handle mode) s (fun _ t => live t)

theorem local_completion_refuses {e m recipes paid root book key x budget parent s} {live : World → Prop}
    {cause : SelectorStopCause}
    (prior : SelectorHistory m recipes root paid book)
    (registry : checkedAt book key x = .ok parent)
    (refused : At (checkM (e.validators (book.current.generation + budget)) (parentAt book parent) x) s
      (fun r t => live t ∧ r = .error cause.reason ∧ cause.Reached e (book.current.generation + budget)
        (parentAt book parent) x s t)) :
    At (completeM (e.validators (book.current.generation + budget)) book key x) s
      (fun r t => live t ∧ SelectorHistory m recipes root paid r.1 ∧
        SelectorCompletionSource e m recipes root paid book key x budget s t r) := by
  obtain ⟨_,t,ran,alive,rfl,reached⟩ := refused
  simp only [completeM,registry]
  refine ⟨_,t,bind_run ran rfl,alive,prior.attempted,.refused parent _ registry ran,?_⟩
  intro other why found failed
  cases Except.ok.inj (registry.symm.trans found)
  cases Except.error.inj (EST.Out.ok.inj (ran.symm.trans failed)).1
  exact ⟨cause,rfl,reached⟩

theorem LocalSelectorLine.dispatch {e m recipes deterministic root paid live host state input s}
    (source : LocalSelectorLine e m recipes deterministic root paid live host state input s)
    (prior : SelectorHistory m recipes root paid state.book) (initial : live s) :
    SelectorDispatch e state input.key s live input.command (SelectorHistory m recipes root paid)
      (selectorSourceObservations m recipes root paid) := by
  refine ⟨prior,prior.configure,prior.attempted,fun _ _ _ h => prior.receive h,
    fun _ _ h => prior.detach h,?_,?_,source.mode⟩
  · intro rank original budget command owner
    let x : Request := ⟨rank,⟨original,[]⟩⟩
    change At (completeM (e.validators (state.book.current.generation + budget)) state.book input.key x) s _
    cases registry : checkedAt state.book input.key x with
    | error status =>
      simp only [completeM,registry]
      exact At.pure ⟨initial,prior,.registry status registry rfl,fun _ _ found _ => by rw [registry] at found; cases found⟩
    | ok parent =>
      rcases source.check rank original budget command owner parent registry with
        ⟨price,cause,covered,stop⟩ | ⟨rejection,covered⟩ | ⟨rejection,covered⟩ | ⟨price,funded,room,valid⟩
      · exact local_completion_refuses prior registry (stop.run source.profile source.effects covered initial)
      · exact local_completion_refuses (cause := .early rejection.why) prior registry
          (rejection.run source.profile covered initial)
      · exact local_completion_refuses (cause := .late m rejection.authority rejection.why) prior registry
          (rejection.run source.profile source.effects covered initial)
      · obtain ⟨supply,_,t,ran,_,ok,rfl,_⟩ := valid.checked (root := root) room funded initial
        refine (prior.complete (effects := source.effects) (host := host) (deterministic := deterministic)
          (fun other found => by cases Except.ok.inj (registry.symm.trans found); exact ⟨price,funded,supply⟩)
          initial).weaken ?_
        intro r u ⟨alive,history,checked⟩
        refine ⟨alive,history,checked,?_⟩
        intro other why found failed
        cases Except.ok.inj (registry.symm.trans found)
        cases (EST.Out.ok.inj (ran.symm.trans failed)).1
  · intro claim budget saved command owner known same allowed
    have supplied : SelectorPublishSupply e m recipes deterministic source.effects host paid root
        state.book saved budget input.line s := by
      intro tip nominated key
      obtain ⟨plan⟩ := source.publish claim budget saved command owner known same allowed tip nominated key
      exact plan.lower prior nominated initial
    by_cases active : ∃ tip, nominate state.book = .ok tip ∧ saved = ticket state.book tip
    · obtain ⟨tip,nominated,matched⟩ := active
      obtain ⟨plan⟩ := source.publish claim budget saved command owner known same allowed tip nominated matched
      have published := supplied.run initial
      cases intended : plan.intent with
      | complete =>
        have verified := plan.publishes intended prior nominated initial
        rw [← matched] at verified
        exact (published.unique verified).weaken fun _ _ ⟨⟨alive,pub⟩,_,status,_⟩ =>
          ⟨alive,prior.publication pub,pub,.inr (.inl status)⟩
      | interrupted cause k =>
        have verified := plan.interrupts intended prior nominated initial
        rw [← matched] at verified
        exact (published.unique verified).weaken fun _ _ ⟨⟨alive,pub⟩,_,base,cut,work,result⟩ =>
          ⟨alive,prior.publication pub,pub,.inr (.inr ⟨tip,base,cause,k,nominated,matched,cut,work,result⟩)⟩
    · have stopped : publishM (e.validators (state.book.current.generation + budget)) state.book saved s =
          .ok ⟨state.book,.stale,0⟩ s := by
        cases nominated : nominate state.book with
        | error why => simp only [publishM,nominated]; rfl
        | ok tip =>
          have notLive : saved ≠ ticket state.book tip := fun h => active ⟨tip,nominated,h⟩
          simp only [publishM,nominated,notLive,↓reduceIte]
          rfl
      exact ⟨_,s,stopped,initial,prior,.stale rfl rfl,.inl ⟨active,rfl,rfl⟩⟩

/-- Provision transport separately from per-occurrence source facts. The
callback is invoked only on the world actually reached by the real
measured reader and allocation; its book history was derived, never
supplied as a pre-checked future command. -/
structure LocalSelectorSession (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader)
    (m : Meaning) (recipes : SourcePlan) (deterministic : Prop) (paid : OwnedEntry → Prop) (config : ExecutionConfig)
    extends SelectorTransport old modern action replay installed reader config where
  capacity : Vector
  source : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    SelectorHistory m recipes replay.controller.active paid state.book →
    ∀ atRead atLine, (installed.get : IO _) s = .ok state atRead →
    reader.readMeasured atRead = .ok (.line input.line input.width) atLine →
    ∀ attempts entered, AttemptSpoolOpened attempts atLine entered → live entered →
    Nonempty (LocalSelectorLine ⟨old,modern,action,attempts,none⟩ m recipes deterministic
      replay.controller.active paid live capacity state input entered)

theorem LocalSelectorSession.run {old modern action replay installed reader m recipes deterministic paid config
    commands invocation state s}
    (host : LocalSelectorSession old modern action replay installed reader m recipes deterministic paid config)
    (execution : old.execution = some config) (initial : host.ready commands invocation state s)
    (prior : SelectorHistory m recipes replay.controller.active paid state.book) :
    ∃ final exit, SelectorSessionRun old modern action replay installed reader commands invocation state s final exit
      (selectorSourceObservations m recipes replay.controller.active paid) ∧
      SelectorHistory m recipes replay.controller.active paid final.book := by
  apply host.toSelectorTransport.run execution ?_ initial prior
  intro input tail invocation state s available checked atRead atLine read line attempts entered spool alive
  obtain ⟨source⟩ := host.source input tail invocation state s available checked atRead atLine read line attempts entered spool alive
  exact source.dispatch checked alive

/-- Actual source-to-selected-worker completeness for an arbitrary finite
authorized source stream, with the derived retained book at normal EOF.
No supplied result, `SelectorFrames`, `RankedHistory`, or `EdgeSupply`
appears at the worker boundary. -/
theorem selector_worker_local_source_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop) (paid : OwnedEntry → Prop)
    (commands : List SelectorInput)
    (host : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ localSession : LocalSelectorSession setup.providers modern options.authorization.action replay installed stream
          m recipes deterministic paid startup.config, localSession.ready commands 1 initial z)) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (session : Nat)
        (batch : Option NU8BatchOwner.Handle) (enter exit : World),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay session batch) enter returned exit (selectorSourceObservations m recipes replay.controller.active paid) ∧
        SelectorHistory m recipes replay.controller.active paid returned.book) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := host setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed enter entered
  obtain ⟨localSession,initial⟩ := entered
  have cut := SelectorHistory.started recipes paid session ⟨.missing,0,none⟩ checked.2.1
  obtain ⟨final,exit,observed,source⟩ := localSession.run checked.1.1 initial cut
  exact observed.frames ⟨setup,replay,modern,installed,stream,session,batch,enter,exit,checked,observed,source⟩

end Zcash.Runtime.NU8Capacity.Selection
