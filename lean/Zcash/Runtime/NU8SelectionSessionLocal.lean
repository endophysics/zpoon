import Zcash.Runtime.NU8SelectionSessionRecorded
import Zcash.Runtime.NU8SelectionSessionHistory
import Zcash.Runtime.NU8SourceSupplyConcrete
import Zcash.Runtime.NU8SourceHistoricalDelivery
import Zcash.Runtime.NU8SourceHistoricalFinish
import Zcash.Runtime.NU8AcceptanceSessionLocal

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)
open Zcash.Experimental.NU8.Selection.LiveBook (Call)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication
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

/-- A refusal before a selected worker enters its own verification. It
explains the returned status without treating the candidate as invalid. -/
inductive LocalSelectorStop (limit : Nat) (c : Controller) (x : Request) : Prop where
  | route {reason} (bad : route c.active.image = .error reason)
  | quota (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (short : limit ≤ c.generation)

theorem LocalSelectorStop.edge {e m recipes deterministic live effects host limit paid c x s}
    (stop : LocalSelectorStop limit c x) :
    SelectorEdgeSupply e m recipes deterministic (live := live) effects host limit paid c x s zero := by
  cases stop with
  | route bad => exact .routeRefusal bad
  | quota lane empty short => exact .budgetRefusal lane empty short

private theorem LocalSelectorStop.noChild {e : Endpoint} {limit c x s t} (stop : LocalSelectorStop limit c x)
    {ok : Checked c x} (ran : checkM (e.validators limit) c x s = .ok (.ok ok) t) : False := by
  cases stop with
  | route bad =>
    have same := (EST.Out.ok.inj ((selector_route_refuses bad).symm.trans ran)).1
    cases same
  | quota lane empty short =>
    have refused := modern_attempt_refused (old := e.historical) (p := e.providers) (memo := e.memo)
      (action := e.action) (attempts := e.attempts) (session := c.session)
      (q := modernScope c x) s short
    have run : (e.validators limit).modern c.session (modernScope c x) s =
        .ok (.error (.operational "attempt budget")) s := refused
    have same := (EST.Out.ok.inj ((selector_modern_refuses lane empty run).symm.trans ran)).1
    cases same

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

theorem LocalSelectorRejection.run {e m live effects limit c x s} {host : Vector}
    (reject : LocalSelectorRejection e (live := live) effects limit c x s (host .attemptSpoolBytes))
    (profile : LocalSelectorProfile m e)
    (cover : Covers host (spoolRowNeed reject.cut reject.width)) (initial : live s) :
    At (checkM (e.validators limit) c x) s (fun r t => live t ∧ r = .error (.modern reject.why)) := by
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
    room prepared (reject.spool.modern cover)
  obtain ⟨result,u,ran,alive,failed⟩ := selected
  rw [failed] at ran
  have actual : (e.validators limit).modern c.session (modernScope c x) s =
      .ok (.error reject.why) u := ran
  exact ⟨_,u,selector_modern_refuses reject.lane reject.empty actual,alive,rfl⟩

/-- A finite private suffix. Its success index follows the prescribed
source/operating cases, not a return from replay. The `halt` arm has no
tail service. A valid tail continues at the actual checked predecessor. -/
inductive LocalSelectorSuffix (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (profile : LocalSelectorProfile m e) (deterministic : Prop) {live : World → Prop}
    (effects : NU8AttemptCapacity.Effects e.providers live) (host : Vector) (book : Book)
    (budget : Nat) (paid : OwnedEntry → Prop) (root : Branch.Path) :
    Controller → List Request → World → Vector → Bool → Prop where
  | done : LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root c [] s zero true
  | halt (stop : LocalSelectorStop (book.current.generation + budget) c x) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
        c (x :: xs) s (serial zero zero) false
  | reject (reason : LocalSelectorRejection e effects (book.current.generation + budget) c x s (host .attemptSpoolBytes)) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
        c (x :: xs) s (serial (spoolRowNeed reason.cut reason.width) zero) false
  | next {c x xs s price envelope good}
      (source : LocalSelectorCandidate e m recipes profile deterministic effects host book budget paid c x s price)
      (room : c.generation < book.current.generation + budget)
      (cost : Checked c x → World → Vector) (bound : ∀ ok t, Covers envelope (cost ok t))
      (later : ∀ ok t, checkM (e.validators (book.current.generation + budget)) c x s = .ok (.ok ok) t →
        RetainedPath m recipes root paid c.session (install ok).active → live t →
        LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
          (install ok) xs t (cost ok t) good) :
      LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root c (x :: xs) s
        (serial price envelope) good

theorem LocalSelectorSuffix.lower {e m recipes profile deterministic live effects host book budget paid root c xs s price good}
    (source : LocalSelectorSuffix e m recipes profile deterministic (live := live) effects host book budget paid root c xs s price good)
    (funded : Covers host price) (initial : live s) :
    SelectorSuffix e m recipes deterministic effects host (book.current.generation + budget) paid root c xs s price := by
  induction source with
  | done => exact .done
  | halt stop =>
    exact .next stop.edge (fun _ _ => zero) (fun _ _ => Covers.refl _) (fun _ _ ran _ _ => (stop.noChild ran).elim)
  | reject reason =>
    have refused := reason.run profile (funded.trans (left _ _)) initial
    refine .next (.refused refused) (fun _ _ => zero) (fun _ _ => Covers.refl _) ?_
    intro ok t ran _ _
    obtain ⟨r,w,checked,alive,why⟩ := refused
    have same := (EST.Out.ok.inj (checked.symm.trans ran)).1
    rw [why] at same
    cases same
  | next item room cost bound later ih =>
    exact .next (item.checked (root := root) room (funded.trans (left _ _)) initial).1 cost bound
      (fun ok t ran fresh active => ih ok t ran fresh active (funded.trans ((right _ _).trans (bound ok t))) active)

/-- Every funded valid step passes; the provision of a later edge is
requested only in the world returned by its prior step. -/
theorem LocalSelectorSuffix.success {e m recipes profile deterministic live effects host book budget paid root c xs s price good n}
    (source : LocalSelectorSuffix e m recipes profile deterministic (live := live) effects host book budget paid root c xs s price good)
    (valid : good = true) (funded : Covers host price) (initial : live s)
    (prior : RetainedPath m recipes root paid c.session c.active) :
    At (rebuildM (e.validators (book.current.generation + budget)) c n xs) s
      (fun r t => live t ∧ ∃ out, r = .ok out ∧ RetainedPath m recipes root paid c.session out.active ∧
        sequence out.active = sequence c.active ++ xs.map requestOriginal) := by
  induction source generalizing n with
  | done => exact At.pure ⟨initial,_,rfl,prior,by simp⟩
  | halt | reject => cases valid
  | next source room cost bound later ih =>
    obtain ⟨_,u,ran,alive,ok,rfl,authorized⟩ :=
      (source.checked (root := root) room (funded.trans (left _ _)) initial).2
    have child := authorized prior
    obtain ⟨result,t,rest,kept,out,rfl,retained,originals⟩ := ih ok u ran child alive
      (n := n+1) valid (funded.trans ((right _ _).trans (bound ok u))) alive child
    refine ⟨_,t,selector_rebuild_cons ran rest,kept,out,rfl,retained,?_⟩
    simpa only [sequence_install,List.map_cons,List.append_assoc,List.singleton_append] using originals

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
  accepted : Bool
  suffix : ∀ base, rewind book.current.session book.current.generation book.current.active
    (handles book.current.active tip.path) = .ok base →
    LocalSelectorSuffix e m recipes profile deterministic effects host book budget paid root
      ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) s demand accepted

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
    (valid : plan.accepted = true) (prior : SelectorHistory m recipes root paid book)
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
    (valid : plan.accepted = true) (prior : SelectorHistory m recipes root paid ss.book)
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

/-- Per-command source and narrow operating services. Checked parents and the
publication registry come from the already reached source prefix. The
operator may request observation, planning, capacity changes or stale
work without giving a future validation plan for a command that won't run. -/
structure LocalSelectorLine (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) (root : Branch.Path) (paid : OwnedEntry → Prop)
    (live : World → Prop) (state : NU8Selection.Session) (input : SelectorInput) (s : World) where
  profile : LocalSelectorProfile m e
  host : Vector
  effects : NU8AttemptCapacity.Effects e.providers live
  frame : input.width ≤ host .inputFrameBytes
  check : ∀ rank original budget, input.command = .check rank original budget → input.key = owner state.book →
    ∀ parent, checkedAt state.book input.key ⟨rank,⟨original,[]⟩⟩ = .ok parent →
      let c := parentAt state.book parent
      let x : Request := ⟨rank,⟨original,[]⟩⟩
      LocalSelectorStop (state.book.current.generation + budget) c x ∨
      (∃ rejection : LocalSelectorRejection e effects (state.book.current.generation + budget) c x s
          (host .attemptSpoolBytes), Covers host (spoolRowNeed rejection.cut rejection.width)) ∨
        ∃ price, Covers host price ∧ c.generation < state.book.current.generation + budget ∧
          LocalSelectorCandidate e m recipes profile deterministic effects host state.book budget paid c x s price
  publish : ∀ claim budget saved, input.command = .publish claim budget → input.key = owner state.book →
    state.saved = some saved → claim = saved.owner → ¬ state.capacityRefused saved →
    ∀ tip, nominate state.book = .ok tip → saved = ticket state.book tip →
      Nonempty (LocalSelectorReplacement e m recipes profile deterministic effects host state.book tip budget paid root input.line s)
  mode : ∀ mode handle, input.command = .batchMode mode → input.key = owner state.book →
    state.batch = some handle → At (NU8BatchOwner.setMode handle mode) s (fun _ t => live t)

theorem LocalSelectorLine.dispatch {e m recipes deterministic root paid live state input s}
    (source : LocalSelectorLine e m recipes deterministic root paid live state input s)
    (prior : SelectorHistory m recipes root paid state.book) (initial : live s) :
    SelectorDispatch e state input.key s live input.command (SelectorHistory m recipes root paid) := by
  refine ⟨prior,prior.configure,prior.attempted,fun _ _ _ h => prior.receive h,
    fun _ _ h => prior.detach h,?_,?_,source.mode⟩
  · intro rank original budget command owner
    apply prior.complete (effects := source.effects) (host := source.host) (deterministic := deterministic) ?_ initial
    intro parent ready
    rcases source.check rank original budget command owner parent ready with stop | ⟨rejection,covered⟩ | ⟨price,funded,room,valid⟩
    · exact ⟨zero,fun _ => Nat.zero_le _,stop.edge⟩
    · exact ⟨_,covered,.refused (rejection.run source.profile covered initial)⟩
    · exact ⟨price,funded,(valid.checked (root := root) room funded initial).1⟩
  · intro claim budget saved command owner known same allowed
    have supplied : SelectorPublishSupply e m recipes deterministic source.effects source.host paid root
        state.book saved budget input.line s := by
      intro tip nominated key
      obtain ⟨plan⟩ := source.publish claim budget saved command owner known same allowed tip nominated key
      exact plan.lower prior nominated initial
    exact (supplied.run initial).weaken fun _ _ ⟨alive,pub⟩ => ⟨alive,prior.publication pub⟩

/-- Provision transport separately from per-occurrence source facts. The
callback is invoked only on the world actually reached by the real
measured reader and allocation; its book history was derived, never
supplied as a pre-checked future command. -/
structure LocalSelectorSession (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (reader : Frames.Reader)
    (m : Meaning) (recipes : SourcePlan) (deterministic : Prop) (paid : OwnedEntry → Prop) (config : ExecutionConfig)
    extends SelectorTransport old modern action replay installed reader config where
  source : ∀ input tail invocation state s, ready (input :: tail) invocation state s →
    SelectorHistory m recipes replay.controller.active paid state.book →
    ∀ atRead atLine, (installed.get : IO _) s = .ok state atRead →
    reader.readMeasured atRead = .ok (.line input.line input.width) atLine →
    ∀ attempts entered, AttemptSpoolOpened attempts atLine entered → live entered →
    Nonempty (LocalSelectorLine ⟨old,modern,action,attempts,none⟩ m recipes deterministic
      replay.controller.active paid live state input entered)

theorem LocalSelectorSession.run {old modern action replay installed reader m recipes deterministic paid config
    commands invocation state s}
    (host : LocalSelectorSession old modern action replay installed reader m recipes deterministic paid config)
    (execution : old.execution = some config) (initial : host.ready commands invocation state s)
    (prior : SelectorHistory m recipes replay.controller.active paid state.book) :
    ∃ final exit, SelectorSessionRun old modern action replay installed reader commands invocation state s final exit ∧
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
          (selectorInitial replay session batch) enter returned exit ∧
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

/-- The owner-backed form derives the same retained source history and also
the real recorded prefix and its cumulative debit ledger. Strict audit
does not reset earlier conditional work or refund a private stopped suffix. -/
theorem selector_worker_local_recorded_source_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop) (commands : List SelectorInput)
    (host : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ (d : Deployment) (localSession : LocalSelectorSession setup.providers modern options.authorization.action
          replay installed stream m recipes deterministic d.Paid startup.config),
          localSession.ready commands 1 initial z ∧ d.handle.session = session ∧ batch = some d.handle ∧
          RecordedRoot d options.authorization.action m replay.controller.active ∧
          Nonempty (SelectorOwnerServices d m setup.providers modern options.authorization.action replay installed stream))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (d : Deployment)
        (enter exit : World) (publications : List Publication) (trace : List RecordedCommand)
        (charges : List NU8BatchOwner.Charge),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay d.handle.session (some d.handle)) enter returned exit ∧
        SelectorHistory m recipes replay.controller.active d.Paid returned.book ∧
        RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
          returned.book publications enter exit trace ∧ RecordedPrefixCharges d options.authorization.action trace charges ∧
        (d.lock.state enter).Charges (d.lock.state exit) charges) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := host setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed enter handoff
  obtain ⟨d,localSession,initial,sameSession,sameOwner,root,⟨ownerServices⟩⟩ := handoff
  subst session batch
  have cut := SelectorHistory.started recipes d.Paid d.handle.session ⟨.missing,0,none⟩ checked.2.1
  obtain ⟨final,exit,observed,source⟩ := localSession.run checked.1.1 initial cut
  have prior : RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
      (selectorInitial replay d.handle.session (some d.handle)).book [] enter enter [] :=
    .start ⟨.missing,0,none⟩ rfl root
  obtain ⟨pubs,trace,charges,recorded,charged,debited⟩ := observed.recorded_charges ownerServices prior
  exact observed.frames
    ⟨setup,replay,modern,installed,stream,d,enter,exit,pubs,trace,charges,checked,observed,source,recorded,charged,debited⟩

end Zcash.Runtime.NU8Capacity.Selection
