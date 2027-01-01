module

public import Zcash.Runtime.NU8CapacityCharged
public import Zcash.Runtime.NU8HistoricalDelivery
public import Zcash.Runtime.NU8LateHost
public import Zcash.Runtime.NU8SelectionSessionHistoricalFailure
import all Zcash.Runtime.NU8CapacityCharged
import Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Experimental.NU8.Selection.Path
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical.Selection (Status)
open Zcash.Experimental.NU8.Parallel.SpendBatch (OwnedEntry)
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication

/-- Payment is derived from the exact selected inner worker and its actual
owner retirement, never from a caller's classification of accepted rows. -/
theorem recorded_local_modern_paid {e : Endpoint} {oldBook : Book} {c : Controller} {x : Request}
    {d budget log check s t out}
    (providers : e.providers = d.providers) (chosen : e.action = some check)
    (ran : (e.validators (oldBook.current.generation + budget)).modern c.session (modernScope c x) s =
      .ok (.ok out) t)
    (retirement : ∀ observed :
      (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ (some check) e.attempts oldBook).modern
        c.session (modernScope c x) s = .ok (.ok out) t,
      ActionCallRetirement d ⟨e.historical,log,e.memo,budget⟩ check e.attempts oldBook
        (.modern c.session (modernScope c x) out) s t observed) :
    ∀ entry ∈ out.assurance.entries, d.Paid entry := by
  have observed : (recordedSelector d ⟨e.historical,log,e.memo,budget⟩ (some check) e.attempts oldBook).modern
      c.session (modernScope c x) s = .ok (.ok out) t := by
    simpa only [Endpoint.validators,recordedSelector,recordedSelectionChecks,recordedValidators,providers,chosen] using ran
  exact action_paid_call (call := .modern c.session (modernScope c x) out) (retirement observed)

/-- Source at one reached contender or private replacement occurrence. The
positive constructors take the same selected source/host supplies as the
maintained individual edge theorem. Operational refusal need not imply
anything about the candidate's consensus validity. -/
inductive SelectorEdgeSupply (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) {live : World → Prop} (effects : NU8AttemptCapacity.Effects e.providers live)
    (host : Vector) (limit : Nat) (paid : OwnedEntry → Prop) (c : Controller) (x : Request)
    (s : World) : Vector → Prop where
  | historical {price after}
      (lane : route c.active.image = .ok .historical) (room : c.generation < limit)
      (source : RankedHistory recipes e.receiptMode
        (HistoricalEdges e limit m live (host .attemptSpoolBytes)) e.localSprout c x s price after) :
      SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s price
  | modern {price after}
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (room : c.generation < limit)
      (ready : ModernReady e.providers)
      (noConflict : (e.providers.localRedJubjub && e.providers.localSapling.isSome) = false)
      (actionMode : NU8AttemptCapacity.ActionMode e.providers e.action)
      (source : EdgeSupply recipes e limit m deterministic effects.refs (host .attemptSpoolBytes) c x s price after)
      (payment : ∀ out t, (e.validators limit).modern c.session (modernScope c x) s = .ok (.ok out) t →
        ∀ entry ∈ out.assurance.entries, paid entry) :
      SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s price
  | refused {price why}
      (reason : At (checkM (e.validators limit) c x) s (fun r t => live t ∧ r = .error why)) :
      SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s price
  | routeRefusal {reason} (lane : route c.active.image = .error reason) :
      SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s zero
  | budgetRefusal
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true) (spent : limit ≤ c.generation) :
      SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s zero

/-- The sealed result and independent source continuation at the very same
image. A refusal has no installed child. -/
def SelectorEdgeOutcome (m : Meaning) (recipes : SourcePlan) (root : Branch.Path)
    (paid : OwnedEntry → Prop) {c : Controller} {x : Request} : Except Refusal (Checked c x) → Prop
  | .error _ => True
  | .ok ok => RetainedPath m recipes root paid c.session c.active →
      RetainedPath m recipes root paid c.session (install ok).active

theorem SelectorEdgeSupply.run {e m recipes deterministic live host limit paid c x s price root}
    {effects : NU8AttemptCapacity.Effects e.providers live}
    (source : SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s price)
    (cover : Covers host price) (initial : live s) :
    At (checkM (e.validators limit) c x) s
      (fun r t => live t ∧ SelectorEdgeOutcome m recipes root paid r) := by
  cases source with
  | historical lane room source =>
    have checked := historical_step (v := e.validators limit) (p := fun old t => live t ∧
      HistoricalSource e.receiptMode m (Branch.recorded old) e.localSprout ∧
      recipes x.rank = .historical e.receiptMode old.result.checked.scope old.result.receipts e.localSprout)
      lane ((historical_delivery m e limit effects.refs c x s _ _ source initial room cover).weaken
        fun _ _ ⟨hl,old,ran,⟨_,indexed⟩,seen⟩ => ⟨old,ran,hl,seen,indexed _ _ rfl⟩)
    refine checked.weaken ?_
    rintro _ _ ⟨ok,old,rfl,image,alive,seen,indexed⟩
    exact ⟨alive,fun prior => .historical prior ok old lane image seen indexed⟩
  | modern lane empty room ready noConflict actionMode source payment =>
    have supplied := delivered_modern ready noConflict actionMode effects c x s _ _ source initial room cover
    obtain ⟨_,t,ran,alive,ready,rfl,_,step,_⟩ := supplied
    have checked := modern_step (v := e.validators limit) (p := fun r u => r = ready ∧ u = t) lane empty
      ⟨.ok ready,t,ran,ready,rfl,rfl,rfl⟩
    refine checked.weaken ?_
    rintro _ _ ⟨ok,other,rfl,image,rfl,rfl⟩
    exact ⟨alive,fun prior => .modern prior ok other lane empty image (payment _ _ ran) step⟩
  | refused reason =>
    apply reason.weaken
    intro result _ ⟨alive,declined⟩
    rw [declined]
    exact ⟨alive,trivial⟩
  | routeRefusal lane =>
    simp only [checkM,lane]
    exact At.pure ⟨initial,trivial⟩
  | budgetRefusal lane empty spent =>
    have noCheck : (e.validators limit).modern c.session (modernScope c x) s =
        .ok (.error (attemptQuota (modernScope c x).input.job limit)) s := by
      change (NU8Selection.observedValidators e.historical e.providers e.action e.attempts id
        (fun _ => none) e.memo limit).modern c.session (modernScope c x) s = _
      have block : limit ≤ (modernScope c x).input.job := spent
      simp only [NU8Selection.observedValidators,block,↓reduceIte]
      rfl
    rcases lane with lane | lane <;> simp only [checkM,lane,empty,↓reduceIte] <;>
      exact ⟨_,s,bind_run noCheck rfl,initial,trivial⟩

theorem selector_route_refuses {v : Validators IO} {c x s why} (lane : route c.active.image = .error why) :
    checkM v c x s = .ok (.error why) s := by
  simp only [checkM,lane]
  rfl

theorem selector_historical_refuses {v : Validators IO} {c x s t why}
    (lane : route c.active.image = .ok .historical)
    (ran : v.historical c.session (historicalParent c) x.block s = .ok (.error why) t) :
    checkM v c x s = .ok (.error (.historical why)) t := by
  simp only [checkM,lane]
  exact bind_run ran rfl

theorem selector_modern_refuses {v : Validators IO} {c x s t why}
    (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
    (empty : x.block.receipts.isEmpty = true)
    (ran : v.modern c.session (modernScope c x) s = .ok (.error why) t) :
    checkM v c x s = .ok (.error (.modern why)) t := by
  rcases lane with lane | lane <;> simp only [checkM,lane,empty,↓reduceIte] <;> exact bind_run ran rfl

theorem selector_rebuild_cons {v : Validators IO} {c x ok s t xs n out u}
    (first : checkM v c x s = .ok (.ok ok) t)
    (rest : rebuildM v (install ok) (n+1) xs t = .ok out u) :
    rebuildM v c n (x :: xs) s = .ok out u := by
  simp only [rebuildM,Zcash.Chain.Retained.rebuildM]
  exact bind_run first rest

/-- Source outcome for the actual registry/validator return. Registry
refusals never dispatch; a reached refusal retires the owner without
adding a child; a checked contender retains its exact original and parent. -/
inductive SelectorCompletionOutcome (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) (key : Owner) (x : Request)
    (budget : Nat) (s t : World) : Book × Status → Prop where
  | registry (status : Status) (lookup : checkedAt book key x = .error status) (world : t = s) :
      SelectorCompletionOutcome e m recipes root paid book key x budget s t (book,status)
  | refused (parent : Tip) (reason : Refusal) (lookup : checkedAt book key x = .ok parent)
      (ran : checkM (e.validators (book.current.generation + budget)) (parentAt book parent) x s =
        .ok (.error reason) t) :
      SelectorCompletionOutcome e m recipes root paid book key x budget s t (attempted book,classify reason)
  | checked (parent : Tip) (ok : Checked (parentAt book parent) x) (lookup : checkedAt book key x = .ok parent)
      (ran : checkM (e.validators (book.current.generation + budget)) (parentAt book parent) x s =
        .ok (.ok ok) t)
      (source : RetainedPath m recipes root paid book.current.session (install ok).active) :
      SelectorCompletionOutcome e m recipes root paid book key x budget s t
        ({attempted book with tips := ⟨x.rank,(install ok).active⟩ :: book.tips},.checked)

/-- One source fingerprint in a diagnostic, with the original buffer
retained. This is separate from the measured serialized spool row. -/
def selectorDiagnosticNeed (raw : ByteArray) : Vector
  | .inputBytes => raw.size
  | .scratchBytes => 2 * raw.size + 512
  | .work .rootCallsReserved => 1
  | .work .rootBytesReserved => raw.size
  | .work .rootBlocksReserved => (raw.size + 72) / 64
  | _ => 0

def historicalQuotaNeed (x : Request) (cut : ReportRefinement.AttemptCut) (width : Nat) : Vector :=
  historicalEdgeNeed x cut width (selectorDiagnosticNeed x.block.source.raw)

private def selectorEarlyTally (q : Scope) (ready : Bool) : Vector
  | .stateCells => Resources.Attempt.stateSize q.before
  | .work unit => Resources.Attempt.preparation q (Resources.ResolutionRoute.budget Digest.sha q) unit +
      (if ready then Resources.Attempt.opening q 0 0 unit else 0)
  | _ => 0

/-- Prefix reservation even when no source successor exists. The existing
meter prices resolution on failure; a reached header has the original
prepared workspace but no authorization collector or header exchange. -/
@[no_expose] def selectorEarlyWork (q : Scope) : Vector :=
  let fuel := Resources.ResolutionRoute.budget Digest.sha q
  let pre := Resources.Attempt.preparation q fuel
  if Supported q then
    let resolved := Economics.staged (Digest.send Digest.sha) q
    let space := match resolved with
      | .error _ => workspace (pre .materializationReserved + pre .rootBytesReserved) 0
      | .ok candidate => Workspace.reserve candidate.prepared.flight candidate.prepared.proposal
    schedule [space, selectorEarlyTally q resolved.isOk]
  else zero

theorem selectorEarlyWork_preparation {q host} (admitted : Supported q)
    (room : Covers host (selectorEarlyWork q)) (unit : Resources.Attempt.UnitOfWork) :
    (Resources.Attempt.prepare Digest.sha q).spent unit ≤ host (.work unit) := by
  have reserved : Covers host (selectorEarlyTally q (Economics.staged (Digest.send Digest.sha) q).isOk) := by
    apply room.trans
    unfold selectorEarlyWork
    rw [ite_eq_left admitted]
    exact schedule_member (by simp)
  exact ((Resources.Attempt.prepare_bound Digest.sha q unit).trans (Nat.le_add_right ..)).trans
    (reserved (.work unit))

theorem selectorEarlyWork_headerWorkspace {q host candidate} (admitted : Supported q)
    (resolved : Economics.staged (Digest.send Digest.sha) q = .ok candidate)
    (room : Covers host (selectorEarlyWork q)) :
    Covers host (Workspace.reserve candidate.prepared.flight candidate.prepared.proposal) := by
  apply room.trans
  unfold selectorEarlyWork
  rw [ite_eq_left admitted, resolved]
  exact schedule_member (by simp)

/-- Why the reached check stopped. In the historical quota arm the exact
diagnostic was appended in the same call that refused the candidate. -/
inductive SelectorStopCause where
  | route (reason : Refusal)
  | modernQuota (job limit : Nat)
  | ownerQuota (requested available issued : Nat)
  | early (reason : Failure)
  | late (meaning : Meaning) (authority : NU8AcceptanceSession.LateAuthority) (reason : Failure)
  | historicalAction (check : Zcash.Primitives.Ironwood.Input → Validation.Historical.Ironwood.LocalAuthorization.Verdict)
      (scope : Validation.Historical.MixedBlockValidation.Prepared)
      (negative : Zcash.Primitives.Historical.Job → Validation.Historical.Ironwood.LocalAuthorization.Error → Prop)
      (reason : Validation.Historical.Ironwood.LocalAuthorization.Error)
  | historicalQuota

def SelectorStopCause.reason : SelectorStopCause → Refusal
  | .route reason => reason
  | .modernQuota job limit => .modern (attemptQuota job limit)
  | .ownerQuota requested available spent => .modern (NU8BatchOwner.lifetimeQuota requested available spent)
  | .early reason => .modern reason
  | .late _ _ reason => .modern reason
  | .historicalAction _ _ _ reason => .historical (.localAction reason)
  | .historicalQuota => .historical .attemptBudget

inductive SelectorStopCause.Reached (e : Endpoint) (limit : Nat) (c : Controller) (x : Request)
    (s : World) : World → SelectorStopCause → Prop where
  | route {why : Refusal} (bad : Zcash.Experimental.NU8.Selection.route c.active.image = .error why) :
      SelectorStopCause.Reached e limit c x s s (.route why)
  | modernQuota (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .activation ∨
      Zcash.Experimental.NU8.Selection.route c.active.image = .ok .modern)
      (short : limit ≤ c.generation) :
      SelectorStopCause.Reached e limit c x s s (.modernQuota (modernScope c x).input.job limit)
  | ownerQuota {requested available issued : Nat} {check} {live : World → Prop}
      (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .activation ∨
        Zcash.Experimental.NU8.Selection.route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (chosen : e.action = some check)
      (entered : ∃ start, ModernStart s start ∧ live start ∧
        NU8AcceptanceSession.OwnerQuotaWorkerServices e.providers check (modernScope c x) c.session live start
          (NU8BatchOwner.lifetimeQuota requested available issued)) :
      SelectorStopCause.Reached e limit c x s t (.ownerQuota requested available issued)
  | early {why : Failure}
      (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .activation ∨
        Zcash.Experimental.NU8.Selection.route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (source :
      (¬ Supported (modernScope c x) ∧ why = domainFailure (modernScope c x)) ∨
      (Supported (modernScope c x) ∧ Economics.staged (Digest.send Digest.sha) (modernScope c x) = .error why) ∨
      (Supported (modernScope c x) ∧ ∃ candidate,
        Economics.staged (Digest.send Digest.sha) (modernScope c x) = .ok candidate ∧
        Header.prepare (modernScope c x) candidate.prepared.block = .error why)) :
      SelectorStopCause.Reached e limit c x s t (.early why)
  | late {m check why} {authority : NU8AcceptanceSession.LateAuthority} (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .activation ∨
      Zcash.Experimental.NU8.Selection.route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (chosen : e.action = some check) (selected : authority.Selected e.providers check)
      (interprets : authority.Interprets m)
      (source : NU8AcceptanceSession.LateRefusal authority (modernScope c x) why) :
      SelectorStopCause.Reached e limit c x s t (.late m authority why)
  | historicalAction {m check scope negative why}
      (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .historical)
      (source : SourceHistorical.ActionRefusal m (historicalParent c) x.block check scope negative why) :
      SelectorStopCause.Reached e limit c x s t (.historicalAction check scope negative why)
  | historicalQuota (lane : Zcash.Experimental.NU8.Selection.route c.active.image = .ok .historical)
      (short : limit ≤ c.generation)
      (row : HistoricalQuotaRecorded e.historical e.providers e.action e.attempts e.memo
        limit c.session (historicalParent c) x.block s t) :
      SelectorStopCause.Reached e limit c x s t .historicalQuota

/-- The private work that actually ran, at each actual predecessor and
world, followed by its source/operating cause, not a caller-chosen status. -/
inductive SelectorInterruption (e : Endpoint) (limit : Nat) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) :
    Controller → List Request → World → World → SelectorStopCause → Nat → Prop where
  | here (ran : checkM (e.validators limit) c x s = .ok (.error cause.reason) t)
      (causeAt : cause.Reached e limit c x s t) :
      SelectorInterruption e limit m recipes root paid c (x :: xs) s t cause 0
  | next (ok : Checked c x) (ran : checkM (e.validators limit) c x s = .ok (.ok ok) u)
      (source : RetainedPath m recipes root paid c.session (install ok).active)
      (tail : SelectorInterruption e limit m recipes root paid (install ok) xs u t cause k) :
      SelectorInterruption e limit m recipes root paid c (x :: xs) s t cause (k+1)

theorem SelectorInterruption.stopped {e limit m recipes root paid c xs s t cause k}
    (work : SelectorInterruption e limit m recipes root paid c xs s t cause k) (n : Nat) :
    Stopped Controller.generation (checkM (e.validators limit)) (@install) c xs n s t
      ⟨cause.reason,n + k,c.generation + k⟩ := by
  induction work generalizing n with
  | here ran _ => exact .here ran
  | next ok ran _ _ ih =>
    refine .next ok ran ?_
    have rest := ih (n+1)
    simpa only [install,Nat.add_assoc,Nat.add_comm 1] using rest

/-- Recover the exact failed occurrence without exposing any private
    accepted certificates beyond the reached source trace. -/
theorem SelectorInterruption.terminal {e limit m recipes root paid c xs s t cause k}
    (work : SelectorInterruption e limit m recipes root paid c xs s t cause k) :
    ∃ (actual : Controller) (x : Request) (u : World), xs[k]? = some x ∧
      actual.generation = c.generation + k ∧ actual.session = c.session ∧
      checkM (e.validators limit) actual x u = .ok (.error cause.reason) t ∧ cause.Reached e limit actual x u t := by
  induction work with
  | here ran reached => exact ⟨_,_,_,rfl,rfl,rfl,ran,reached⟩
  | next ok _ _ _ ih =>
    obtain ⟨actual,x,u,index,issued,session,ran,reached⟩ := ih
    refine ⟨actual,x,u,?_,?_,session,ran,reached⟩
    · exact index
    · simp only [install] at issued
      omega

/-- A receiving ordinal is checked only at its prior retained parent.
Registry refusals are computed without any dispatch. On a real check, the
supply belongs to the reported original and must fit the declared host. -/
def SelectorCompletionSupply (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) {live : World → Prop} (effects : NU8AttemptCapacity.Effects e.providers live)
    (host : Vector) (paid : OwnedEntry → Prop) (book : Book) (key : Owner) (x : Request)
    (budget : Nat) (s : World) : Prop :=
  ∀ parent, checkedAt book key x = .ok parent → ∃ price, Covers host price ∧
    SelectorEdgeSupply e m recipes deterministic effects host (book.current.generation + budget)
      paid (parentAt book parent) x s price

theorem SelectorCompletionSupply.run {e m recipes deterministic live host paid book key x budget s root}
    {effects : NU8AttemptCapacity.Effects e.providers live}
    (source : SelectorCompletionSupply e m recipes deterministic effects host paid book key x budget s)
    (initial : live s) :
    At (completeM (e.validators (book.current.generation + budget)) book key x) s
      (fun r t => live t ∧ r.1.current.active = book.current.active ∧
        ∀ next ∈ r.1.tips, next ∈ book.tips ∨ ∃ (parent : Tip) (ok : Checked (parentAt book parent) x),
          checkedAt book key x = .ok parent ∧ next = ⟨x.rank,(install ok).active⟩ ∧
          (RetainedPath m recipes root paid book.current.session parent.path →
            RetainedPath m recipes root paid book.current.session next.path)) := by
  unfold completeM
  cases registry : checkedAt book key x with
  | error status =>
    exact At.pure ⟨initial,rfl,fun _ mem => .inl mem⟩
  | ok parent =>
    obtain ⟨price,covered,supplied⟩ := source parent registry
    apply ((supplied.run (root := root)) covered initial).bind
    intro attempted t ⟨alive,landed⟩
    cases attempted with
    | error reason => exact At.pure ⟨alive,rfl,fun _ mem => .inl mem⟩
    | ok ok =>
      refine At.pure ⟨alive,rfl,?_⟩
      intro next mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact .inr ⟨parent,ok,rfl,rfl,landed⟩
      · exact .inl earlier

/-- Arbitrary finite suffix, indexed by source order, actual predecessor and
entry world. A successful turn determines the next world. On a failure
there is no tail service and no later work is required. -/
inductive SelectorSuffix (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) {live : World → Prop} (effects : NU8AttemptCapacity.Effects e.providers live)
    (host : Vector) (limit : Nat) (paid : OwnedEntry → Prop) (root : Branch.Path) :
    Controller → List Request → World → Vector → Prop where
  | done : SelectorSuffix e m recipes deterministic effects host limit paid root c [] s zero
  | next {c x xs s price envelope}
      (source : SelectorEdgeSupply e m recipes deterministic effects host limit paid c x s price)
      (cost : Checked c x → World → Vector) (bound : ∀ ok t, Covers envelope (cost ok t))
      (later : ∀ ok t, checkM (e.validators limit) c x s = .ok (.ok ok) t →
        RetainedPath m recipes root paid c.session (install ok).active → live t →
        SelectorSuffix e m recipes deterministic effects host limit paid root (install ok) xs t (cost ok t)) :
      SelectorSuffix e m recipes deterministic effects host limit paid root c (x :: xs) s (serial price envelope)

def SelectorSuffixOutcome (e : Endpoint) (limit : Nat) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (c : Controller) (xs : List Request)
    (n : Nat) (s t : World) : Except (Zcash.Chain.Retained.Stop Refusal) Controller → Prop
  | .ok out => out.session = c.session ∧ RetainedPath m recipes root paid c.session out.active ∧
      sequence out.active = sequence c.active ++ xs.map requestOriginal
  | .error stop => Stopped Controller.generation (checkM (e.validators limit)) (@install) c xs n s t stop

theorem SelectorSuffix.run {e m recipes deterministic live host limit paid root c xs s price n}
    {effects : NU8AttemptCapacity.Effects e.providers live}
    (source : SelectorSuffix e m recipes deterministic effects host limit paid root c xs s price)
    (cover : Covers host price) (initial : live s)
    (prior : RetainedPath m recipes root paid c.session c.active) :
    At (rebuildM (e.validators limit) c n xs) s
      (fun r t => live t ∧ SelectorSuffixOutcome e limit m recipes root paid c xs n s t r) := by
  induction source generalizing n with
  | done => exact At.pure ⟨initial,rfl,prior,by simp⟩
  | @next c x xs s price envelope source cost bound later ih =>
    obtain ⟨result,t,ran,alive,edge⟩ := source.run (root := root) (cover.trans (left _ _)) initial
    cases result with
    | error reason =>
      have stop := Stopped.here (generation := Controller.generation) (xs := xs) (n := n) (install := @install) ran
      exact ⟨_,t,stop.rebuild,alive,stop⟩
    | ok ok =>
      have child := edge prior
      obtain ⟨out,u,rebuilt,kept,rest⟩ := ih ok t ran child alive
        (n := n+1) (cover.trans ((right _ _).trans (bound ok t))) alive child
      refine ⟨out,u,?_,kept,?_⟩
      · simp only [rebuildM, Zcash.Chain.Retained.rebuildM]
        exact bind_run ran rebuilt
      · cases out with
        | error reason => exact .next ok ran rest
        | ok out =>
          obtain ⟨owner,valid,originals⟩ := rest
          exact ⟨owner,valid,by simpa only [sequence_install,List.map_cons,List.append_assoc,List.singleton_append]
            using originals⟩

theorem RetainedPath.selectorRewind {m recipes root paid session path generation keys base}
    (prior : RetainedPath m recipes root paid session path)
    (cut : rewind session generation path keys = .ok base) :
    RetainedPath m recipes root paid session base := by
  induction keys generalizing path with
  | nil =>
    cases cut
    exact prior
  | cons key keys ih =>
    cases prior with
    | start => simp [rewind, Zcash.Chain.Retained.rewind, pop] at cut
    | @historical p g x mode localSprout prior ok old lane image seen indexed
    | @modern p g x prior ok old lane _ image _ seen =>
      by_cases good : g < generation ∧ x.rank = key
      · exact ih prior (by simpa [rewind, Zcash.Chain.Retained.rewind, pop, install, before, good] using cut)
      · simp [rewind, Zcash.Chain.Retained.rewind, pop, install, before, good] at cut

/-- Only the original suffix of the currently nominated tip is funded.
The suffix service starts at the rewound common ancestor, not a separately
supplied branch state. Both valid and interrupted private suffixes may
inhabit the same source description. -/
structure SelectorReplacementSupply (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) {live : World → Prop} (effects : NU8AttemptCapacity.Effects e.providers live)
    (host : Vector) (paid : OwnedEntry → Prop) (root : Branch.Path)
    (book : Book) (tip : Tip) (budget : Nat) (line : String) (s : World) : Prop where
  domain : SupportedBook m recipes root paid book tip
  originals : RegisteredInputs book 0 (sequence book.current.active)
  suffix : ∃ demand, Covers host (publicationNeed line book tip demand) ∧
    ∀ base, rewind book.current.session book.current.generation book.current.active
      (handles book.current.active tip.path) = .ok base →
      SelectorSuffix e m recipes deterministic effects host (book.current.generation + budget) paid root
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) s demand

/-- An accepted publication records the exact same original path and
consensus phase as the real winner, its eligible greatest-work/tie
criterion, and a fresh check from the common ancestor. A refusal retains
the incumbent; it can still retire the generations actually dispatched. -/
inductive SelectorPublicationOutcome (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (root : Branch.Path) (paid : OwnedEntry → Prop) (book : Book) (key : Ticket)
    (budget : Nat) (s t : World) (r : Result) : Prop where
  | stale (same : r = ⟨book,.stale,0⟩) (world : t = s)
  | stopped (tip : Tip) (base : Path) (stop : Zcash.Chain.Retained.Stop Refusal)
      (nominated : nominate book = .ok tip) (current : key = ticket book tip)
      (common : rewind book.current.session book.current.generation book.current.active
        (handles book.current.active tip.path) = .ok base)
      (ran : Stopped Controller.generation (checkM (e.validators (book.current.generation + budget))) (@install)
        ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) 0 s t stop)
      (same : r = ⟨{book with current := {book.current with generation := stop.issued + 1}},
        classify stop.reason,stop.progress⟩)
  | published (tip : Tip)
      (nominated : nominate book = .ok tip) (current : key = ticket book tip)
      (best : Chain.Historical.Selection.Best score Tip.rank (eligible book) tip)
      (accepted : r.status = .published) (found : Matches r.book.current.active tip.path)
      (consensus : r.book.current.active.image.phase = tip.path.image.phase)
      (source : RetainedPath m recipes root paid r.book.current.session r.book.current.active)
      (originals : RegisteredInputs r.book 0 (sequence r.book.current.active))
      (keptTips : r.book.tips = book.tips) (keptJournal : r.book.journal = book.journal)
      (keptSession : r.book.current.session = book.current.session)
      (progress : r.progress = (replacement book.current.active tip.path).length)
      (fresh : ∃ (base : Path) (next : Controller),
        rewind book.current.session book.current.generation book.current.active
          (handles book.current.active tip.path) = .ok base ∧
        sequence base = (sequence tip.path).take (cut book.current.active tip.path) ∧
        Replayed (@install)
          (fun c x ok => ObservedEdge (e.validators (book.current.generation + budget)) c x ok.image)
          ⟨base,book.current.generation,book.current.session⟩ (replacement book.current.active tip.path) next ∧
        r.book.current = (if (replacement book.current.active tip.path).isEmpty then retire next else next))

theorem selector_stale_generation {v : Validators IO} {book : Book} {key : Ticket} {s : World}
    (retired : key.owner.generation ≠ book.current.generation) :
    publishM v book key s = .ok ⟨book,.stale,0⟩ s := by
  cases picked : nominate book with
  | error status => simp only [publishM,picked]; rfl
  | ok other =>
    have old : key ≠ ticket book other := fun eq => retired (congrArg (fun (t : Ticket) => t.owner.generation) eq)
    simp only [publishM,picked,old,↓reduceIte]
    rfl

private theorem classify_ne_published (reason : Refusal) : classify reason ≠ .published := by
  cases reason with
  | historical why =>
    unfold classify Chain.Historical.Selection.classify
    repeat' first | decide | split
  | modern why =>
    cases why <;> simp [classify]
    rename_i reason
    cases reason <;> simp [classify]
  | context => decide

theorem SelectorPublicationOutcome.winningTip {e m recipes root paid book key budget s t r}
    (source : SelectorPublicationOutcome e m recipes root paid book key budget s t r)
    (published : r.status = .published) :
    ∃ tip, nominate book = .ok tip ∧ key = ticket book tip ∧
      Chain.Historical.Selection.Best score Tip.rank (eligible book) tip ∧
      Matches r.book.current.active tip.path ∧ r.book.current.active.image.phase = tip.path.image.phase ∧
      RetainedPath m recipes root paid r.book.current.session r.book.current.active ∧
      r.progress = (replacement book.current.active tip.path).length := by
  cases source with
  | stale same _ =>
    rw [same] at published
    contradiction
  | stopped _ _ stop _ _ _ _ same =>
    rw [same] at published
    exact (classify_ne_published stop.reason published).elim
  | published tip nominated current best _ found state source _ _ _ _ progress _ =>
    exact ⟨tip,nominated,current,best,found,state,source,progress⟩

/-- Re-evaluate the saved ticket against the actual book. Only an exact
live ticket requires services at the old common ancestor. -/
def SelectorPublishSupply (e : Endpoint) (m : Meaning) (recipes : SourcePlan)
    (deterministic : Prop) {live : World → Prop} (effects : NU8AttemptCapacity.Effects e.providers live)
    (host : Vector) (paid : OwnedEntry → Prop) (root : Branch.Path)
    (book : Book) (key : Ticket) (budget : Nat) (line : String) (s : World) : Prop :=
  ∀ tip, nominate book = .ok tip → key = ticket book tip →
    SelectorReplacementSupply e m recipes deterministic effects host paid root book tip budget line s

theorem SelectorPublishSupply.run {e m recipes deterministic live host paid root book key budget line s}
    {effects : NU8AttemptCapacity.Effects e.providers live}
    (source : SelectorPublishSupply e m recipes deterministic effects host paid root book key budget line s)
    (initial : live s) :
    At (publishM (e.validators (book.current.generation + budget)) book key) s
      (fun r t => live t ∧ SelectorPublicationOutcome e m recipes root paid book key budget s t r) := by
  cases nominated : nominate book with
  | error status =>
    simp only [publishM,nominated]
    exact At.pure ⟨initial,.stale rfl rfl⟩
  | ok tip =>
    by_cases exactTicket : key = ticket book tip
    · obtain ⟨domain,originals,demand,covered,suffix⟩ := source tip nominated exactTicket
      obtain ⟨base,cut⟩ := selected_rewind book tip domain.live
      have settlement := RetainedSettlement.ofHistory domain.history nominated originals
      obtain ⟨before,common⟩ := settlement.rewind domain.history nominated cut
      have subtree := domain.history.current.selectorRewind cut
      have capacity : Covers host demand := covered.trans ((schedule_member
        (show schedule [selectionStorage book, selectionReplay book tip, demand] ∈ _ by simp)).trans
        (schedule_member (by simp)))
      obtain ⟨out,t,ran,active,after⟩ := (suffix base cut).run (n := 0) capacity initial subtree
      cases out with
      | error stop =>
        exact ⟨_,t,publish_stopped nominated exactTicket cut after,active,
          .stopped tip base stop nominated exactTicket cut after rfl⟩
      | ok next =>
        obtain ⟨session,source,inputs⟩ := after
        have agreement := settlement.matches common inputs source.spine
        let n := (replacement book.current.active tip.path).length
        let out := settle book.current n (.ok next)
        have installed : out.published.active = next.active ∧ out.published.session = next.session ∧ out.failure = none := by
          simp only [out,settle,Zcash.Chain.Retained.settle]
          split <;> exact ⟨rfl,rfl,trivial⟩
        have found : Matches out.published.active tip.path := installed.1.symm ▸ agreement
        have equation : finish book tip out = ⟨{book with current := out.published},.published,out.progress⟩ := by
          simp only [finish,installed.2.2,found,↓reduceIte]
        let result : Result := ⟨{book with current := out.published},.published,out.progress⟩
        have executed : publishM (e.validators (book.current.generation + budget)) book key s = .ok result t := by
          simp only [publishM,nominated,exactTicket,↓reduceIte,switchM,Zcash.Chain.Retained.switchM,cut]
          exact bind_run (bind_run ran rfl)
            (by change EST.Out.ok (finish book tip out) t = EST.Out.ok result t; rw [equation])
        have kept : RetainedPath m recipes root paid result.book.current.session result.book.current.active := by
          change RetainedPath m recipes root paid out.published.session out.published.active
          rw [installed.1,installed.2.1,session]
          exact source
        obtain ⟨winner,ancestor,fresh,winnerSelected,_,rewound,replayed,atController,_,progress⟩ :=
          publishIO executed (show result.status = .published from rfl)
        cases Except.ok.inj (winnerSelected.symm.trans nominated)
        exact ⟨result,t,executed,active,.published tip nominated exactTicket
          (Registry.winner_best (Registry.nomination nominated).1) rfl found
          (kept.spine.consensus settlement.selected found.1) kept
          (RegisteredInputs.installed domain.history nominated found rfl rfl) rfl rfl (installed.2.1.trans session)
          progress ⟨ancestor,fresh,rewound,(settlement.rewind domain.history nominated rewound).2,replayed,atController⟩⟩
    · simp only [publishM,nominated,exactTicket,↓reduceIte]
      exact At.pure ⟨initial,.stale rfl rfl⟩

end Zcash.Runtime.NU8Capacity.Selection
