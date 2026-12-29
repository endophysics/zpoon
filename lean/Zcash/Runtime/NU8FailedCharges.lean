module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Runtime.NU8WorkerLedger
public import Zcash.Runtime.NU8BatchWireTrace

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch ShieldedState

abbrev WorkerOutput (α : Type) := EST.Out IO.Error IO.RealWorld α

@[expose] def workerExit (result : WorkerOutput α) : World := match result with
  | .ok _ w | .error _ w => w

private abbrev exit {α : Type} := @workerExit α

/-- A subaction entered by following the actual IO control flow from `root`.
In particular, bind and exception continuations require a return equation. -/
inductive EnteredAt (root : IO α) (start : World) : {β : Type} → IO β → World → Prop where
  | here : EnteredAt root start root start
  | bindFirst {x : IO β} {f : β → IO γ} :
      EnteredAt root start (x >>= f) u → EnteredAt root start x u
  | bindNext {x : IO β} {f : β → IO γ} :
      EnteredAt root start (x >>= f) u → x u = .ok a v → EnteredAt root start (f a) v
  | tryBody {x : IO β} {f : IO.Error → IO β} :
      EnteredAt root start (try x catch e => f e) u → EnteredAt root start x u
  | catchNext {x : IO β} {f : IO.Error → IO β} :
      EnteredAt root start (try x catch e => f e) u → x u = .error e v →
        EnteredAt root start (f e) v
  | finallyBody {x : IO β} {cleanup : IO γ} :
      EnteredAt root start (tryFinally x cleanup) u → EnteredAt root start x u
  | finallyNext {x : IO β} {cleanup : IO γ} :
      EnteredAt root start (tryFinally x cleanup) u → EnteredAt root start cleanup (workerExit (x u))

/-- The selected attempt, including its initial IO world. -/
structure WorkerSite where
  session : Nat
  logs : IO.Ref (Array Json)
  scope : Scope
  start : World

abbrev WorkerSite.Enters (s : WorkerSite) (d : Deployment) (x : IO α) (u : World) :=
  EnteredAt (selectedAttempt d.providers s.session s.logs s.scope) s.start x u

/-- A non-owner operation does not change the accounted history other than
through legal interleaving. Both IO exit forms have an after-world. -/
@[expose] def PassiveAt (d : Deployment) (action : IO α) (u : World) : Prop :=
  (d.lock.state u).Continues (d.lock.state (workerExit (action u)))

def workerFull (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck d.providers (config.observe d.providers)

def workerResidual (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (config.observe d.providers)

/-- The selected collector's actual wire call, before interpreting any of its
owner callbacks. Keeping both worlds accommodates subsequent worker failure. -/
structure FailedWireCall (d : Deployment) where
  plan : Parallel.Plan
  token : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  log : IO.Ref (List Json)
  config : Configuration
  start : World
  finish : World
  result : Except Failure (List (Batch.Reply plan))
  returned : NU8BatchWire.run d.handle token limits d.providers.shielded log
    (workerFull d config) (workerResidual d config) start = .ok result finish

abbrev FailedWireCall.action {d : Deployment} (c : FailedWireCall d) :=
  NU8BatchWire.run d.handle c.token c.limits d.providers.shielded c.log
    (workerFull d c.config) (workerResidual d c.config)

/-- The gaps between reached wire calls consist of legal owner steps, not
assumed preservation of any command-local charge. -/
inductive WireTimeline (d : Deployment) (site : WorkerSite) :
    World → List (FailedWireCall d) → World → Prop where
  | passive : (d.lock.state u).Continues (d.lock.state v) → WireTimeline d site u [] v
  | wire (c : FailedWireCall d) (entered : site.Enters d c.action c.start) :
      WireTimeline d site u calls c.start → (d.lock.state c.finish).Continues (d.lock.state v) →
      WireTimeline d site u (calls ++ [c]) v

private theorem WireTimeline.after {d : Deployment} {calls : List (FailedWireCall d)}
    (a : WireTimeline d site u calls v)
    (b : (d.lock.state v).Continues (d.lock.state w)) : WireTimeline d site u calls w := by
  cases a with
  | passive past => exact .passive (past.trans b)
  | wire call entered past future => exact .wire call entered past (future.trans b)

private theorem WireTimeline.append {d : Deployment} {xs ys : List (FailedWireCall d)}
    (a : WireTimeline d site u xs v) (b : WireTimeline d site v ys w) :
    WireTimeline d site u (xs ++ ys) w := by
  induction b with
  | passive more => simpa only [List.append_nil] using a.after more
  | wire call entered previous future ih =>
    simpa only [List.append_assoc] using WireTimeline.wire call entered ih future

/-- Reads and updates are restricted to worker log and limit types: neither
the owner mutex state nor the lifetime cell is covered. `Enters` additionally
restricts both these operations and fresh allocation to the actual worker. -/
inductive WorkerRef : Type → Prop where
  | jsonArray : WorkerRef (Array Json)
  | strings : WorkerRef (Array String)
  | fields : WorkerRef (List (String × Json))
  | rows : WorkerRef (List Json)
  | limits : WorkerRef NU8MixedShieldedWire.Limits
  | cap : WorkerRef Nat

def workerClose (d : Deployment) : IO Unit := NU8Acceptance.close d.providers

def Configuration.installLifetime (c : Configuration) (d : Deployment) (token : NU8BatchOwner.Token plan) :
    IO Unit := c.lifetime.set (some (lifetimeHooks d.handle token))

/-- Reached allocation of the lifetime cell used by this configuration. -/
def Configuration.FreshLifetime (c : Configuration) (d : Deployment) (site : WorkerSite)
    (u v : World) : Prop :=
  let make := (IO.mkRef none : IO (IO.Ref (Option NU8Acceptance.BatchLifetime)))
  site.Enters d make u ∧ make u = .ok c.lifetime v

/-- Site of an actual read of this configuration's lifetime reference. -/
def Configuration.ReadsLifetime (c : Configuration) (d : Deployment) (site : WorkerSite) (u : World) : Prop :=
  site.Enters d (c.lifetime.get : IO _) u

/-- Public representation of the two stored actions; neither is run by a
read. The representation places no restriction on the actions themselves. -/
abbrev LifetimeValue := Option (IO Bool × IO Unit)

private def lifetimeValue (value : Option NU8Acceptance.BatchLifetime) : LifetimeValue :=
  value.map fun h => (h.claim, h.retire)

def Configuration.readLifetime (c : Configuration) (u : World) : WorkerOutput LifetimeValue :=
  match (c.lifetime.get : IO _) u with
  | .ok h v => .ok (lifetimeValue h) v
  | .error e v => .error e v

abbrev ownerLifetime (d : Deployment) (token : NU8BatchOwner.Token plan) : LifetimeValue :=
  some (NU8BatchOwner.claim d.handle token, NU8BatchOwner.retire d.handle token)

/-- Connect the public lifetime observations to IO-reference semantics
without exposing the worker's private payload representation. -/
theorem Configuration.lifetime_reference (c : Configuration) (d : Deployment) :
    ∃ (α : Type) (ref : IO.Ref α) (initial : α) (decode : α → LifetimeValue),
      decode initial = none ∧
      (∀ {site u v}, c.FreshLifetime d site u v ↔
        site.Enters d (IO.mkRef initial : IO (IO.Ref α)) u ∧
          (IO.mkRef initial : IO (IO.Ref α)) u = .ok ref v) ∧
      (∀ {site u}, c.ReadsLifetime d site u ↔ site.Enters d (ref.get : IO α) u) ∧
      (∀ u, c.readLifetime u = match (ref.get : IO α) u with
        | .ok value v => .ok (decode value) v
        | .error e v => .error e v) ∧
      (∀ {p} (token : NU8BatchOwner.Token p), ∃ value, decode value = ownerLifetime d token ∧
        c.installLifetime d token = (ref.set value : IO Unit)) := by
  refine ⟨_, c.lifetime, none, lifetimeValue, rfl, fun {_ _ _} => Iff.rfl,
    fun {_ _} => Iff.rfl, fun _ => rfl, ?_⟩
  intro p token
  exact ⟨some (lifetimeHooks d.handle token), rfl, rfl⟩

/-- The exact non-owner call sites of the opted-in branch, plus the opaque
ordinary worker branch. All are additionally restricted by `WorkerSite.Enters`. -/
inductive NonOwnerOp (d : Deployment) (site : WorkerSite) : {α : Type} → IO α → Prop where
  | makeRef (x : α) : NonOwnerOp d site (IO.mkRef x : IO (IO.Ref α))
  | readRef (kind : WorkerRef α) (r : IO.Ref α) : NonOwnerOp d site (r.get : IO α)
  | setRef (kind : WorkerRef α) (r : IO.Ref α) (x : α) : NonOwnerOp d site (r.set x : IO Unit)
  | modifyRef (kind : WorkerRef α) (r : IO.Ref α) (f : α → α) : NonOwnerOp d site (r.modify f : IO Unit)
  | readMode : NonOwnerOp d site (NU8BatchOwner.mode d.handle)
  | report : NonOwnerOp d site (NU8BatchOwner.report d.handle)
  | ordinary : NonOwnerOp d site (ordinaryAttempt d.providers site.session site.logs site.scope)
  | allocateSapling : NonOwnerOp d site d.providers.sapling.allocateJob
  | allocateAction : NonOwnerOp d site d.providers.action.allocateJob
  | close : NonOwnerOp d site (workerClose d)
  | pool (plan) : NonOwnerOp d site (NU8ParallelPool.create plan)
  | poolReport (pool) : NonOwnerOp d site (NU8ParallelPool.Pool.report pool)
  | ordinaryScripts (id packet prepared bound) :
      NonOwnerOp d site (NU8Transparent.collect d.providers.scripts id packet prepared bound)
  | parallelScripts (pool id packet prepared bound) :
      NonOwnerOp d site (NU8ParallelVM.collect pool d.providers.scripts id packet prepared bound)
  | ordinaryRecovery (job trace) :
      NonOwnerOp d site (NU8Recovery.selected d.providers.recoveryMode d.providers.shielded job trace)
  | parallelRecovery (pool job trace) :
      NonOwnerOp d site (NU8ParallelWire.recoverySelected pool d.providers.recoveryMode d.providers.shielded job trace)
  | header (c : Configuration) (candidate : Block.Result) :
      NonOwnerOp d site (Header.checkM (c.backend d.providers site.session d.handle).ordinary.header site.scope candidate)
  | milestone (c : Configuration) (step : String) :
      NonOwnerOp d site ((c.backend d.providers site.session d.handle).ordinary.milestone step)
  | trees (c : Configuration) (candidate : Economics.Candidate) (w : Work) :
      NonOwnerOp d site (let b := (c.backend d.providers site.session d.handle).ordinary
        Trees.run b.sapling b.action (saplingContext site.scope b.treeJob candidate)
          (actionContext site.scope b.treeJob candidate) w.effects.inputs)
  | compare (c : Configuration) (mmr) :
      NonOwnerOp d site ((c.backend d.providers site.session d.handle).ordinary.compare mmr)

/-- Reached operations other than lifetime reads or writes. Owner primitives
may advance the owner state but must not overwrite the worker's fresh cell. -/
inductive AwayFromLifetime (d : Deployment) (site : WorkerSite) : {α : Type} → IO α → Prop where
  | other : NonOwnerOp d site x → AwayFromLifetime d site x
  | begin (p) : AwayFromLifetime d site (NU8BatchOwner.begin d.handle p)
  | claim (token : NU8BatchOwner.Token p) : AwayFromLifetime d site (NU8BatchOwner.claim d.handle token)
  | retire (token : NU8BatchOwner.Token p) : AwayFromLifetime d site (NU8BatchOwner.retire d.handle token)
  | wire (token : NU8BatchOwner.Token p) (limits log config) :
      AwayFromLifetime d site (NU8BatchWire.run d.handle token limits d.providers.shielded log
        (workerFull d config) (workerResidual d config))

/-- Allocation/read/write and isolation laws for this invocation's fresh cell.
A model licenses only operations entered by this worker. In particular it says
nothing about reads in other executions, or any intermediate writes by them. -/
structure LifetimeModel (d : Deployment) (site : WorkerSite) (c : Configuration) (fresh : World) where
  value : World → LifetimeValue
  initialized : value fresh = none
  isolated : ∀ {α} {x : IO α} {u}, AwayFromLifetime d site x → site.Enters d x u →
    value (workerExit (x u)) = value u
  read : ∀ {u}, c.ReadsLifetime d site u → match c.readLifetime u with
    | .ok h v => h = value u ∧ value v = value u
    | .error _ v => value v = value u
  set : ∀ {p} (token : NU8BatchOwner.Token p) {u}, site.Enters d (c.installLifetime d token) u →
    match c.installLifetime d token u with
    | .ok _ v => value v = ownerLifetime d token
    | .error _ v => value v = value u

abbrev WireVisit (w : FailedWireCall d) :=
  NU8BatchWire.Visit d.handle w.token (workerFull d w.config) (workerResidual d w.config)

abbrev WireVisits (w : FailedWireCall d) :=
  NU8BatchWire.Visits d.handle w.token (workerFull d w.config) (workerResidual d w.config)

/-- Only the observation actually reached within this visit is framed. -/
inductive WireVisitOp {d : Deployment} {w : FailedWireCall d} :
    {r : NU8BatchWire.Request w.plan} → {packet : Json} → {u v : World} →
    {result : Except Failure (Batch.Reply w.plan)} → {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    (visit : WireVisit w r packet u v result calls) → IO (Except Failure Unit) → World → Prop where
  | full {r : NU8BatchWire.Request w.plan} {slot : r.group = none}
      {decoded : NU8MixedShieldedWire.decodeEvidence packet = .ok e}
      {ran : workerFull d w.config r.position r.job e u = .ok decision v} :
      WireVisitOp (w := w) (.fullCheck slot decoded ran) (workerFull d w.config r.position r.job e) u
  | residual {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.error f) v} :
      WireVisitOp (w := w) (.residualCheck slot decoded cards associated ran)
        (workerResidual d w.config r.position r.job e) u
  | negative {r : NU8BatchWire.Request w.plan} {slot : r.group = some group}
      {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e} {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.ok ()) v}
      {negative : (Batch.Residual.mk e.derived proof binding).accepted = false} :
      WireVisitOp (w := w) (.residualNegative slot decoded cards associated ran negative)
        (workerResidual d w.config r.position r.job e) u
  | owner {r : NU8BatchWire.Request w.plan} {call : NU8BatchWire.OwnerCall d.handle w.token}
      {slot : r.group = some call.group} {decoded : NU8MixedShieldedWire.decodeResidual packet = .ok e}
      {cards : e.receipts = [proof,binding]}
      {associated : (Batch.Residual.mk e.derived proof binding).associated call.group = true}
      {ran : workerResidual d w.config r.position r.job e u = .ok (.ok ()) call.atWorld}
      {accepted : (Batch.Residual.mk e.derived proof binding).accepted = true} :
      WireVisitOp (w := w) (.owner call slot decoded cards associated ran accepted)
        (workerResidual d w.config r.position r.job e) u

inductive WireVisitsOp {d : Deployment} {w : FailedWireCall d} :
    {steps : List (NU8BatchWire.Request w.plan × Json)} → {u v : World} →
    {result : Except Failure (List (Batch.Reply w.plan))} →
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)} →
    (visits : WireVisits w steps u v result calls) → IO (Except Failure Unit) → World → Prop where
  | stop {visit : WireVisit w r packet u v (.error e) calls} {rest : List (NU8BatchWire.Request w.plan × Json)} :
      WireVisitOp (w := w) visit x s → WireVisitsOp (w := w) (.stop (rest := rest) visit) x s
  | first {visit : WireVisit w r packet u v (.ok answer) first} {tail : WireVisits w rest v z result more} :
      WireVisitOp (w := w) visit x s → WireVisitsOp (w := w) (.next visit tail) x s
  | later {visit : WireVisit w r packet u v (.ok answer) first} {tail : WireVisits w rest v z result more} :
      WireVisitsOp (w := w) tail x s → WireVisitsOp (w := w) (.next visit tail) x s

/-- These laws apply to a particular worker entry only. Native/owner IO must
return normally at the listed boundaries; typed worker failures are allowed.
The lifetime model is constructed only after reaching the actual allocation. -/
structure ScopedFailureFrame (d : Deployment) (site : WorkerSite) : Prop where
  passive : ∀ {α} {x : IO α} {u}, NonOwnerOp d site x → site.Enters d x u → PassiveAt d x u
  lifetime : ∀ (c : Configuration) {u v}, c.FreshLifetime d site u v → Nonempty (LifetimeModel d site c v)
  readLifetime : ∀ (c : Configuration) {u}, c.ReadsLifetime d site u →
    (d.lock.state u).Continues (d.lock.state (workerExit (c.readLifetime u)))
  setLifetime : ∀ (c : Configuration) {p} (token : NU8BatchOwner.Token p) {u},
    site.Enters d (c.installLifetime d token) u → PassiveAt d (c.installLifetime d token) u
  beginReturns : ∀ p {u}, site.Enters d (NU8BatchOwner.begin d.handle p) u →
    ∃ token v, NU8BatchOwner.begin d.handle p u = .ok token v
  claimReturns : ∀ {p} (token : NU8BatchOwner.Token p) {u}, site.Enters d (NU8BatchOwner.claim d.handle token) u →
    ∃ claimed v, NU8BatchOwner.claim d.handle token u = .ok claimed v
  retireReturns : ∀ {p} (token : NU8BatchOwner.Token p) {u}, site.Enters d (NU8BatchOwner.retire d.handle token) u →
    ∃ v, NU8BatchOwner.retire d.handle token u = .ok () v
  wireReturns : ∀ {p} (token : NU8BatchOwner.Token p) limits log config {u},
    let x := NU8BatchWire.run d.handle token limits d.providers.shielded log (workerFull d config)
      (workerResidual d config)
    site.Enters d x u → ∃ answer v, x u = .ok answer v
  wireExchange : ∀ (w : FailedWireCall d), site.Enters d w.action w.start →
    ∀ {requests}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      PassiveAt d (NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded
        (requests.map (·.packet)) w.log) w.start
  wireCheck : ∀ (w : FailedWireCall d), site.Enters d w.action w.start →
    ∀ {requests packets u calls x s}, NU8BatchWire.requestsFor w.plan w.limits = .ok requests →
      NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded (requests.map (·.packet)) w.log w.start =
        .ok (.ok packets) u →
      ∀ {visits : WireVisits w (requests.zip packets) u w.finish w.result calls},
        WireVisitsOp (w := w) visits x s → PassiveAt d x s

abbrev FailureFrame (d : Deployment) (session : Nat) (logs : IO.Ref (Array Json)) (q : Scope) (u : World) :=
  ScopedFailureFrame d ⟨session, logs, q, u⟩

/-- The verifier learns lifetime contents from initialization and the actual
installation step, never by assuming that a future read contains owner hooks. -/
private inductive Binding (d : Deployment) (site : WorkerSite) (c : Configuration) : LifetimeValue → Prop where
  | empty : Binding d site c none
  | installed (token : NU8BatchOwner.Token p) (entered : site.Enters d (c.installLifetime d token) u)
      (ran : c.installLifetime d token u = .ok () v) : Binding d site c (ownerLifetime d token)

private structure Tracking (d : Deployment) (site : WorkerSite) where
  Holds : World → Prop
  keep : ∀ {α} {x : IO α} {u}, AwayFromLifetime d site x → site.Enters d x u →
    Holds u → Holds (exit (x u))

private def Tracking.before (d : Deployment) (site : WorkerSite) : Tracking d site :=
  ⟨fun _ => True, fun _ _ _ => trivial⟩

private def Tracking.lifetime {d site c fresh} (m : LifetimeModel d site c fresh) : Tracking d site :=
  ⟨fun u => Binding d site c (m.value u), fun op entered h => m.isolated op entered ▸ h⟩

variable {d : Deployment} {site : WorkerSite}

-- Use a data witness: each reached wire contributes exactly one call.
private def Tracks (g : Tracking d site) (x : IO α) : Type :=
  ∀ u, site.Enters d x u → g.Holds u →
    {calls : List (FailedWireCall d) // WireTimeline d site u calls (exit (x u)) ∧ g.Holds (exit (x u))}

private def Tracks.passive {g : Tracking d site} (frame : ScopedFailureFrame d site) (op : NonOwnerOp d site x) :
    Tracks g x :=
  fun _ entered h => ⟨[], .passive (frame.passive op entered), g.keep (.other op) entered h⟩

private def Tracks.pure {g : Tracking d site} {a : α} : Tracks g (pure a : IO α) :=
  fun _ _ h => ⟨[], .passive .same, h⟩

private def Tracks.skip {g : Tracking d site} {a : α} {f : α → IO β} (tail : Tracks g (f a)) :
    Tracks g ((Pure.pure a : IO α) >>= f) :=
  fun u entered h => tail u (.bindNext entered rfl) h

private def Tracks.bindReached {g : Tracking d site} {x : IO α} {f : α → IO β} (first : Tracks g x)
    (rest : ∀ a u v, x u = .ok a v → site.Enters d x u → site.Enters d (f a) v → g.Holds v →
      {calls // WireTimeline d site v calls (exit (f a v)) ∧ g.Holds (exit (f a v))}) :
    Tracks g (x >>= f) := by
  intro u entered h
  obtain ⟨calls, first, held⟩ := first u (.bindFirst entered) h
  change {calls // WireTimeline d site u calls (exit (EST.bind x f u)) ∧ g.Holds (exit (EST.bind x f u))}
  cases eq : x u with
  | error e v =>
    simp only [eq, EST.bind, exit, workerExit] at first held ⊢
    exact ⟨calls, first, held⟩
  | ok a v =>
    simp only [eq, EST.bind, exit, workerExit] at first held ⊢
    obtain ⟨tail, last, done⟩ := rest a u v eq (.bindFirst entered) (.bindNext entered eq) held
    exact ⟨calls ++ tail, first.append last, done⟩

private def Tracks.bind {g : Tracking d site} {x : IO α} {f : α → IO β} (first : Tracks g x)
    (rest : ∀ a, Tracks g (f a)) : Tracks g (x >>= f) :=
  first.bindReached fun a _ v _ _ => rest a v

private def Tracks.catch {g : Tracking d site} {x : IO α} {f : IO.Error → IO α} (first : Tracks g x)
    (rest : ∀ e, Tracks g (f e)) : Tracks g (try x catch e => f e) := by
  intro u entered h
  obtain ⟨calls, first, held⟩ := first u (.tryBody entered) h
  change {calls // WireTimeline d site u calls (exit (EST.tryCatch x f u)) ∧ g.Holds (exit (EST.tryCatch x f u))}
  cases eq : x u with
  | ok a v =>
    simp only [EST.tryCatch, eq, exit, workerExit] at first held ⊢
    exact ⟨calls, first, held⟩
  | error e v =>
    simp only [EST.tryCatch, eq, exit, workerExit] at first held ⊢
    obtain ⟨tail, last, done⟩ := rest e v (.catchNext entered eq) held
    exact ⟨calls ++ tail, first.append last, done⟩

set_option linter.auxLemma false in
private def Tracks.finally {g : Tracking d site} {x : IO α} {cleanup : IO β} (first : Tracks g x)
    (last : Tracks g cleanup) : Tracks g (tryFinally x cleanup) := by
  intro u entered h
  obtain ⟨calls, tracked, held⟩ := first u (.finallyBody entered) h
  obtain ⟨tail, done, safe⟩ := last (exit (x u)) (.finallyNext entered) held
  change {cs // WireTimeline d site u cs (exit (EST.bind _ _ u)) ∧ g.Holds (exit (EST.bind _ _ u))}
  simp only [MonadFinally.tryFinally', instMonadFinallyEIO._aux_1, EST.bind]
  cases eq : x u <;> simp only [eq, exit, workerExit] at tracked done safe ⊢
  all_goals
    rename_i value w
    cases hx : cleanup w <;> simp only [hx] at done safe ⊢
    all_goals exact ⟨calls ++ tail, tracked.append done, safe⟩

local macro "tracking_ref " frame:term : tactic =>
  `(tactic| first
    | exact Tracks.passive $frame (.makeRef _)
    | exact Tracks.passive $frame (.readRef (by constructor) _)
    | exact Tracks.passive $frame (.setRef (by constructor) _ _)
    | exact Tracks.passive $frame (.modifyRef (by constructor) _ _))

private def Tracks.begin {g : Tracking d site} (frame : ScopedFailureFrame d site) (p : Parallel.Plan) :
    Tracks g (NU8BatchOwner.begin d.handle p) := by
  intro u entered h
  refine ⟨[], .passive ?_, g.keep (.begin p) entered h⟩
  obtain ⟨_,_,ran⟩ := frame.beginReturns p entered
  simpa only [ran, exit, workerExit] using d.lock.begin_history ran

private noncomputable def Tracks.wire {g : Tracking d site} (frame : ScopedFailureFrame d site) {plan}
    (token : NU8BatchOwner.Token plan) limits log config :
    Tracks g (NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config)) := by
  intro u entered h
  have kept := g.keep (.wire token limits log config) entered h
  cases ran : NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) u with
  | error =>
    exfalso
    obtain ⟨_,_,total⟩ := frame.wireReturns token limits log config entered
    rw [ran] at total
    cases total
  | ok result v =>
    let call : FailedWireCall d := ⟨plan,token,limits,log,config,u,v,result,ran⟩
    exact ⟨[call], .wire call entered (.passive .same) .same, by
      simpa only [ran, exit, workerExit] using kept⟩

private def Tracks.install (frame : ScopedFailureFrame d site) (m : LifetimeModel d site c fresh)
    (token : NU8BatchOwner.Token p) : Tracks (Tracking.lifetime m) (c.installLifetime d token) := by
  intro u entered h
  refine ⟨[], .passive (frame.setLifetime c token entered), ?_⟩
  have set := m.set token entered
  cases eq : c.installLifetime d token u with
  | ok a v =>
    cases a
    simp only [eq, exit, workerExit, Tracking.lifetime] at set ⊢
    exact set ▸ Binding.installed token entered eq
  | error e v =>
    simp only [eq, exit, workerExit, Tracking.lifetime] at set ⊢
    exact set ▸ h

private def Tracks.load (frame : ScopedFailureFrame d site) (m : LifetimeModel d site c fresh) :
    Tracks (Tracking.lifetime m) (c.lifetime.get : IO _) := by
  intro u entered h
  have passive := frame.readLifetime c entered
  have read := m.read entered
  refine ⟨[], .passive ?_, ?_⟩ <;> cases eq : (c.lifetime.get : IO _) u <;>
    simp only [Configuration.readLifetime, eq, exit, workerExit, Tracking.lifetime] at passive read ⊢
  · exact passive
  · exact passive
  · rw [read.2]; exact h
  · rw [read]; exact h

private theorem loaded_binding (m : LifetimeModel d site c fresh)
    (entered : c.ReadsLifetime d site u) (loaded : (c.lifetime.get : IO _) u = .ok (some hooks) v)
    (h : (Tracking.lifetime m).Holds v) :
    ∃ (p : Parallel.Plan) (token : NU8BatchOwner.Token p), hooks = lifetimeHooks d.handle token := by
  have read := m.read entered
  simp only [Configuration.readLifetime, loaded, lifetimeValue, Option.map_some] at read
  have binding : Binding d site c (some (hooks.claim, hooks.retire)) := by
    rw [read.1, ← read.2]
    exact h
  generalize eq : some (hooks.claim, hooks.retire) = value at binding
  cases binding with
  | empty => cases eq
  | installed token _ _ =>
    have same := Option.some.inj eq
    refine ⟨_,token,?_⟩
    cases hooks
    cases same
    rfl

private def Tracks.withTransparent {g : Tracking d site} {engines : NU8Acceptance.Engines} {logs : NU8Acceptance.Log}
    {next : NU8Transparent.Collected → IO (Except Failure α)} (frame : ScopedFailureFrame d site)
    (scripts : ∀ id packet prepared bound,
      NonOwnerOp d site (engines.scripts d.providers.scripts id packet prepared bound))
    (tail : ∀ t, Tracks g (next t)) :
    Tracks g (NU8Acceptance.withTransparent engines d.providers session logs candidate next) := by
  unfold NU8Acceptance.withTransparent
  dsimp only
  split
  · apply Tracks.bind (by tracking_ref frame); intro _
    apply Tracks.bind (by tracking_ref frame); intro bound
    apply Tracks.bind (Tracks.passive frame (scripts _ _ _ bound)); intro answer
    cases answer with
    | error e => cases e <;>
        first | apply Tracks.bind (by tracking_ref frame); intro _; exact Tracks.pure | exact Tracks.pure
    | ok observed =>
      by_cases empty : observed.old.records.isEmpty = true <;> simp only [empty, ↓reduceIte]
      case' neg => apply Tracks.bind (by tracking_ref frame); intro _
      all_goals
        apply Tracks.skip
        apply Tracks.bind (by tracking_ref frame); intro _
        split
        · exact Tracks.pure
        · exact tail observed
  · exact Tracks.pure

private noncomputable def Tracks.collect {d : Deployment} (frame : ScopedFailureFrame d site)
    {config : Configuration} (m : LifetimeModel d site config fresh) (plan : Parallel.Plan) :
    Tracks (Tracking.lifetime m) (NU8Acceptance.collectBatch d.providers d.handle config.log (config.observe d.providers)
      config.lifetime plan) := by
  unfold NU8Acceptance.collectBatch
  dsimp only
  split
  case' h_1 => apply Tracks.withTransparent frame NonOwnerOp.ordinaryScripts
  case' h_2 =>
    apply Tracks.bind (Tracks.passive frame (.pool plan)); intro pool
    apply Tracks.finally
    case last =>
      apply Tracks.bind (Tracks.passive frame (.poolReport pool)); intro _
      tracking_ref frame
    apply Tracks.withTransparent frame (NonOwnerOp.parallelScripts pool)
  all_goals
    intro t
    apply Tracks.bind (by tracking_ref frame); intro trace
    apply Tracks.bind (by tracking_ref frame); intro limits
    by_cases empty : plan.shielded.isEmpty = true <;> simp only [empty, ↓reduceIte]
    case' neg => apply Tracks.bind (by tracking_ref frame); intro _
    all_goals
      apply Tracks.bind (Tracks.begin frame plan); intro token
      apply Tracks.bind (Tracks.install frame m token); intro _
      apply Tracks.bind (Tracks.wire frame token limits trace config); intro result
      apply Tracks.bind (by tracking_ref frame); intro rows
      cases result with
      | error e =>
        by_cases empty : rows.isEmpty = true <;> simp only [empty, ↓reduceIte]
        · exact Tracks.pure
        · apply Tracks.bind (by tracking_ref frame); intro _
          exact Tracks.pure
      | ok replies =>
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.skip
        apply Tracks.bind (by tracking_ref frame); intro recoveryTrace
        apply Tracks.bind (Tracks.passive frame (by first
          | exact .ordinaryRecovery _ recoveryTrace
          | exact .parallelRecovery _ _ recoveryTrace))
        intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        exact Tracks.pure

private theorem Configuration.collect_eq {p : NU8Acceptance.Providers} (c : Configuration) (session : Nat)
    (h : NU8BatchOwner.Handle) :
    (c.backend p session h).collect = NU8Acceptance.collectBatch p h c.log (c.observe p) c.lifetime :=
  rfl

private noncomputable def Tracks.validate (frame : ScopedFailureFrame d site) {c : Configuration}
    (m : LifetimeModel d site c fresh) :
    Tracks (Tracking.lifetime m) (validateBatchM (c.backend d.providers site.session d.handle) site.scope) := by
  unfold validateBatchM validateWithM
  split
  case' h_2 => exact Tracks.pure
  apply Tracks.bind (Tracks.passive frame (.milestone c "admitted")); intro _
  split
  case' h_1 => exact Tracks.pure
  rename_i _ candidate _
  apply Tracks.bind (Tracks.passive frame (.milestone c "prepared")); intro _
  apply Tracks.bind (Tracks.passive frame (.header c _)); intro header
  split
  case' h_1 => exact Tracks.pure
  rename_i _ work _
  apply Tracks.bind (Tracks.passive frame (.milestone c "planned")); intro _
  apply Tracks.bind
  case first =>
    unfold readBatch
    dsimp only
    rw [Configuration.collect_eq]
    apply Tracks.bind (Tracks.collect frame m _); intro answer
    cases answer with
    | error => exact Tracks.pure
    | ok =>
      apply Tracks.bind (Tracks.passive frame (.milestone c "collected")); intro _
      exact Tracks.pure
  intro checked
  cases checked with
  | error => exact Tracks.pure
  | ok pair =>
    obtain ⟨auth, assurance⟩ := pair
    apply Tracks.bind (Tracks.passive frame (.milestone c "authorized")); intro _
    apply Tracks.bind (Tracks.passive frame (.trees c candidate work)); intro built
    cases built with
    | error => exact Tracks.pure
    | ok trees =>
      apply Tracks.bind (Tracks.passive frame (.milestone c "built")); intro _
      split
      case' h_1 => exact Tracks.pure
      apply Tracks.bind (Tracks.passive frame (.milestone c "constructed")); intro _
      apply Tracks.bind (Tracks.passive frame (.compare c _)); intro answer
      split <;> exact Tracks.pure

private def Tracks.claim {g : Tracking d site} (frame : ScopedFailureFrame d site) (token : NU8BatchOwner.Token plan) :
    Tracks g (NU8BatchOwner.claim d.handle token) := by
  intro u entered h
  refine ⟨[], .passive ?_, g.keep (.claim token) entered h⟩
  obtain ⟨_,_,ran⟩ := frame.claimReturns token entered
  simpa only [ran, exit, workerExit] using d.lock.claim_history ran

private def Tracks.retire {g : Tracking d site} (frame : ScopedFailureFrame d site) (token : NU8BatchOwner.Token plan) :
    Tracks g (NU8BatchOwner.retire d.handle token) := by
  intro u entered h
  refine ⟨[], .passive ?_, g.keep (.retire token) entered h⟩
  obtain ⟨_,ran⟩ := frame.retireReturns token entered
  simpa only [ran, exit, workerExit] using d.lock.retire_history ran

private noncomputable def Tracks.batchRun (frame : ScopedFailureFrame d site) {c : Configuration}
    (m : LifetimeModel d site c fresh) :
    Tracks (Tracking.lifetime m) (show IO (Except Failure (Ready site.scope)) from try
      if d.providers.localPedersen then
        ProtocolPedersen.withProfile site.scope (validateBatchM (c.backend d.providers site.session d.handle) site.scope)
      else validateBatchM (c.backend d.providers site.session d.handle) site.scope
      catch _ => Pure.pure (.error (.operational "native exchange"))) := by
  apply Tracks.catch _ (fun _ => Tracks.pure)
  split
  · unfold ProtocolPedersen.withProfile
    split
    · exact Tracks.validate frame m
    · split <;> exact Tracks.pure
  · exact Tracks.validate frame m

set_option maxHeartbeats 600000 in
private noncomputable def Tracks.attempt (frame : ScopedFailureFrame d site) :
    Tracks (Tracking.before d site) (batchAttempt d.providers site.session site.logs d.handle site.scope) := by
  unfold batchAttempt NU8Acceptance.attemptUsing
  dsimp only
  apply Tracks.bind (Tracks.passive frame .allocateSapling); intro job
  cases job with
  | error =>
    apply Tracks.bind (Tracks.passive frame .close); intro _
    exact Tracks.pure
  | ok job =>
    apply Tracks.bind (Tracks.passive frame .allocateAction); intro paired
    cases paired with
    | error =>
      apply Tracks.bind (Tracks.passive frame .close); intro _
      exact Tracks.pure
    | ok paired =>
      by_cases pairedOk : (job == paired) = true <;> simp only [pairedOk, ↓reduceIte]
      case' neg =>
        apply Tracks.bind (Tracks.passive frame .close); intro _
        exact Tracks.pure
      apply Tracks.bind (by tracking_ref frame); intro sapling
      apply Tracks.bind (by tracking_ref frame); intro action
      apply Tracks.bind (by tracking_ref frame); intro stages
      apply Tracks.bind (by tracking_ref frame); intro logs
      apply Tracks.bind (by tracking_ref frame); intro saplingSigs
      apply Tracks.bind (by tracking_ref frame); intro actionSigs
      apply Tracks.bind
      case first =>
        unfold NU8Acceptance.planLimits
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        exact Tracks.pure
      intro limits
      apply Tracks.bindReached (by tracking_ref frame)
      intro lifetime freshAt freshDone fresh allocated tailEntered _
      let c : Configuration := ⟨job,sapling,action,stages,logs,saplingSigs,actionSigs,limits,lifetime⟩
      let m := Classical.choice (frame.lifetime c ⟨allocated, fresh⟩)
      have initial : (Tracking.lifetime m).Holds freshDone := by
        change Binding d site c (m.value freshDone)
        rw [m.initialized]
        exact .empty
      suffices tracked : Tracks (Tracking.lifetime m) _ by
        obtain ⟨calls, ran, _⟩ := tracked freshDone tailEntered initial
        exact ⟨calls, ran, trivial⟩
      apply Tracks.bind
      · apply Tracks.finally
        case last =>
          apply Tracks.bindReached (Tracks.load frame m)
          intro read u v loaded readAt retireAt h
          cases read with
          | none => exact Tracks.pure v retireAt h
          | some hooks =>
            let hit := loaded_binding m readAt loaded h
            let token := hit.choose_spec.choose
            have same := hit.choose_spec.choose_spec
            rw [same] at retireAt ⊢
            exact Tracks.retire frame token v retireAt h
        apply Tracks.bind (Tracks.batchRun frame m)
        intro result
        cases result with
        | error => exact Tracks.pure
        | ok ready =>
          apply Tracks.bindReached (Tracks.load frame m)
          intro read u v loaded readAt claimAt h
          cases read with
          | none => exact Tracks.pure v claimAt h
          | some hooks =>
            let hit := loaded_binding m readAt loaded h
            let token := hit.choose_spec.choose
            have same := hit.choose_spec.choose_spec
            rw [same] at claimAt ⊢
            refine Tracks.bind (Tracks.claim frame token) ?_ v claimAt h
            intro result
            split <;> exact Tracks.pure
      · intro terminal
        cases terminal with
        | error => exact Tracks.pure
        | ok checked =>
          simp only [EarlyReturn.runK]
          apply Tracks.bind (Tracks.passive frame .report); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.skip
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          cases checked with
          | error =>
            apply Tracks.bind (Tracks.passive frame .close); intro _
            apply Tracks.skip
            apply Tracks.bind (by tracking_ref frame); intro _
            exact Tracks.pure
          | ok =>
            apply Tracks.skip
            apply Tracks.bind (by tracking_ref frame); intro _
            exact Tracks.pure

private noncomputable def Tracks.selected (frame : ScopedFailureFrame d site) :
    Tracks (Tracking.before d site) (selectedAttempt d.providers site.session site.logs site.scope) := by
  unfold selectedAttempt NU8Acceptance.attemptSelected
  simp only [d.selected]
  apply Tracks.bind (Tracks.passive frame .readMode)
  intro selected
  cases selected with
  | none => exact Tracks.passive frame .ordinary
  | some => exact Tracks.attempt frame

/-- Proof-only projection from the actual worker's IO equations. The
combinators record each reached wire call before following the continuation;
later failure or retirement does not remove it. -/
noncomputable def reachedWorkerWire (frame : FailureFrame d session logs q u) : List (FailedWireCall d) :=
  (Tracks.selected frame u .here trivial).val

theorem worker_wire_timeline (frame : FailureFrame d session logs q u)
    {result : Except Failure (Ready q)}
    (ran : selectedAttempt d.providers session logs q u = .ok result v) :
    WireTimeline d ⟨session, logs, q, u⟩ u (reachedWorkerWire frame) v := by
  simpa only [reachedWorkerWire, ran, exit, workerExit] using (Tracks.selected frame u .here trivial).property.1

open NU8BatchOwner (Charge ReachedCharges)

private theorem PassiveAt.at_return {d : Deployment} {x : IO α} (frame : PassiveAt d x u)
    (ran : x u = .ok result v) : (d.lock.state u).Continues (d.lock.state v) := by
  simpa only [PassiveAt, ran, workerExit] using frame

/-- Concatenation of the exact debit trace of each reached owner call, in
wire order, including calls whose returned answers will not be used. -/
inductive OwnerCharges (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    List (NU8BatchWire.OwnerCall h live) → List Charge → Prop where
  | nil : OwnerCharges h live [] []
  | cons {c : NU8BatchWire.OwnerCall h live} (one : ReachedCharges h live c.group c.atWorld xs)
      (later : OwnerCharges h live calls ys) : OwnerCharges h live (c :: calls) (xs ++ ys)

private theorem OwnerCharges.append {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token plan}
    {a b : List (NU8BatchWire.OwnerCall h live)} {xs ys : List Charge}
    (one : OwnerCharges h live a xs) (more : OwnerCharges h live b ys) :
    OwnerCharges h live (a ++ b) (xs ++ ys) := by
  induction one with
  | nil => exact more
  | cons reached _ ih => simpa only [List.cons_append, List.append_assoc] using OwnerCharges.cons reached ih

private theorem visit_charges {d : Deployment} {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)} (visit : WireVisit w r packet u v result calls)
    (framed : ∀ {x s}, WireVisitOp (w := w) visit x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  cases visit with
  | fullDecode | residualDecode | residualCards | residualForeign =>
    exact ⟨[], .nil, .empty .same⟩
  | fullCheck slot decoded asked =>
    exact ⟨[], .nil, .empty ((framed (.full (slot := slot) (decoded := decoded) (ran := asked))).at_return asked)⟩
  | residualCheck slot decoded cards associated asked =>
    exact ⟨[], .nil, .empty ((framed (.residual (slot := slot) (decoded := decoded) (cards := cards)
      (associated := associated) (ran := asked))).at_return asked)⟩
  | residualNegative slot decoded cards associated asked negative =>
    exact ⟨[], .nil, .empty ((framed (.negative (slot := slot) (decoded := decoded) (cards := cards)
      (associated := associated) (ran := asked) (negative := negative))).at_return asked)⟩
  | owner called slot decoded cards associated asked accepted =>
    obtain ⟨cs, reached, charges, _⟩ := d.lock.run_charges called.returned
    exact ⟨cs, by simpa only [List.append_nil] using OwnerCharges.cons reached .nil,
      charges.frame ((framed (.owner (call := called) (slot := slot) (decoded := decoded)
        (cards := cards) (associated := associated) (ran := asked) (accepted := accepted))).at_return asked) .same⟩

private theorem visits_charges {d : Deployment} {w : FailedWireCall d}
    {steps : List (NU8BatchWire.Request w.plan × Json)}
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (List (Batch.Reply w.plan))}
    (visits : WireVisits w steps u v result calls)
    (framed : ∀ {x s}, WireVisitsOp (w := w) visits x s → PassiveAt d x s) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[], .nil, .empty .same⟩
  | stop ended => exact visit_charges ended (fun reached => framed (.stop reached))
  | next step more ih =>
    obtain ⟨xs, first, before⟩ := visit_charges step (fun reached => framed (.first (tail := more) reached))
    obtain ⟨ys, rest, after⟩ := ih (fun reached => framed (.later (visit := step) reached))
    exact ⟨xs ++ ys, first.append rest, before.append after⟩

/-- Connect the exact wire return to all of its reached owner calls, not
merely the entries appearing in a successful wire reply. -/
def FailedWireCall.Charges {d : Deployment} (w : FailedWireCall d) (cs : List Charge) : Prop :=
  ∃ calls, NU8BatchWire.RunTrace d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config) (workerResidual d w.config) w.start w.finish w.result calls ∧
    OwnerCharges d.handle w.token calls cs

theorem FailedWireCall.charges {d : Deployment} (frame : ScopedFailureFrame d site) (w : FailedWireCall d)
    (entered : site.Enters d w.action w.start) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  obtain ⟨calls, wire⟩ := NU8BatchWire.wire_returned w.returned
  suffices ∃ cs, OwnerCharges d.handle w.token calls cs ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs by
    obtain ⟨cs, actual, holds⟩ := this
    exact ⟨cs, ⟨calls, wire, actual⟩, holds⟩
  have exchange {requests} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests) :=
    frame.wireExchange w entered built
  have check {requests packets mid calls x s} (built : NU8BatchWire.requestsFor w.plan w.limits = .ok requests)
      (received : NU8MixedShieldedWire.collectWithTrace w.limits d.providers.shielded (requests.map (·.packet)) w.log
        w.start = .ok (.ok packets) mid)
      {visits : WireVisits w (requests.zip packets) mid w.finish w.result calls} (used : WireVisitsOp visits x s) :=
    frame.wireCheck w entered built received used
  generalize he : w.start = u, hv : w.finish = v, hr : w.result = result at wire exchange check ⊢
  cases wire with
  | requests => exact ⟨[],.nil,.empty .same⟩
  | exchange built exchanged =>
    exact ⟨[],.nil,.empty ((exchange built).at_return exchanged)⟩
  | rows built exchanged visits =>
    obtain ⟨cs, actual, paid⟩ := visits_charges visits (check built exchanged)
    exact ⟨cs,actual,paid.frame ((exchange built).at_return exchanged) .same⟩

/-- One command trace is the concatenation of the exact wire-call traces
along the observed worker timeline. -/
inductive CommandCharges (d : Deployment) : List (FailedWireCall d) → List Charge → Prop where
  | nil : CommandCharges d [] []
  | wire : CommandCharges d prior xs → c.Charges ys → CommandCharges d (prior ++ [c]) (xs ++ ys)

theorem WireTimeline.charges {d : Deployment} (frame : ScopedFailureFrame d site) {calls : List (FailedWireCall d)}
    (timeline : WireTimeline d site u calls v) :
    ∃ cs, CommandCharges d calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction timeline with
  | passive frame => exact ⟨[], .nil, .empty frame⟩
  | wire c entered _ after ih =>
    obtain ⟨xs, traces, before⟩ := ih
    obtain ⟨ys, trace, paid⟩ := c.charges frame entered
    exact ⟨xs ++ ys, .wire traces trace, before.append (paid.frame .same after)⟩

/-- A failed real selected worker contributes every reservation it issued to
the experiment, at its original index. This includes successful early
chunks/groups and the charged chunk of a late refusal or cancellation.
Neither a positive certificate nor an assumption about the retained
charges of the failed command is needed. -/
theorem Closed.worker_failure_charges {d : Deployment} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) {logs : IO.Ref (Array Json)} {q : Scope}
    (frame : FailureFrame d workerSession logs q u) {failure : Failure}
    (ran : selectedAttempt d.providers workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs, trace, paid⟩ := (worker_wire_timeline frame ran).charges frame
  exact ⟨cs,trace,paid,fun c mem => closed.charged rest (paid.issued c mem).2⟩

end Zcash.Runtime.NU8BatchPublication
