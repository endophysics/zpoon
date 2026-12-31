module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import Zcash.Runtime.NU8ProtocolPedersen
import Zcash.Runtime.NU8ProtocolSinsemilla
public import Zcash.Runtime.NU8LocalSapling
import Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8RedPallas
public import Zcash.Runtime.NU8RedJubjub
import Zcash.Runtime.NU8ParallelVM
import Zcash.Runtime.NU8BatchWire
import Zcash.Runtime.NU8PolicyProviders
import Zcash.Runtime.NU8OldScript
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
public import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Experimental.NU8.Acceptance.ProtocolPedersen
public import Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Types Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Runtime.Historical
open Zcash.Validation.Historical

/-- Availability of a proper effect, with its exact output world. Reading a
reference grants no right to choose or replace its contents. -/
abbrev Live (live : World → Prop) (x : IO α) :=
  ∀ s, live s → At x s (fun _ t => live t)

structure References (live : World → Prop) : Prop where
  alloc : ∀ {α : Type} (x : α), Live live (IO.mkRef x : IO (IO.Ref α))
  read : ∀ {α : Type} (r : IO.Ref α), Live live (r.get : IO α)
  write : ∀ {α : Type} (r : IO.Ref α) (x : α), Live live (r.set x : IO Unit)
  modify : ∀ {α : Type} (r : IO.Ref α) (f : α → α), Live live (r.modify f : IO Unit)

private theorem at_catch {x : IO α} {s : World} {post : α → World → Prop}
    (ok : At x s post) (handle : IO.Error → IO α) :
    At (try x catch e => handle e) s post := by
  obtain ⟨a,t,ran,h⟩ := ok
  exact ⟨a,t,by change EST.tryCatch x handle s = _; simp only [EST.tryCatch,ran],h⟩

private theorem at_finally {x : IO α} {clean : IO β} {s : World} {p q : α → World → Prop}
    (ok : At x s p) (cleanup : ∀ a t, p a t → At clean t (fun _ v => q a v)) :
    At (tryFinally x clean) s q := by
  obtain ⟨a,t,ran,h⟩ := ok
  obtain ⟨b,v,done,h'⟩ := cleanup a t h
  refine ⟨a,v,?_,h'⟩
  change EST.bind (instMonadFinallyEIO._aux_1 x (fun _ => clean)) (fun pair => EST.pure pair.1) s = _
  simp only [EST.bind,instMonadFinallyEIO._aux_1,ran,done,EST.pure]

macro "io_ref" refs:term " at " state:term " using " hs:term : tactic =>
  `(tactic| first
    | apply (($refs).alloc _ $state $hs).bind
    | apply (($refs).read _ $state $hs).bind
    | apply (($refs).write _ _ $state $hs).bind
    | apply (($refs).modify _ _ $state $hs).bind)

private theorem io_pure_bind (a : α) (next : α → IO β) :
    (pure a >>= next : IO β) = next a := rfl

private theorem io_bind_assoc (action : IO α) (next : α → IO β) (last : β → IO γ) :
    ((action >>= next) >>= last) = (action >>= fun a => next a >>= last) := by
  funext s
  change EST.bind (EST.bind action next) last s = EST.bind action (fun a => EST.bind (next a) last) s
  cases h : action s <;> simp only [EST.bind,h]

private theorem join_when (gate : Prop) [Decidable gate] (effect : IO Unit) (rest : IO α) :
    (if gate then effect >>= fun _ => rest else rest) =
      ((if gate then effect else pure ()) >>= fun _ => rest) := by
  split <;> rfl

private theorem join_unless (gate : Prop) [Decidable gate] (effect : IO Unit) (rest : IO α) :
    (if gate then rest else effect >>= fun _ => rest) =
      ((if gate then pure () else effect) >>= fun _ => rest) := by
  split <;> rfl

private theorem log_alloc (refs : References live) (fields : NU8Acceptance.Fields) :
    Live live (NU8Acceptance.Log.create fields) := by
  intro s hs
  unfold NU8Acceptance.Log.create
  io_ref refs at s using hs; intro _ t ht
  io_ref refs at t using ht; intro _ u hu
  exact At.pure hu

abbrev Recorder := NU8Report.AttemptRecord → IO Unit

/-- Availability of the actual recording callback. The live route does not
render a diagnostic document into a compatibility JSON value. -/
def RecordOutput (live : World → Prop) (record : Option Recorder) : Prop :=
  ∀ trace : NU8Report.AttemptRecord, match record with
  | none => Live live (NU8Report.collect trace.document)
  | some emit => Live live (emit trace)

/-- Both entry APIs dispatch to the same worker body. The configured
acceptance/selection paths are the `some emit` branch. -/
def selectedWorker (p : NU8Acceptance.Providers) (check : Option NU8Acceptance.ActionCheck)
    (session : Nat) (traces : IO.Ref (Array Json)) (record : Option Recorder) : Retained.Checker IO :=
  match record with
  | none => NU8Acceptance.attemptAuthorized p check session traces id
  | some emit => NU8Acceptance.attemptRecordAuthorized p check session traces emit id

private theorem note_record {live : World → Prop} (refs : References live) {record : Option Recorder}
    (output : RecordOutput live record) (traces : IO.Ref (Array Json)) (trace : NU8Report.AttemptRecord) :
    Live live (match record with
      | none => do
        let j ← NU8Report.collect trace.document
        traces.modify (·.push j)
      | some emit => emit trace) := by
  intro s hs
  cases h : record with
  | none =>
    have ready := output trace
    rw [h] at ready
    apply (ready s hs).bind
    intro _ t ht
    exact refs.modify _ _ t ht
  | some emit =>
    have ready := output trace
    rw [h] at ready
    exact ready s hs

private theorem live_close {p : NU8Acceptance.Providers} {live : World → Prop}
    (scripts : Live live (NU8PolicyProviders.stop p.scripts))
    (sapling : Live live p.sapling.stop) (action : Live live p.action.stop) :
    Live live (NU8Acceptance.close p) := by
  intro s hs
  exact at_finally (scripts s hs) fun _ t ht => at_finally (sapling t ht) fun _ u hu => action u hu

/-- Actual per-attempt cells. Nothing allocates a second set of tree owners,
restores a provider checkpoint, or runs validation against substitute logs. -/
structure Setup where
  job : Nat
  sapling : IO.Ref (Array Json)
  action : IO.Ref (Array Json)
  stages : IO.Ref (Array String)
  log : NU8Acceptance.Log
  jubjub : IO.Ref (Array Json)
  localSapling : NU8LocalSapling.Trace
  pallas : IO.Ref (Array Json)

abbrev Action := Option NU8Acceptance.ActionCheck

private def Setup.pallasEnabled (p : NU8Acceptance.Providers) (action : Action) : Bool :=
  action.isNone && (p.localSinsemilla || p.redpallas.isSome)

def Setup.observers (a : Setup) (p : NU8Acceptance.Providers) (action : Action) : NU8RedJubjub.Observers :=
  ⟨fun rows => unless rows.isEmpty do a.jubjub.modify (· ++ rows.toArray.map NU8RedJubjub.render),
    if Setup.pallasEnabled p action then some (fun rows =>
      unless rows.isEmpty do a.pallas.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩

/-- The selected collector policy before the optional Action post-gate.
Pooling only changes the proper effects used by the same collection route. -/
private def Setup.engines (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) : NU8Acceptance.Engines :=
  let observe := a.observers p action
  let bundles := match action with
    | some check => fun limits native plan trace =>
      let sapling := p.localSapling.map fun keys => NU8LocalSapling.check keys session plan a.localSapling
      let actions := (LocalActionCheck.covers,
        NU8LocalAction.check check session plan (NU8Acceptance.actionObserver a.log))
      NU8LocalSapling.runSelected session pool observe sapling (some actions)
        p.localRedJubjub limits native plan trace
    | none => match p.localSapling with
      | some keys => NU8LocalSapling.run session pool observe keys a.localSapling
      | none => NU8Acceptance.nativeBundles (if p.localRedJubjub then NU8RedJubjub.run session pool observe
        else match pool with
          | none => NU8MixedShieldedWire.runWithTrace
          | some pool => NU8ParallelWire.shielded pool)
  match pool with
  | none => { NU8Acceptance.ordinaryEngines with bundles }
  | some pool => ⟨NU8ParallelVM.collect pool,bundles,NU8ParallelWire.recoverySelected pool⟩

private def Setup.gate (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :=
  match action with
  | none => NU8Acceptance.checkBeforeRecovery p a.log
  | some _ => fun plan rows => pure (ActionLocalSelection.check session plan rows)

private def Setup.collector (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO (Except Failure Answers) :=
  let collect := fun pool => NU8Acceptance.collectWithGate (a.engines p action session pool) p session a.log
    (a.gate p action session) c plan
  match p.workers with
  | none => collect none
  | some workers => do
    let limits ← NU8Acceptance.planLimits p workers
    let pool ← NU8ParallelPool.create (Parallel.Plan.ofPrepared session (NU8Acceptance.realization p) limits c plan)
    try collect (some pool)
    finally a.log.modify (("parallel",← pool.report) :: ·)

private def Setup.workerCollector (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :=
  let observe := a.observers p action
  match action with
  | some check => NU8Acceptance.collectLocalActions p session a.log observe a.localSapling check
  | none => match p.localSapling with
    | some keys => match p.workers with
      | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
          bundles := NU8LocalSapling.run session none observe keys a.localSapling} p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan none
          (some (keys,observe,a.localSapling))
    | none => if p.localRedJubjub then
      match p.workers with
      | none => NU8Acceptance.collectComparison session observe p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan (some observe)
      else match p.workers with
      | none => NU8Acceptance.collect p session a.log
      | some workers => fun c plan => NU8Acceptance.schedule p session workers a.log c plan

private theorem Setup.workerCollector_eq (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) :
    a.workerCollector p action session = a.collector p action session := by
  funext c plan
  cases action with
  | some check => cases h : p.workers <;>
      simp only [Setup.workerCollector,Setup.collector,Setup.engines,Setup.gate,NU8Acceptance.collectLocalActions,h] <;> rfl
  | none => cases hs : p.localSapling <;> cases hj : p.localRedJubjub <;> cases hw : p.workers <;>
      simp only [Setup.workerCollector,Setup.collector,Setup.engines,Setup.gate,hs,hj,hw,
        Bool.false_eq_true,↓reduceIte] <;> rfl

/-- The worker's exact common backend after the Sapling tree selection. -/
def Setup.base (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat) : Backend IO :=
  let backend : Backend IO := {
    send := Digest.send Digest.sha,
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.log.fields,
    build := p.scripts.pq.identity,
    collect := a.workerCollector p action session,
    sapling := SaplingTree.exchange p.sapling (some a.sapling),
    action := p.action.exchange (some a.action), treeJob := a.job,
    milestone := fun step => a.stages.modify (·.push step),
    compare := fun value => do a.log.modify (("history",NU8Acceptance.mmrWire value) :: ·); return .ok none }
  if p.localPedersen then ProtocolPedersen.withLocalTree backend (NU8ProtocolPedersen.observe a.sapling)
  else backend

/-- The simple branch checks the job-local authorizations before recovery;
only the other ordinary branch reaches the separate post-recovery inspector. -/
def Setup.earlyGate (p : NU8Acceptance.Providers) (action : Action) : Bool :=
  (action.isSome || p.localRedJubjub || p.localSapling.isSome) || NU8Acceptance.gateBeforeRecovery p

def Setup.actionTree (a : Setup) (p : NU8Acceptance.Providers) (b : Backend IO) : Backend IO :=
  if p.localSinsemilla then ProtocolSinsemilla.withLocalTree b (NU8ProtocolSinsemilla.observe a.action) else b

/-- With no injected RedPallas comparison callback these are precisely the
ordinary deterministic choices. `observations` is used only by the separate
post-collection gate; the other cases need no such allocation. -/
def Setup.backend (a : Setup) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (rows : Option (IO.Ref Json)) : Backend IO :=
  let b := a.base p action session
  let observe := rows.elim (fun _ => pure ()) NU8RedPallas.observe
  if Setup.earlyGate p action then a.actionTree p b
  else if p.localSinsemilla then ProtocolSinsemilla.backend b (NU8ProtocolSinsemilla.observe a.action) observe
  else b

theorem Setup.build_eq (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (rows) :
    (a.backend p check session rows).build = p.scripts.pq.identity := by
  cases h : Setup.earlyGate p check <;> cases ha : p.localSinsemilla <;> cases hs : p.localPedersen <;>
    simp only [Setup.backend,Setup.actionTree,Setup.base,h,ha,hs,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem Setup.send_eq (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (rows) :
    (a.backend p check session rows).send = Digest.send Digest.sha := by
  cases h : Setup.earlyGate p check <;> cases ha : p.localSinsemilla <;> cases hs : p.localPedersen <;>
    simp only [Setup.backend,Setup.actionTree,Setup.base,h,ha,hs,Bool.false_eq_true,↓reduceIte] <;> rfl

def Setup.realization (p : NU8Acceptance.Providers) : Parallel.Realization := NU8Acceptance.realization p

def Setup.scripts (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (id : String) (origin : Json) (c : Economics.Candidate) (cap : Nat) :
    IO (Except NU8Transparent.CollectFailure NU8Transparent.Collected) :=
  (a.engines p check session pool).scripts p.scripts id origin c.prepared cap

def Setup.bundles (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (limits : NU8MixedShieldedWire.Limits) (plan : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : IO (Except Failure (List MixedShielded.Evidence × List Json)) :=
  (a.engines p check session pool).bundles limits p.shielded plan trace

def Setup.recovery (a : Setup) (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (pool : Option NU8ParallelPool.Pool) (c : Economics.Candidate) (trace : IO.Ref (List Json)) :
    IO (Except Failure Economics.Replies) :=
  (a.engines p check session pool).recovery p.recoveryMode p.shielded c.job trace

def Setup.preGate (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (plan : MixedShielded.Plan)
    (rows : List MixedShielded.Evidence) : Except Failure Unit :=
  match check with
  | none => (NU8Acceptance.shieldedCheck p plan rows).result
  | some _ => ActionLocalSelection.check session plan rows

/-- Proper effects and exact input coordinates of an ordinary collector.
The primitive family responses stay on the original prepared input. The
transparent readback guard and local shielded gates are stated separately
as computations on those same rows, before any `Answers` are assembled. -/
structure Delivery (live : World → Prop) (a : Setup) (p : NU8Acceptance.Providers)
    (check : Action) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan) (r : Answers) where
  oldLimit : Nat
  limits : NU8MixedShieldedWire.Limits
  oldRead : Service live (p.oldTranscriptLimit.get : IO Nat) oldLimit
  limitsRead : Service live (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) limits
  poolOK : Option NU8ParallelPool.Pool → Prop
  serial : p.workers = none → poolOK none
  pool : ∀ workers, p.workers = some workers → ∀ s, live s →
    At (NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p)
      { workers, oldTranscriptBytes := oldLimit,
        shielded := ⟨limits.requestBytes,limits.outputBytes,limits.stderrBytes,limits.deadlineMs,limits.itemBound⟩ }
      c plan)) s (fun pool t => live t ∧ poolOK (some pool))
  report : ∀ pool, poolOK (some pool) → Live live pool.report
  coins : NU8Report.Document
  coinReport : TypedCoinReport.reportDocument s!"{session}:{c.original.input.job}" c.prepared.request.parent
    c.prepared.proposal = .ok coins
  scripts : NU8Transparent.Collected
  scriptRows : scripts.answers = r.scripts ∧ scripts.old = r.old
  scriptDelivery : ∀ pool, poolOK pool →
    Service live (a.scripts p check session pool s!"{session}:{c.original.input.job}"
      (Json.mkObj [("session",toJson session),("generation",toJson c.original.input.job),
        ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)])
      c oldLimit) (.ok scripts)
  scriptReadback : Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true
  rows : List Json
  bundleDelivery : ∀ pool, poolOK pool → ∀ trace,
    Service live (a.bundles p check session pool limits plan trace) (.ok (r.shielded,rows))
  preGate : Setup.preGate p check session plan r.shielded = .ok ()
  recoveryDelivery : ∀ pool, poolOK pool → ∀ trace,
    Service live (a.recovery p check session pool c trace) (.ok r.recovery)
  postGate : Setup.earlyGate p check = false → p.localSinsemilla = true →
    (RedPallas.inspect plan r.shielded).result = .ok ()

private theorem collector_body {live a p check session c plan r} (refs : References live)
    (d : Delivery live a p check session c plan r)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger)
    (pool : Option NU8ParallelPool.Pool) (owned : d.poolOK pool) :
    Service live (NU8Acceptance.collectWithGate (a.engines p check session pool) p session a.log
      (a.gate p check session) c plan) (.ok r) := by
  obtain ⟨ledger,done⟩ := checked
  have scriptsOk : (Transparent.checkLocal p.scripts.legacy.script c.prepared p.scripts.pq.identity
      d.scripts.answers d.scripts.old).mapError transparentError = .ok ledger := by
    rw [d.scriptRows.1,d.scriptRows.2]
    simp [Transparent.checkLocal,Transparent.guardResult,done,d.scriptReadback,Except.mapError]
  have gate : Service live (a.gate p check session plan r.shielded) (.ok ()) := by
    cases hc : check with
    | none =>
      have gateResult := d.preGate
      simp only [Setup.preGate,hc] at gateResult
      unfold Setup.gate NU8Acceptance.checkBeforeRecovery
      simp only [hc,gateResult]
      intro s hs
      split
      case' isTrue =>
        apply (refs.modify _ _ s hs).bind
        intro _ t ht
        exact At.pure ⟨rfl,ht⟩
      exact At.pure ⟨rfl,hs⟩
    | some check =>
      have gateResult := d.preGate
      simp only [Setup.preGate,hc] at gateResult
      simp only [Setup.gate,hc,gateResult]
      exact Service.pure live (.ok () : Except Failure Unit)
  intro s hs
  unfold NU8Acceptance.collectWithGate NU8Acceptance.withTransparent NU8Acceptance.logScope
  simp only [d.coinReport]
  apply At.bind (p := fun _ t => live t)
  · unfold NU8Acceptance.Log.document
    io_ref refs at s using hs; intro _ t ht
    exact refs.modify _ _ t ht
  intro _ t ht
  apply (d.oldRead t ht).bind
  intro cap u ⟨hcap,hu⟩
  subst cap
  apply (d.scriptDelivery pool owned u hu).bind
  intro rows v ⟨hrows,hv⟩
  subst rows
  simp only [pure_bind,join_when,join_unless]
  apply At.bind (p := fun _ t => live t)
  · split <;> first | exact refs.write _ _ v hv | exact At.pure hv
  intro _ w hw
  refine At.bind (act := pure d.scripts) (p := fun t u => t = d.scripts ∧ live u)
    (At.pure ⟨rfl,hw⟩) ?_
  intro transcript u ⟨exactRows,hu⟩
  subst transcript
  apply At.bind (p := fun _ t => live t)
  · unfold NU8Acceptance.logTransparent NU8Acceptance.Log.document
    io_ref refs at u using hu; intro _ t ht
    exact refs.modify _ _ t ht
  intro _ z hz
  try simp only [scriptsOk]
  io_ref refs at z using hz; intro trace a₁ h₁
  apply (d.limitsRead a₁ h₁).bind
  intro limits a₂ ⟨hlimits,h₂⟩
  subst limits
  try simp only [join_unless]
  apply At.bind (p := fun _ t => live t)
  · split <;> first | exact refs.write _ _ a₂ h₂ | exact At.pure h₂
  intro _ a₃ h₃
  apply (d.bundleDelivery pool owned trace a₃ h₃).bind
  intro reply a₄ ⟨hreply,h₄⟩
  subst reply
  io_ref refs at a₄ using h₄; intro rows a₅ h₅
  simp only [pure_bind,join_when,join_unless]
  apply At.bind (p := fun _ t => live t)
  · split <;> first | exact refs.modify _ _ a₅ h₅ | exact At.pure h₅
  intro _ a₆ h₆
  try simp only [io_pure_bind,join_when,join_unless]
  apply At.bind (p := fun _ t => live t)
  · split <;> first | exact refs.modify _ _ a₆ h₆ | exact At.pure h₆
  intro _ a₇ h₇
  apply (gate a₇ h₇).bind
  intro verdict a₈ ⟨hverdict,h₈⟩
  subst verdict
  io_ref refs at a₈ using h₈; intro trace a₉ h₉
  apply (d.recoveryDelivery pool owned trace a₉ h₉).bind
  intro recovered a₁₀ ⟨hrecovered,h₁₀⟩
  subst recovered
  io_ref refs at a₁₀ using h₁₀; intro _ a₁₁ h₁₁
  io_ref refs at a₁₁ using h₁₁; intro _ a₁₂ h₁₂
  exact At.pure ⟨by cases r; simp [Except.map,d.scriptRows.1,d.scriptRows.2],h₁₂⟩

private theorem collector_service {live a p check session c plan r} (refs : References live)
    (d : Delivery live a p check session c plan r)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger) :
    Service live (a.workerCollector p check session c plan) (.ok r) := by
  rw [a.workerCollector_eq]
  unfold Setup.collector
  cases h : p.workers with
  | none => exact collector_body refs d checked none (d.serial h)
  | some workers =>
    intro s hs
    have limits : Service live (NU8Acceptance.planLimits p workers)
        { workers, oldTranscriptBytes := d.oldLimit, shielded := ⟨d.limits.requestBytes,d.limits.outputBytes,
          d.limits.stderrBytes,d.limits.deadlineMs,d.limits.itemBound⟩ } := by
      unfold NU8Acceptance.planLimits
      apply Service.bind d.limitsRead
      exact Service.bind d.oldRead (Service.pure live _)
    apply (limits s hs).bind
    intro limits u ⟨hlimits,hu⟩
    subst limits
    apply (d.pool workers h u hu).bind
    intro pool v ⟨hv,owned⟩
    apply at_finally (collector_body refs d checked (some pool) owned v hv)
    intro result w ⟨same,hw⟩
    apply (d.report pool owned w hw).bind
    intro _ z hz
    exact (refs.modify _ _ z hz).weaken fun _ _ ht => ⟨same,ht⟩

theorem Delivery.realize {live a p check session c plan r rows} (refs : References live)
    (d : Delivery live a p check session c plan r)
    (checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger) :
    Service live ((a.backend p check session rows).collect c plan) (.ok r) := by
  have raw := collector_service refs d checked
  unfold Setup.backend
  cases gate : Setup.earlyGate p check with
  | true =>
    simpa only [gate,↓reduceIte,Setup.actionTree] using (show
        Service live ((a.actionTree p (a.base p check session)).collect c plan) (.ok r) from
      by unfold Setup.actionTree Setup.base; split <;> split <;> exact raw)
  | false =>
    cases sinsemilla : p.localSinsemilla with
    | false =>
      simpa only [gate,sinsemilla,Bool.false_eq_true,↓reduceIte] using (show
        Service live ((a.base p check session).collect c plan) (.ok r) from
          by unfold Setup.base; split <;> exact raw)
    | true =>
      simp only [gate,sinsemilla,Bool.false_eq_true,↓reduceIte,ProtocolSinsemilla.backend,
        ProtocolSinsemilla.withLocalTree,RedPallas.withObserver,RedPallas.collect]
      have base : Service live ((a.base p check session).collect c plan) (.ok r) := by
        unfold Setup.base
        split <;> exact raw
      apply Service.bind base
      have observe : Service live
          (rows.elim (fun _ => pure ()) NU8RedPallas.observe (RedPallas.inspect plan r.shielded).observations) () := by
        cases rows with
        | none => exact Service.pure live ()
        | some row =>
          simp only [Option.elim,NU8RedPallas.observe]
          intro s hs
          exact (refs.write _ _ s hs).weaken (fun _ _ h => ⟨rfl,h⟩)
      exact Service.bind observe (by rw [d.postGate gate sinsemilla]; exact Service.pure live (.ok r : Except Failure Answers))

/-- Pure condition of the actual local profile wrapper. It is not a
successful-tree or validator premise. -/
def Profile (p : NU8Acceptance.Providers) (q : Scope) : Prop :=
  p.localPedersen = true → ConcretePedersen.checkProfile q.before.profile = true

private theorem checked_run {p : NU8Acceptance.Providers} {q : Scope} {validate : IO (Except Failure (Ready q))}
    {s : World} {post : Except Failure (Ready q) → World → Prop} (profile : Profile p q)
    (ok : At validate s post) : At (try
      if p.localPedersen then ProtocolPedersen.withProfile q validate else validate
      catch _ => pure (.error (.operational "native exchange"))) s post := by
  apply at_catch _
  cases h : p.localPedersen with
  | false => simpa only [h,Bool.false_eq_true,↓reduceIte] using ok
  | true => simpa only [h,↓reduceIte,ProtocolPedersen.withProfile,profile h] using ok

/-- These facts concern allocation, not header authorization. The tree
round must be paired and its concrete coordinate representable. `close` is
proved below from the three actual provider shutdown subeffects. -/
structure Effects (p : NU8Acceptance.Providers) (live : World → Prop) where
  refs : References live
  round : Nat
  roundWidth : round < 2 ^ 64
  saplingRound : Service live p.sapling.allocateJob (.ok round)
  actionRound : Service live p.action.allocateJob (.ok round)
  stopScripts : Live live (NU8PolicyProviders.stop p.scripts)
  stopSapling : Live live p.sapling.stop
  stopAction : Live live p.action.stop

private theorem Effects.close (effects : Effects p live) : Live live (NU8Acceptance.close p) :=
  live_close effects.stopScripts effects.stopSapling effects.stopAction

syntax "attempt_tail " term " recording " term " into " term " at " term " with " term " and " term : tactic

macro_rules
  | `(tactic| attempt_tail $e recording $out into $traces at $w with $hw and $hr) =>
    `(tactic| first
      | exact At.pure ⟨$hw,$hr⟩
      | (simp only [io_pure_bind]
         attempt_tail $e recording $out into $traces at $w with $hw and $hr)
      | (apply (note_record ($e).refs $out $traces _ $w $hw).bind
         intro _ next liveNext
         exact At.pure ⟨liveNext,$hr⟩)
      | (apply ($out _ $w $hw).bind
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (io_ref ($e).refs at $w using $hw
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (apply (($e).close $w $hw).bind
         intro _ next liveNext
         attempt_tail $e recording $out into $traces at next with liveNext and $hr)
      | (split <;> attempt_tail $e recording $out into $traces at $w with $hw and $hr))
local macro "attempt_diag " result:ident " at " state:ident " using " hl:ident ", " hp:ident
    " providers " p:ident ", " effects:ident " recording " record:ident ", "
    out:ident ", " traces:ident : tactic =>
  `(tactic|
    cases hJ : ($p).localRedJubjub <;> cases hS : ($p).localSapling <;> cases hA : ($p).localSinsemilla <;>
      cases ($result) <;> cases ($record) <;>
      (try simp (config := {maxSteps := 500000}) only [hJ,hS,hA,Option.isSome_none,Option.isSome_some,
        Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte,io_pure_bind]) <;>
      attempt_tail $effects recording $out into $traces at $state with $hl and $hp)

/-- The primitive output of the selected core, abstracted only within the
adapter proof. Public entrypoints discharge it with the core's theorems. -/
private def Core (live : World → Prop) (p : NU8Acceptance.Providers) (action : Action) (session : Nat)
    (q : Scope) (job : Nat) (P : Except Failure (Ready q) → Prop) : Prop :=
  ∀ (a : Setup) (observations : Option (IO.Ref Json)), a.job = job → ∀ s, live s →
    At (validateM (a.backend p action session observations) q) s (fun r t => live t ∧ P r)

set_option maxHeartbeats 1500000 in
/-- Ordinary selection does not enter the batch collector. The native or
local Action and Sapling authorization modes use the selected real core;
all observations stay at the exact worlds where they were produced. -/
private theorem ordinary_run {p : NU8Acceptance.Providers} {check : Action} {session traces record q s live P}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false)
    (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (core : Core live p check session q e.round P)
    (output : RecordOutput live record)
    (initial : live s) : At (NU8Acceptance.attemptWithAction p session traces id none
      (check.map fun c => (c,none)) q record) s (fun r t => live t ∧ P r) := by
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  simp only [noConflict,Bool.false_eq_true,↓reduceIte]
  apply (e.saplingRound s initial).bind
  intro saplingJob s₁ ⟨hsapling,l₁⟩
  subst saplingJob
  apply (e.actionRound s₁ l₁).bind
  intro actionJob s₂ ⟨haction,l₂⟩
  subst actionJob
  simp only [BEq.rfl,↓reduceIte]
  io_ref e.refs at s₂ using l₂; intro sapling s₃ l₃
  io_ref e.refs at s₃ using l₃; intro action s₄ l₄
  io_ref e.refs at s₄ using l₄; intro stages s₅ l₅
  apply (log_alloc e.refs _ s₅ l₅).bind; intro log s₆ l₆
  io_ref e.refs at s₆ using l₆; intro jubjub s₇ l₇
  io_ref e.refs at s₇ using l₇; intro localSapling s₈ l₈
  io_ref e.refs at s₈ using l₈; intro pallas s₉ l₉
  let a : Setup := ⟨e.round,sapling,action,stages,log,jubjub,localSapling,pallas⟩
  have use (rows : Option (IO.Ref Json)) (t : World) (available : live t) :=
    checked_run profile (core a rows rfl t available)
  cases hc : check with
  | some ck =>
    simp only [hc,Option.map_some,Option.isSome_some,Option.isNone_some,Bool.false_and,Bool.true_or,↓reduceIte,id_eq]
    have entered := use none s₉ l₉
    simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_some,Bool.true_or,↓reduceIte] at entered
    apply entered.bind
    intro result w ⟨hw,hr⟩
    attempt_diag result at w using hw, hr providers p, e recording record, output, traces
  | none =>
    simp only [hc,Option.map_none,Option.isSome_none,Bool.false_or,Option.isNone_none,Bool.true_and,id_eq,noCompare,
      Bool.or_false]
    by_cases localAuth : (p.localRedJubjub || p.localSapling.isSome) = true
    · simp only [localAuth,↓reduceIte,EarlyReturn.runK]
      have entered := use none s₉ l₉
      simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,localAuth,Bool.true_or,↓reduceIte,
        a,Setup.actionTree,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,noCompare,
        Option.isNone_none,Bool.true_and,Bool.or_false] at entered
      apply entered.bind
      intro result w ⟨hw,hr⟩
      attempt_diag result at w using hw, hr providers p, e recording record, output, traces
    · have notLocal := Bool.eq_false_iff.mpr localAuth
      simp only [notLocal,Bool.false_eq_true,↓reduceIte]
      by_cases gate : NU8Acceptance.gateBeforeRecovery p = true
      · simp only [gate,↓reduceIte,EarlyReturn.runK]
        have entered := use none s₉ l₉
        simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,gate,↓reduceIte,
          a,Setup.actionTree,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,noCompare,
          Option.isNone_none,Bool.true_and,Bool.or_false] at entered
        apply entered.bind
        intro result w ⟨hw,hr⟩
        attempt_diag result at w using hw, hr providers p, e recording record, output, traces
      · have notGate := Bool.eq_false_iff.mpr gate
        simp only [notGate,Bool.false_eq_true,↓reduceIte]
        cases h : p.localSinsemilla with
        | false =>
          simp only [h,↓reduceIte,Bool.false_eq_true,EarlyReturn.runK]
          have entered := use none s₉ l₉
          simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,notGate,
            Bool.false_eq_true,h,↓reduceIte,a,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
            noCompare,Option.isNone_none,Bool.true_and,Bool.or_false] at entered
          apply entered.bind
          intro result w ⟨hw,hr⟩
          attempt_diag result at w using hw, hr providers p, e recording record, output, traces
        | true =>
          simp only [h,↓reduceIte,EarlyReturn.runK,io_bind_assoc,ProtocolSinsemilla.validateM]
          io_ref e.refs at s₉ using l₉; intro rows u hu
          have entered := use (some rows) u hu
          simp only [hc,Setup.backend,Setup.earlyGate,Option.isSome_none,Bool.false_or,notLocal,notGate,
            Bool.false_eq_true,h,↓reduceIte,a,Setup.base,Setup.workerCollector,Setup.observers,Setup.pallasEnabled,
            noCompare,Option.isNone_none,Bool.true_and,Bool.or_false] at entered
          apply entered.bind
          intro result w ⟨hw,hr⟩
          attempt_diag result at w using hw, hr providers p, e recording record, output, traces

/-- Snapshot the actual handle once. An installed but disabled owner does
not reserve any batch tickets; no owner is manufactured for the default
case. -/
def Individual (p : NU8Acceptance.Providers) (live : World → Prop) : Prop :=
  ∀ h, p.batch = some h → Service live (NU8BatchOwner.mode h) none

set_option maxHeartbeats 1500000 in
private theorem selected_ordinary {p : NU8Acceptance.Providers} {check : Action}
    {session traces record q s live} {P : Except Failure (Ready q) → Prop} (noCompare : p.redpallas = none)
    (individual : Individual p live) (initial : live s)
    (body : ∀ t, live t → At (NU8Acceptance.attemptWithAction p session traces id none
      (check.map fun c => (c,none)) q record) t (fun r u => live u ∧ P r)) :
    At (selectedWorker p check session traces record q) s (fun r t => live t ∧ P r) := by
  cases record with
  | none =>
    cases check with
    | none =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,NU8Acceptance.attemptSelected]
      cases h : p.batch with
      | none => exact body s initial
      | some handle =>
        simp only [h]
        apply (individual handle h s initial).bind
        intro mode t ⟨disabled,ht⟩
        subst mode
        exact body t ht
    | some check =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,noCompare,Option.isSome,Bool.false_eq_true,↓reduceIte]
      cases h : p.batch with
      | none => exact body s initial
      | some handle =>
        simp only [h]
        apply (individual handle h s initial).bind
        intro mode t ⟨disabled,ht⟩
        subst mode
        exact body t ht
  | some emit =>
    simp only [selectedWorker,NU8Acceptance.attemptRecordAuthorized,noCompare,Option.isSome,Bool.and_false,
      Bool.false_eq_true,↓reduceIte]
    cases h : p.batch with
    | none => exact body s initial
    | some handle =>
      simp only [h]
      apply (individual handle h s initial).bind
      intro mode t ⟨disabled,ht⟩
      subst mode
      exact body t ht

/-- Production invocation with no opt-in quota use. The provider premises
are on the exact selected header/tree primitives and ordered collectors,
never on a returned `Ready` ticket. -/
theorem individual_complete {p : NU8Acceptance.Providers} {check : Action} {m q x plan r session traces record s live}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live)
    (source : Acceptance.Admitted m q x plan p.scripts.pq.identity r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (primitives : ∀ (a : Setup) rows, a.job = e.round → Services live m (a.backend p check session rows) q x)
    (collect : ∀ a c, Demanded q x c → Delivery live a p check session c plan r)
    (output : RecordOutput live record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ ∃ out, result = .ok out ∧ out.after = x.after q.before) := by
  apply selected_ordinary noCompare individual initial
  intro t ht
  apply ordinary_run noConflict noCompare profile e _ output ht
  intro a rows job u hu
  refine ordinary_complete (primitives a rows job)
    ((a.build_eq p check session rows).symm ▸ source) prior initialS initialM time ?_ hu
  intro c demand
  apply (collect a c demand).realize e.refs
  rw [demand.prepared]
  exact ⟨_,AuthorizationProgress.transparent_complete source.obligations.modern source.obligations.resources
    source.obligations.historical⟩

/-- A reached header refusal keeps the original categorization even when
the attempt runs local authorization. No collector or tree availability is
needed for this prefix. -/
theorem individual_header_refuses {p : NU8Acceptance.Providers} {check : Action} {q session traces record s live c f}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live)
    (supported : Supported q) (staged : Economics.staged (Digest.send Digest.sha) q = .ok c)
    (observes : ∀ (a : Setup) rows stage, Service live ((a.backend p check session rows).milestone stage) ())
    (prepared : Header.prepare q c.prepared.block = .ok header)
    (received : ∀ (a : Setup) rows, Service live
      ((a.backend p check session rows).header (Header.request q c.prepared.block)) reply)
    (classified : Header.complete (Header.request q c.prepared.block) header reply = .error f)
    (output : RecordOutput live record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ result = .error f) := by
  apply selected_ordinary noCompare individual initial
  intro t ht
  apply ordinary_run noConflict noCompare profile e _ output ht
  intro a rows _ u hu
  have refused : Service live (Header.checkM (a.backend p check session rows).header q c.prepared.block) (.error f) := by
    simp only [Header.checkM,prepared]
    exact Service.bind (received a rows) (by rw [classified]; exact Service.pure live (.error f : Except Failure HeaderRecord))
  exact (ordinary_header_refuses supported ((a.send_eq p check session rows).symm ▸ staged)
    (observes a rows) refused u hu).weaken (fun _ _ h => ⟨h.2,h.1⟩)

/-- The selected collector may stop at a reached partial/failed exchange.
The exact failure reaches the worker caller; no availability of trees,
history, or publication is required. -/
theorem individual_collect_refuses {p : NU8Acceptance.Providers} {check : Action}
    {q session traces record s live c f w header reply}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (individual : Individual p live)
    (supported : Supported q) (staged : Economics.staged (Digest.send Digest.sha) q = .ok c)
    (observes : ∀ (a : Setup) rows stage, Service live ((a.backend p check session rows).milestone stage) ())
    (prepared : Header.prepare q c.prepared.block = .ok header)
    (received : ∀ (a : Setup) rows, Service live
      ((a.backend p check session rows).header (Header.request q c.prepared.block)) reply)
    (checked : Header.complete (Header.request q c.prepared.block) header reply = .ok header)
    (planned : beginWithHeader q c (.ok header) = .ok w)
    (refused : ∀ (a : Setup) rows, Service live ((a.backend p check session rows).collect c w.plan) (.error f))
    (output : RecordOutput live record) (initial : live s) :
    At (selectedWorker p check session traces record q) s (fun result t =>
      live t ∧ result = .error f) := by
  apply selected_ordinary noCompare individual initial
  intro t ht
  apply ordinary_run noConflict noCompare profile e _ output ht
  intro a rows _ u hu
  have completed : Service live (Header.checkM (a.backend p check session rows).header q c.prepared.block) (.ok header) := by
    simp only [Header.checkM,prepared]
    exact Service.bind (received a rows) (by rw [checked]; exact Service.pure live (.ok header : Except Failure HeaderRecord))
  exact (ordinary_collect_refuses supported ((a.send_eq p check session rows).symm ▸ staged)
    (observes a rows) completed planned (refused a rows) u hu).weaken (fun _ _ h => ⟨h.2,h.1⟩)

/-- Failure to pair the allocated tree rounds is a provider association
refusal, before any check, owner begin, or recording callback. -/
theorem individual_round_mismatch {p : NU8Acceptance.Providers} {check : Action}
    {session traces record s live q job paired}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (individual : Individual p live)
    (sapling : Service live p.sapling.allocateJob (.ok job))
    (action : Service live p.action.allocateJob (.ok paired))
    (different : (job == paired) = false)
    (stopScripts : Live live (NU8PolicyProviders.stop p.scripts))
    (stopSapling : Live live p.sapling.stop) (stopAction : Live live p.action.stop)
    (initial : live s) :
    At (selectedWorker p check session traces record q) s
      (fun r t => live t ∧ r = .error (.provider "tree sessions")) := by
  apply selected_ordinary noCompare individual initial
  intro t ht
  unfold NU8Acceptance.attemptWithAction
  simp only [noConflict,Bool.false_eq_true,↓reduceIte]
  apply (sapling t ht).bind
  intro first u ⟨hfirst,hu⟩
  subst first
  apply (action u hu).bind
  intro second v ⟨hsecond,hv⟩
  subst second
  simp only [different,Bool.false_eq_true,↓reduceIte]
  exact (live_close stopScripts stopSapling stopAction v hv).bind fun _ w hw => At.pure ⟨hw,rfl⟩

/-- Production acceptance with the configured attempt spool. -/
def observedWorker (p : NU8Acceptance.Providers) (check : Action) (session : Nat)
    (attempts : NU8Report.Attempts) : Retained.Checker IO :=
  NU8Acceptance.observedCheck p check session id attempts

/-- The live acceptance adapter preserves the prescribed worker result
when the actual attempt spool has capacity. Its callback writes only the
allocated record; a record is not a second invocation. -/
theorem observedCheck_records {live : World → Prop} {p : NU8Acceptance.Providers} {check : Action}
    {session attempts q s} {P : Except Failure (Ready q) → Prop}
    (refs : References live)
    (attempt : ∀ (record : IO.Ref (Option NU8Report.AttemptRecord)) trace u, live u →
      RecordOutput live (some (record.set ∘ some)) →
      At (selectedWorker p check session trace (some (record.set ∘ some)) q) u
        (fun result t => live t ∧ P result))
    (spool : ∀ row, Service live (attempts.record row) true)
    (initial : live s) :
    At (observedWorker p check session attempts q) s (fun r t => live t ∧ P r) := by
  unfold observedWorker NU8Acceptance.observedCheck
  io_ref refs at s using initial; intro record u hu
  io_ref refs at u using hu; intro trace v hv
  have write : RecordOutput live (some (record.set ∘ some)) :=
    fun row => refs.write record (some row)
  apply (attempt record trace v hv write).bind
  intro result w ⟨hl,hr⟩
  io_ref refs at w using hl; intro _ t ht
  apply (spool _ t ht).bind
  intro written _ ⟨done,available⟩
  subst written
  exact At.pure ⟨available,hr⟩

/-- Conflicting Action selection is refused before tree allocation or a
batch-mode read. The caller's world is unchanged. -/
theorem action_conflict {p : NU8Acceptance.Providers} {check session traces q} (s : World)
    (conflict : p.redpallas.isSome = true) :
    NU8Acceptance.attemptAuthorized p (some check) session traces id q s =
      .ok (.error (.unsupported "conflicting Action authorization modes")) s := by
  simp only [NU8Acceptance.attemptAuthorized,conflict,↓reduceIte]
  rfl

end Zcash.Runtime.NU8AttemptCapacity
