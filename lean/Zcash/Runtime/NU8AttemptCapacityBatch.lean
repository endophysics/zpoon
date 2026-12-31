module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8CapacityCheck
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8AttemptCapacityBatchSource
public import Zcash.Runtime.NU8AttemptCapacity

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Runtime.Historical Parallel.SpendBatch

/-- The issued groups are those of the selected wire request grammar, at
their original positions. Switching to local Action does not split a
SpendAuth group or change its elements. -/
def batchGroups (p : NU8Acceptance.Providers) (check : Action) (plan : Parallel.Plan)
    (limits : NU8MixedShieldedWire.Limits) : Except String (List (Parallel.SpendBatch.Group plan)) := do
  let row := match check with
    | none => NU8BatchWire.request plan limits p.localSapling.isSome
    | some _ => NU8BatchWire.requestLocalAction plan limits p.localSapling.isSome
  return (← plan.shielded.zipIdx.mapM row).filterMap (·.group)

/-- Sufficient declared quota at the batch collector's entrance. `width`
and `quota` are read from the handle that will issue and settle attempts.
The caller must cover the whole reached group inventory, including the
possible individual fallback path, without changing either configuration. -/
def Funded (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (groups : List (Parallel.SpendBatch.Group plan)) (s : World) : Prop :=
  (lock.state s).owner.issued.size + (groups.map h.auditAttempts).sum ≤ h.cap ∧
  ∀ g ∈ groups, g.members.length ≤ h.config.quota.val

/-- The selected wire's exact request grammar passes its cumulative
request-byte guard, in addition to the distinct owner quota. -/
def BatchWireAdmission (p : NU8Acceptance.Providers) (check : Action) (bp : Parallel.Plan)
    (limits : NU8MixedShieldedWire.Limits) : Prop :=
  ∃ requests, bp.shielded.zipIdx.mapM
    (if check.isSome then NU8BatchWire.requestLocalAction bp limits p.localSapling.isSome
      else NU8BatchWire.request bp limits p.localSapling.isSome) = .ok requests ∧
    NU8ParallelWire.admitFrom limits.requestBytes NU8BatchWire.Request.packet requests = true

structure BatchSetup extends Setup where
  limits : Parallel.Limits
  private lifetime : IO.Ref (Option NU8Acceptance.BatchLifetime)

def BatchSetup.backend (config : BatchSetup) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) : BatchBackend IO :=
  ⟨config.toSetup.actionTree p (config.toSetup.base p check session),session,NU8Acceptance.realization p,config.limits,
    NU8Acceptance.collectBatchWithAction p h config.log (config.toSetup.observers p check) config.localSapling
      config.lifetime (check.map fun verify => (verify,mode))⟩

theorem BatchSetup.build_eq (config : BatchSetup) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) :
    (config.backend p session h check mode).ordinary.build = p.scripts.pq.identity := by
  cases hs : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchSetup.backend,Setup.base,Setup.actionTree,hs,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem BatchSetup.channels (config : BatchSetup) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) :
    TreeChannels p config.toSetup (config.backend p session h check mode).ordinary := by
  constructor
  · intro native
    cases localAction : p.localSinsemilla <;>
      simp only [BatchSetup.backend,Setup.actionTree,Setup.base,native,localAction,Bool.false_eq_true,↓reduceIte] <;> rfl
  · intro native
    cases localSapling : p.localPedersen <;>
      simp only [BatchSetup.backend,Setup.actionTree,Setup.base,native,localSapling,Bool.false_eq_true,↓reduceIte] <;> rfl

def BatchSetup.FreshLifetime (config : BatchSetup) (u v : World) : Prop :=
  (IO.mkRef none : IO _) u = .ok config.lifetime v

/-- The extra batch setup reads its actual plan limits, then allocates an
empty lifetime cell in the same attempt. -/
structure BatchSetup.Reached (config : BatchSetup) (p : NU8Acceptance.Providers) (live : World → Prop)
    (q : Scope) (entry : World) (job : Nat) (s : World) : Prop where
  formed : ∃ start middle, SetupReach p live q entry job config.toSetup start ∧
    readLimits p (p.workers.getD 1) start = .ok config.limits middle ∧
    config.FreshLifetime middle s

def BatchSetup.Loaded (config : BatchSetup) (h : NU8BatchOwner.Handle)
    (token : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (config.lifetime.get : IO _) s = .ok (some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩) t

/-- After a claim the original cell still contains the original hooks. The
finalizer calls `retire` once on the same token; that token may already be
consumed, in which case retirement is harmless. -/
structure BatchSetup.Retirement (config : BatchSetup) (live : World → Prop)
    (h : NU8BatchOwner.Handle) (token : NU8BatchOwner.Token plan) (s : World) where
  readAt : World
  finish : World
  loaded : config.Loaded h token s readAt
  retired : NU8BatchOwner.retire h token readAt = .ok () finish
  ready : live finish

/-- The selected collector installed these hooks after beginning the
indicated token at the exact plan. -/
def BatchSetup.Installed (config : BatchSetup) (h : NU8BatchOwner.Handle)
    (token : NU8BatchOwner.Token plan) (u v : World) : Prop :=
  (config.lifetime.set (some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩) : IO Unit) u = .ok () v

/-- The selected collector allocates the pool from the existing batch plan;
there is no second plan-limit read inside the parallel collector. -/
inductive BatchPoolAt (p : NU8Acceptance.Providers) (bp : Parallel.Plan) (entry : World) :
    Option NU8ParallelPool.Pool → World → Prop where
  | serial (selected : p.workers = none) : BatchPoolAt p bp entry none entry
  | parallel (selected : p.workers.isSome = true) (opened : NU8ParallelPool.create bp entry = .ok pool t) :
      BatchPoolAt p bp entry (some pool) t

def batchScript (p : NU8Acceptance.Providers) (bp : Parallel.Plan) (pool : Option NU8ParallelPool.Pool)
    (cap : Nat) : IO (Except NU8Transparent.CollectFailure NU8Transparent.Collected) :=
  let c := bp.owner.candidate
  let run := match pool with
    | none => NU8Acceptance.ordinaryEngines.scripts
    | some pool => NU8ParallelVM.collect pool
  run p.scripts (collectorId bp.owner.session c) (collectorOrigin bp.owner.session c) c.prepared cap

def batchRecovery (p : NU8Acceptance.Providers) (bp : Parallel.Plan) (pool : Option NU8ParallelPool.Pool)
    (trace : IO.Ref (List Json)) : IO (Except Failure Economics.Replies) :=
  let run := match pool with
    | none => NU8Acceptance.ordinaryEngines.recovery
    | some pool => NU8ParallelWire.recoverySelected pool
  run p.recoveryMode p.shielded bp.owner.candidate.job trace

def resetBatch (p : NU8Acceptance.Providers) (bp : Parallel.Plan) : IO Unit :=
  unless bp.shielded.isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits

structure BatchScriptAt (config : BatchSetup) (p : NU8Acceptance.Providers) (bp : Parallel.Plan)
    (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : NU8Report.Document) (cap : Nat) (s : World) : Prop where
  reached : ∃ body u, BatchPoolAt p bp entry pool body ∧
    config.toSetup.ScopeLogged bp.owner.session bp.owner.candidate coins body u ∧
    (p.oldTranscriptLimit.get : IO Nat) u = .ok cap s

structure BatchBeginAt (config : BatchSetup) (p : NU8Acceptance.Providers) (bp : Parallel.Plan)
    (entry : World) (pool : Option NU8ParallelPool.Pool) (coins : NU8Report.Document)
    (scripts : NU8Transparent.Collected) (limits : NU8MixedShieldedWire.Limits)
    (trace : IO.Ref (List Json)) (s : World) : Prop where
  reached : ∃ cap scriptAt readReset logs allocAt readAt,
    BatchScriptAt config p bp entry pool coins cap scriptAt ∧
    batchScript p bp pool cap scriptAt = .ok (.ok scripts) readReset ∧
    ∃ resetAt, resetOld p scripts.old readReset = .ok () resetAt ∧
      config.toSetup.ScriptsLogged scripts resetAt logs ∧
      (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) logs = .ok trace allocAt ∧
      (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) allocAt = .ok limits readAt ∧
      resetBatch p bp readAt = .ok () s

def batchBegin (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) (bp : Parallel.Plan) :
    IO (Except Failure (NU8BatchOwner.Token bp)) :=
  match check with
  | none => Except.ok <$> NU8BatchOwner.begin h bp
  | some _ => NU8BatchOwner.beginSelected h bp mode

def batchWire (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (token : NU8BatchOwner.Token bp) (limits : NU8MixedShieldedWire.Limits)
    (trace : IO.Ref (List Json)) : IO (Except Failure (List (Batch.Reply bp))) :=
  let observe := config.toSetup.observers p check
  let sapling := p.localSapling.map fun keys =>
    NU8LocalSapling.check keys bp.owner.session bp.mixed config.localSapling
  match check with
  | none => NU8BatchWire.run h token limits p.shielded trace (NU8Acceptance.batchFullCheck p observe)
      (NU8Acceptance.batchResidualCheck observe) sapling
  | some verify => NU8BatchWire.runLocalAction h token limits p.shielded trace
      (NU8Acceptance.batchFullCheck p observe) (NU8Acceptance.batchResidualCheck observe) sapling
      verify (NU8Acceptance.actionObserver config.log)

structure BatchWireAt (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (bp : Parallel.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : NU8Report.Document) (scripts : NU8Transparent.Collected) (limits : NU8MixedShieldedWire.Limits)
    (trace : IO.Ref (List Json)) (token : NU8BatchOwner.Token bp) (s : World) : Prop where
  reached : ∃ begin install,
    BatchBeginAt config p bp entry pool coins scripts limits trace begin ∧
    batchBegin h check mode bp begin = .ok (.ok token) install ∧ config.Installed h token install s

def logBatchRows (config : BatchSetup) (rows : List Json) : IO Unit :=
  config.log.modify (("shielded",toJson rows) :: ·)

def logBatchRecovery (config : BatchSetup) (rows : List Json) : IO Unit :=
  config.log.modify (("recovery",toJson rows) :: ·)

structure BatchRecoveryAt (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (bp : Parallel.Plan) (entry : World) (pool : Option NU8ParallelPool.Pool)
    (coins : NU8Report.Document) (scripts : NU8Transparent.Collected) (rows : List (Batch.Reply bp))
    (trace : IO.Ref (List Json)) (s : World) : Prop where
  reached : ∃ limits shielded token start done docs read logged,
    BatchWireAt config p h check mode bp entry pool coins scripts limits shielded token start ∧
    batchWire config p h check token limits shielded start = .ok (.ok rows) done ∧
    BatchShieldedSource check mode bp rows ∧
    (shielded.get : IO (List Json)) done = .ok docs read ∧ logBatchRows config docs read = .ok () logged ∧
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) logged = .ok trace s

/-- Availability pertains to reached primitive calls. In particular the
owner is funded against the same limits and issued prefix that the wire
will use; there is no assumption about a complete collector return. -/
structure BatchDelivery (live : World → Prop) (config : BatchSetup) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) (lock : NU8BatchOwner.LockModel h)
    (bp : Parallel.Plan) (r : Answers) (entry : World) where
  pool : p.workers.isSome = true → At (NU8ParallelPool.create bp) entry (fun _ t => live t)
  coins : NU8Report.Document
  coinReport : TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
    bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins
  scripts : NU8Transparent.Collected
  scriptRows : scripts.answers = r.scripts ∧ scripts.old = r.old
  scriptReadback : Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true
  scriptDelivery : ∀ pool cap s, BatchScriptAt config p bp entry pool coins cap s → live s →
    At (batchScript p bp pool cap) s (fun out t => out = .ok scripts ∧ live t)
  resetScripts : ∀ pool cap u v, BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok scripts) v → live v →
    At (resetOld p scripts.old) v (fun _ t => live t)
  resetLimits : ∀ pool cap u v w z a b trace limits,
    BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok scripts) v → resetOld p scripts.old v = .ok () w →
    config.toSetup.ScriptsLogged scripts w z →
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) z = .ok trace a →
    (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) a = .ok limits b → live b →
    At (resetBatch p bp) b (fun _ t => live t)
  beginOwner : ∀ pool limits trace s, BatchBeginAt config p bp entry pool coins scripts limits trace s → live s →
    At (batchBegin h check mode bp) s (fun out t => live t ∧ ∃ token, out = .ok token)
  wire : ∀ pool limits trace token s, BatchWireAt config p h check mode bp entry pool coins scripts limits trace token s →
    BatchWireAdmission p check bp limits →
    ∀ groups, batchGroups p check bp limits = .ok groups → Funded h lock groups s → live s →
    At (batchWire config p h check token limits trace) s (fun out t =>
      live t ∧ ∃ rows, out = .ok rows ∧ BatchShieldedSource check mode bp rows)
  recovery : ∀ pool rows trace s, BatchRecoveryAt config p h check mode bp entry pool coins scripts rows trace s →
    live s → At (batchRecovery p bp pool trace) s (fun out t => out = .ok r.recovery ∧ live t)
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u →
    ∀ shielded trace recoveryAt readAt logAt diagnostics t,
    BatchRecoveryAt config p h check mode bp entry (some pool) coins scripts shielded trace recoveryAt →
    batchRecovery p bp (some pool) trace recoveryAt = .ok (.ok r.recovery) readAt →
    (trace.get : IO (List Json)) readAt = .ok diagnostics logAt →
    logBatchRecovery config diagnostics logAt = .ok () t → live t →
    At pool.report t (fun _ next => live next)

/-- Concrete prefix of the collector up to the exact typed recovery call,
plus the actual logs and pool-report cleanup that precede its return. -/
structure BatchCollected (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (bp : Parallel.Plan)
    (observed : Batch.Answers bp) (entry finish : World) : Prop where
  reached : ∃ pool coins scripts trace recoveryAt readAt logAt batchAt diagnostics,
    BatchRecoveryAt config p h check mode bp entry pool coins scripts observed.shielded trace recoveryAt ∧
    batchRecovery p bp pool trace recoveryAt = .ok (.ok observed.recovery) readAt ∧
    (trace.get : IO (List Json)) readAt = .ok diagnostics logAt ∧
    logBatchRecovery config diagnostics logAt = .ok () batchAt ∧
    match pool with
    | none => batchAt = finish
    | some pool => ∃ report written, pool.report batchAt = .ok report written ∧
        config.log.modify (("parallel",report) :: ·) written = .ok () finish

private def batchEngines (pool : Option NU8ParallelPool.Pool) : NU8Acceptance.Engines :=
  match pool with
  | none => NU8Acceptance.ordinaryEngines
  | some pool => ⟨NU8ParallelVM.collect pool,NU8Acceptance.ordinaryEngines.bundles,NU8ParallelWire.recoverySelected pool⟩

private def batchLive (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (pool : Option NU8ParallelPool.Pool) (scripts : NU8Transparent.Collected)
    (trace : IO.Ref (List Json)) (limits : NU8MixedShieldedWire.Limits) (token : NU8BatchOwner.Token bp) :
    IO (Except Failure (Batch.Answers bp)) :=
  config.lifetime.set (some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩) >>= fun _ =>
    (match check with
      | none => batchWire config p h none token limits trace
      | some verify => do
        let raw ← batchWire config p h (some verify) token limits trace
        pure (raw.bind fun rows => (ActionLocalSelection.checkBatch mode bp rows).map fun _ => rows)) >>=
    fun result => do
      let rows ← trace.get
      match result with
      | .error e =>
        let _ ← (if rows.isEmpty then pure () else logBatchRows config rows)
        return .error e
      | .ok es =>
        logBatchRows config rows
        let recoveryTrace ← IO.mkRef []
        let recovery ← batchRecovery p bp pool recoveryTrace
        logBatchRecovery config (← recoveryTrace.get)
        return recovery.map fun replies => ⟨scripts.answers,scripts.old,es,replies⟩

private def batchUse (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (bp : Parallel.Plan) (pool : Option NU8ParallelPool.Pool) :
    IO (Except Failure (Batch.Answers bp)) :=
  NU8Acceptance.withTransparent (batchEngines pool) p bp.owner.session config.log bp.owner.candidate fun scripts => do
    let trace ← IO.mkRef []
    let limits ← p.shieldedLimits.get
    resetBatch p bp
    match ← batchBegin h check mode bp with
    | .error f => pure (.error f)
    | .ok token => batchLive config p h check mode pool scripts trace limits token

private theorem batch_native_begin {h : NU8BatchOwner.Handle} {mode bp α} (next : NU8BatchOwner.Token bp →
    IO (Except Failure α)) :
    (batchBegin h none mode bp >>= fun answer => match answer with
      | .error f => pure (.error f)
      | .ok token => next token) = (NU8BatchOwner.begin h bp >>= next) := by
  funext s
  change EST.bind (EST.bind (NU8BatchOwner.begin h bp) (fun token => EST.pure (Except.ok (ε := Failure) token)))
    (fun answer => match answer with
      | .error f => EST.pure (Except.error f)
      | .ok token => next token) s = EST.bind (NU8BatchOwner.begin h bp) next s
  cases ran : NU8BatchOwner.begin h bp s <;> simp only [EST.bind,EST.pure,ran]

set_option maxHeartbeats 1500000 in
private theorem batchUse_eq (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (bp : Parallel.Plan) (session : Nat) :
    (config.backend p session h check mode).collect bp =
      (match p.workers with
      | none => batchUse config p h check mode bp none
      | some _ => do
        let pool ← NU8ParallelPool.create bp
        try batchUse config p h check mode bp (some pool)
        finally config.log.modify (("parallel",← pool.report) :: ·)) := by
  cases hw : p.workers <;> cases check <;>
    simp only [BatchSetup.backend,NU8Acceptance.collectBatchWithAction,hw,Option.map_none,Option.map_some,
      batchUse,batchEngines,batch_native_begin,join_unless]
  all_goals
    delta batchLive
    simp only [batchBegin,resetBatch,batchWire,batchRecovery,logBatchRows,logBatchRecovery,io_pure_bind,
      io_bind_assoc,join_unless]
  all_goals rfl

/-- Ref ownership of the collector's own log and hooks, allocated by the
worker before validation. Provider limits remain shared one-shot cells. -/
def BatchSetup.Owns (config : BatchSetup) (refs : References live) : Prop :=
  refs.owns config.log.fields ∧ refs.owns (logDocuments config.log) ∧ refs.owns config.lifetime

set_option maxHeartbeats 1500000 in
private theorem BatchDelivery.body {live config p h check mode lock bp r entry}
    (refs : References live) (own : config.Owns refs)
    (d : BatchDelivery live config p h check mode lock bp r entry)
    (checked : ∃ ledger, Transparent.check bp.owner.candidate.prepared p.scripts.pq.identity r.scripts r.old =
      .ok ledger)
    (funding : ∀ pool limits trace token s,
      BatchWireAt config p h check mode bp entry pool d.coins d.scripts limits trace token s → live s →
      BatchWireAdmission p check bp limits ∧ ∃ groups, batchGroups p check bp limits = .ok groups ∧ Funded h lock groups s)
    (pool : Option NU8ParallelPool.Pool) {body : World} (poolAt : BatchPoolAt p bp entry pool body)
    (hs : live body) :
    At (batchUse config p h check mode bp pool) body (fun result t =>
      live t ∧ ∃ observed, result = .ok observed ∧ BatchSource bp r observed ∧
      ∃ trace recoveryAt readAt logAt diagnostics,
        BatchRecoveryAt config p h check mode bp entry pool d.coins d.scripts observed.shielded trace recoveryAt ∧
        batchRecovery p bp pool trace recoveryAt = .ok (.ok observed.recovery) readAt ∧
        (trace.get : IO (List Json)) readAt = .ok diagnostics logAt ∧
        logBatchRecovery config diagnostics logAt = .ok () t) := by
  obtain ⟨fields,documents,hooks⟩ := own
  obtain ⟨ledger,done⟩ := checked
  have scriptsOk : (Transparent.checkLocal p.scripts.legacy.script bp.owner.candidate.prepared
      p.scripts.pq.identity d.scripts.answers d.scripts.old).mapError transparentError = .ok ledger := by
    rw [d.scriptRows.1,d.scriptRows.2]
    simp [Transparent.checkLocal,Transparent.guardResult,done,d.scriptReadback,Except.mapError]
  unfold batchUse NU8Acceptance.withTransparent
  have coins := d.coinReport
  unfold collectorId at coins
  simp only [coins]
  have scopeLog : At (NU8Acceptance.logScope config.log (collectorOrigin bp.owner.session bp.owner.candidate)
      bp.owner.candidate d.coins) body (fun _ t => live t) := by
    unfold NU8Acceptance.logScope NU8Acceptance.Log.document
    exact (refs.modify _ _ documents body hs).bind fun _ t ht => refs.modify _ _ fields t ht
  apply (At.capture scopeLog).bind
  intro ⟨⟩ t ⟨logged,ht⟩
  apply (At.capture (refs.read p.oldTranscriptLimit t ht)).bind
  intro cap u ⟨read,hu⟩
  have scriptsAt : BatchScriptAt config p bp entry pool d.coins cap u := ⟨body,t,poolAt,logged,read⟩
  have acted := At.capture (d.scriptDelivery pool cap u scriptsAt hu)
  have scriptEq : batchScript p bp pool cap = (batchEngines pool).scripts p.scripts
      (collectorId bp.owner.session bp.owner.candidate) (collectorOrigin bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared cap := by cases pool <;> rfl
  rw [scriptEq] at acted
  apply acted.bind
  intro result v ⟨ranScripts,rows,hv⟩
  subst result
  rw [← scriptEq] at ranScripts
  simp only [join_unless]
  apply (At.capture (d.resetScripts pool cap u v scriptsAt ranScripts hv)).bind
  intro ⟨⟩ w ⟨resetDone,hw⟩
  rw [io_pure_bind]
  have recordScripts : At (NU8Acceptance.logTransparent config.log d.scripts) w (fun _ t => live t) := by
    unfold NU8Acceptance.logTransparent NU8Acceptance.Log.document
    exact (refs.modify _ _ documents w hw).bind fun _ t ht => refs.modify _ _ fields t ht
  apply (At.capture recordScripts).bind
  intro ⟨⟩ z ⟨scriptLogged,hz⟩
  simp only [scriptsOk]
  apply (At.capture (refs.alloc ([] : List Json) z hz)).bind
  intro trace a ⟨allocated,ha⟩
  apply (At.capture (refs.read p.shieldedLimits a ha)).bind
  intro limits b ⟨limitsRead,hb⟩
  apply (At.capture (d.resetLimits pool cap u v w z a b trace limits scriptsAt ranScripts resetDone
    scriptLogged allocated limitsRead hb)).bind
  intro ⟨⟩ begin ⟨limitsReset,hBegin⟩
  have beginAt : BatchBeginAt config p bp entry pool d.coins d.scripts limits trace begin :=
    ⟨cap,u,v,z,a,b,scriptsAt,ranScripts,w,resetDone,scriptLogged,allocated,limitsRead,limitsReset⟩
  have begun := At.capture (d.beginOwner pool limits trace begin beginAt hBegin)
  apply begun.bind
  intro answer install ⟨began,hInstall,token,returned⟩
  subst answer
  unfold batchLive
  apply (At.capture (refs.write config.lifetime _ hooks install hInstall)).bind
  intro ⟨⟩ reached ⟨installed,hReached⟩
  have wireAt : BatchWireAt config p h check mode bp entry pool d.coins d.scripts limits trace token reached :=
    ⟨begin,install,beginAt,began,installed⟩
  obtain ⟨admitted,groups,requests,funded⟩ := funding pool limits trace token reached wireAt hReached
  have delivered := At.capture (d.wire pool limits trace token reached wireAt admitted groups requests funded hReached)
  have joined :
      At (match check with
        | none => batchWire config p h none token limits trace
        | some verify => do
          let raw ← batchWire config p h (some verify) token limits trace
          pure (raw.bind fun rows => (ActionLocalSelection.checkBatch mode bp rows).map fun _ => rows))
      reached (fun out t => live t ∧ ∃ rows, out = .ok rows ∧
        batchWire config p h check token limits trace reached = .ok (.ok rows) t ∧
        BatchShieldedSource check mode bp rows) := by
    cases hc : check with
    | none =>
      simp only [hc] at delivered ⊢
      exact delivered.weaken (fun out t ⟨ran,hl,rows,returned,rowsOk⟩ =>
        ⟨hl,rows,returned,returned ▸ ran,rowsOk⟩)
    | some verify =>
      simp only [hc] at delivered ⊢
      apply delivered.bind
      intro out t ⟨ran,hl,rows,returned,rowsOk⟩
      subst out
      exact At.pure ⟨hl,rows,by simp [Except.bind,rowsOk.gate rfl,Except.map],ran,rowsOk⟩
  apply joined.bind
  intro result wireDone ⟨hDone,rows,returned,answered,shielded⟩
  subst result
  apply (At.capture (refs.read trace wireDone hDone)).bind
  intro docs readAt ⟨readDocs,hRead⟩
  apply (At.capture (refs.modify config.log.fields _ fields readAt hRead)).bind
  intro ⟨⟩ logged ⟨logDone,hLogged⟩
  apply (At.capture (refs.alloc ([] : List Json) logged hLogged)).bind
  intro recoveryTrace next ⟨opened,hNext⟩
  have recoveryAt : BatchRecoveryAt config p h check mode bp entry pool d.coins d.scripts rows recoveryTrace next :=
    ⟨limits,trace,token,reached,wireDone,docs,readAt,logged,wireAt,answered,shielded,readDocs,logDone,opened⟩
  apply (At.capture (d.recovery pool rows recoveryTrace next recoveryAt hNext)).bind
  intro recovered recoveredAt ⟨delivered,recoveredEq,hRecovered⟩
  subst recovered
  apply (At.capture (refs.read recoveryTrace recoveredAt hRecovered)).bind
  intro diagnostics logAt ⟨diag,hLog⟩
  apply (At.capture (refs.modify config.log.fields _ fields logAt hLog)).bind
  intro ⟨⟩ finish ⟨logRecovery,hFinish⟩
  let observed : Batch.Answers bp := ⟨d.scripts.answers,d.scripts.old,rows,r.recovery⟩
  exact At.pure ⟨hFinish,observed,rfl,
    ⟨d.scriptRows.1,d.scriptRows.2,rfl,shielded.checks,shielded.sapling,shielded.action⟩,
    recoveryTrace,next,recoveredAt,logAt,diagnostics,recoveryAt,delivered,diag,logRecovery⟩

set_option maxHeartbeats 1500000 in
theorem BatchDelivery.realize {live config p h check mode lock bp r entry session}
    (refs : References live) (own : config.Owns refs)
    (d : BatchDelivery live config p h check mode lock bp r entry)
    (checked : ∃ ledger, Transparent.check bp.owner.candidate.prepared p.scripts.pq.identity r.scripts r.old =
      .ok ledger)
    (funding : ∀ pool limits trace token s,
      BatchWireAt config p h check mode bp entry pool d.coins d.scripts limits trace token s → live s →
      BatchWireAdmission p check bp limits ∧ ∃ groups, batchGroups p check bp limits = .ok groups ∧ Funded h lock groups s)
    (hs : live entry) :
    At ((config.backend p session h check mode).collect bp) entry (fun result t =>
      live t ∧ ∃ observed, result = .ok observed ∧ BatchSource bp r observed ∧
        BatchCollected config p h check mode bp observed entry t) := by
  rw [batchUse_eq]
  cases workers : p.workers with
  | none =>
    refine (d.body refs own checked funding none (.serial workers) hs).weaken ?_
    intro result t ⟨hl,observed,returned,source,trace,u,v,w,rows,recovered,read,diag,logged⟩
    exact ⟨hl,observed,returned,source,none,d.coins,d.scripts,trace,u,v,w,t,rows,recovered,read,diag,logged,rfl⟩
  | some n =>
    apply (At.capture (d.pool (by simp [workers]))).bind
    intro pool start ⟨opened,hStart⟩
    have pooled : BatchPoolAt p bp entry (some pool) start := .parallel (by simp [workers]) opened
    apply at_finally (d.body refs own checked funding (some pool) pooled hStart)
    intro result t ⟨hl,observed,returned,source,trace,u,v,w,rows,recovered,read,diag,logged⟩
    have same := source.recovery
    apply (At.capture (d.report pool start pooled observed.shielded trace u v w rows t recovered
      (same ▸ read) diag logged hl)).bind
    intro report z ⟨readReport,hz⟩
    exact (At.capture (refs.modify config.log.fields _ own.1 z hz)).weaken fun _ finish ⟨reported,hFinish⟩ =>
      ⟨hFinish,observed,returned,source,some pool,d.coins,d.scripts,trace,u,v,w,t,rows,recovered,read,diag,logged,
        report,z,readReport,reported⟩

/-- At the actual claim linearization point, the token must still be current
and all of its groups settled. Mere serializability does not imply this:
another invocation could have retired the token before the lock was taken. -/
def SettledClaim {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (token : NU8BatchOwner.Token plan) (s : World) (result : Bool) (t : World) : Prop :=
  ∃ read written, (lock.state s).Continues read ∧
    NU8BatchOwner.LiveEffect read token false NU8BatchOwner.State.claim result written ∧
    written.Continues (lock.state t) ∧
    ∃ current, read.live = some current ∧ current.key = token.key ∧
      current.busy = false ∧ current.pending = none

private theorem SettledClaim.accepted {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {s result t} (settled : SettledClaim lock token s result t) :
    result = true := by
  obtain ⟨_,_,_,effect,_,current,openAt,key,idle,complete⟩ := settled
  rcases effect with ⟨_,_,wrong⟩ | ⟨active,same,_,value,_⟩
  · exact (wrong current openAt key).elim
  · have eq := Option.some.inj (same.symm.trans openAt)
    subst active
    simpa [NU8BatchOwner.State.claim,idle,complete] using value.symm

/-- Availability at the claim boundary is tied to the exact private
lifetime write of the collector and to the one owner that made it. The
condition is at the core's exit, not at fresh allocation, and excludes
concurrent invalidation only during the still-live claim. -/
structure ClaimUse (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (token : NU8BatchOwner.Token plan) (mode : Mode) (entries : List OwnedEntry) (s : World) where
  readAt : World
  claimedAt : World
  loaded : config.Loaded h token s readAt
  readFrame : (lock.state s).Continues (lock.state readAt)
  result : Bool
  claimReturned : NU8BatchOwner.claim h token readAt = .ok result claimedAt
  settled : SettledClaim lock token readAt result claimedAt
  retirement : config.Retirement live h token claimedAt
  retirementFrame : (lock.state claimedAt).Continues (lock.state retirement.readAt)
  /-- All exported conditional observations belong to the same live
  journal, including after any earlier failed or abandoned attempt. -/
  trace : ∀ row ∈ entries, (lock.state s).HasEntry row
  strict : mode = .strict → entries = []

theorem ClaimUse.claim {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config mode entries s}
    (use : ClaimUse live h lock config token mode entries s) :
    NU8BatchOwner.claim h token use.readAt = .ok true use.claimedAt :=
  use.settled.accepted ▸ use.claimReturned

theorem ClaimUse.entriesAfterClaim {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config mode entries s}
    (use : ClaimUse live h lock config token mode entries s) :
    ∀ row ∈ entries, (lock.state use.claimedAt).HasEntry row :=
  fun row seen => (use.readFrame.trans (lock.claim_history use.claimReturned)).hasEntry (use.trace row seen)

theorem ClaimUse.entriesAfterRetire {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config mode entries s}
    (use : ClaimUse live h lock config token mode entries s) :
    ∀ row ∈ entries, (lock.state use.retirement.finish).HasEntry row :=
  fun row seen => (use.retirementFrame.trans (lock.retire_history use.retirement.retired)).hasEntry
    (use.entriesAfterClaim row seen)

/-- Reachability of this exact successful validation, from its original
collector and the actual tree/history tail to the authorization exit. -/
structure BatchExit (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Mode) (session : Nat) (q : Scope) (x : Prescription)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (start entered collected exit : World)
    (observed : Batch.Answers (Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan))
    (out : Ready q) : Prop where
  entrance : CollectReached (config.backend p session h check mode).ordinary q start c x.header entered
  collect : (config.backend p session h check mode).collect _ entered = .ok (.ok observed) collected
  collectedSite : BatchCollected config p h check mode _ observed entered collected
  tail : ∃ w, BatchTailReached (config.backend p session h check mode) q c w x collected exit
  result : validateBatchM (config.backend p session h check mode) q start = .ok (.ok out) exit

def batchHooks (h : NU8BatchOwner.Handle) (token : NU8BatchOwner.Token bp) : Option (IO Bool × IO Unit) :=
  some (NU8BatchOwner.claim h token,NU8BatchOwner.retire h token)

/-- Operational laws for the exact installed cell. The read and claim
boundaries are indexed by the completed validator and by the actual
claim. `between` and `tail` describe absence of a write to this private
cell, not absence of other provider effects. -/
structure BatchHookFrame (config : BatchSetup) (h : NU8BatchOwner.Handle)
    (lock : NU8BatchOwner.LockModel h) (token : NU8BatchOwner.Token bp)
    (live : World → Prop) (install wireStart collectorExit validatorExit : World) where
  value : World → Option (IO Bool × IO Unit)
  write : config.Installed h token install wireStart → value wireStart = batchHooks h token
  between : value collectorExit = value wireStart
  tail : value validatorExit = value collectorExit
  load : value validatorExit = batchHooks h token →
    ∃ readAt, config.Loaded h token validatorExit readAt ∧
      (lock.state validatorExit).Continues (lock.state readAt)
  claim : ∀ readAt, config.Loaded h token validatorExit readAt →
    ∃ result claimedAt, NU8BatchOwner.claim h token readAt = .ok result claimedAt ∧
      SettledClaim lock token readAt result claimedAt ∧ value claimedAt = value validatorExit
  reload : ∀ readAt result claimedAt, config.Loaded h token validatorExit readAt →
    NU8BatchOwner.claim h token readAt = .ok result claimedAt →
    value claimedAt = batchHooks h token →
    ∃ retireAt, config.Loaded h token claimedAt retireAt ∧
      (lock.state claimedAt).Continues (lock.state retireAt) ∧
      At (NU8BatchOwner.retire h token) retireAt (fun _ t => live t)

private theorem BatchWireUse.entries {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {config p check mode bp token limits trace rows u v}
    (answered : batchWire config p h check token limits trace u = .ok (.ok rows) v)
    (selected : BatchShieldedSource check mode bp rows)
    (timed : BatchWireUse lock check mode token rows v) :
    ∀ entry ∈ rows.flatMap Batch.Reply.entries, (lock.state v).HasEntry entry := by
  cases check with
  | none => exact BatchWireUse.native_entries (by simpa only [batchWire] using answered) timed
  | some _ => exact BatchWireUse.local_entries selected timed

private theorem BatchWireUse.strict_entries {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {config p check bp token limits trace rows u v}
    (answered : batchWire config p h check token limits trace u = .ok (.ok rows) v)
    (selected : BatchShieldedSource check .strict bp rows)
    (timed : BatchWireUse lock check .strict token rows v) :
    rows.flatMap Batch.Reply.entries = [] := by
  cases check with
  | none => exact BatchWireUse.native_strict (by simpa only [batchWire] using answered) timed
  | some _ => exact ActionLocalSelection.audit_no_entries (selected.gate rfl)

/-- Lifecycle laws are requested only after this exact validator exit and
for the exact wire call and hook write in its collected prefix. -/
def BatchUses (live : World → Prop) (config : BatchSetup) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h) (check : Action) (mode : Mode)
    (session : Nat) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan) (start : World) : Prop :=
  ∀ c entered collected exit,
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ (observed : Batch.Answers bp) out,
    live exit → Demanded q x c → BatchExit config p h check mode session q x c plan start entered collected exit
      observed out →
    ∀ pool coins scripts limits trace (token : NU8BatchOwner.Token bp) begin install wireAt wireDone,
    BatchBeginAt config p bp entered pool coins scripts limits trace begin →
    batchBegin h check mode bp begin = .ok (.ok token) install →
    config.Installed h token install wireAt →
    batchWire config p h check token limits trace wireAt = .ok (.ok observed.shielded) wireDone →
    BatchWireUse lock check mode token observed.shielded wireDone ∧
    (lock.state wireDone).Continues (lock.state collected) ∧
    (lock.state collected).Continues (lock.state exit) ∧
    Nonempty (BatchHookFrame config h lock token live install wireAt collected exit)

private theorem BatchUses.claimUse {live config p h lock check mode session q x plan start c entered collected exit
    observed out}
    (uses : BatchUses live config p h lock check mode session q x plan start)
    (hl : live exit) (demand : Demanded q x c) (path : BatchExit config p h check mode session q x c plan
      start entered collected exit observed out) :
    ∃ token : NU8BatchOwner.Token (Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan),
      Nonempty (ClaimUse live h lock config token mode observed.entries exit) := by
  obtain ⟨pool,coins,scripts,_,_,_,_,_,_,recovery,_⟩ := path.collectedSite.reached
  obtain ⟨limits,trace,token,wireAt,wireDone,_,_,_,wire,answered,shielded,_⟩ := recovery.reached
  obtain ⟨begin,install,begunAt,began,wrote⟩ := wire.reached
  obtain ⟨timed,throughCollector,throughValidator,⟨frame⟩⟩ :=
    uses c entered collected exit observed out hl demand path pool coins scripts limits trace token
      begin install wireAt wireDone begunAt began wrote answered
  have initialized := (frame.tail.trans frame.between).trans (frame.write wrote)
  obtain ⟨readAt,loaded,readFrame⟩ := frame.load initialized
  obtain ⟨result,claimedAt,claimed,settled,kept⟩ := frame.claim readAt loaded
  obtain ⟨retireAt,reloaded,retireFrame,finished⟩ := frame.reload readAt result claimedAt loaded claimed
    (kept.trans initialized)
  obtain ⟨⟨⟩,finish,retired,hFinish⟩ := finished
  refine ⟨token,⟨⟨readAt,claimedAt,loaded,readFrame,result,claimed,settled,
    ⟨retireAt,finish,reloaded,retired,hFinish⟩,retireFrame,?_,?_⟩⟩⟩
  · intro row seen
    exact (throughCollector.trans throughValidator).hasEntry (timed.entries answered shielded row seen)
  · intro strict
    subst mode
    exact timed.strict_entries answered shielded

/-- Mode selection and reporting belong to the same owner. Reporting is
entered after the real retirement, not in every live world. -/
structure BatchSelection (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (mode : Mode) (live : World → Prop) (s : World) : Prop where
  handle : p.batch = some h
  snapshot : At (NU8BatchOwner.mode h) s (fun selected t => selected = some mode ∧ live t)
  report : ∀ {lock : NU8BatchOwner.LockModel h} {config plan token entries u}
    (used : ClaimUse live h lock config (plan := plan) token mode entries u),
    At (NU8BatchOwner.reportDocument h) used.retirement.finish (fun _ t => live t)

private def Claimed (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (mode : Mode) (q : Scope) (x : Prescription)
    (r : Except Failure (Ready q)) (s : World) : Prop :=
  live s ∧ ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan),
      Nonempty (ClaimUse live h lock config token mode out.assurance.entries s)

private theorem retire_at {live : World → Prop} {config : BatchSetup}
    {h : NU8BatchOwner.Handle} {token : NU8BatchOwner.Token plan} {s : World}
    (retire : config.Retirement live h token s) :
    At (do if let some issued ← config.lifetime.get then issued.retire) s
      (fun _ t => live t ∧ t = retire.finish) := by
  have loaded := retire.loaded
  unfold BatchSetup.Loaded at loaded
  refine At.bind (p := fun hooks t =>
    hooks = some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩ ∧ t = retire.readAt)
    ⟨_,_,loaded,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,retire.retired,retire.ready,rfl⟩

/-- The state and conditional observations are those of the same installed
candidate. The trace witness survives the actual claim and retirement;
a mode switch does not reconstruct or replace the issued rows. -/
def PrescribedOut {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (mode : Mode) (q : Scope) (x : Prescription) (r : Except Failure (Ready q)) : Prop :=
  ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    (mode = .strict → out.assurance.entries = []) ∧
    ∃ retiredAt, ∀ entry ∈ out.assurance.entries, (lock.state retiredAt).HasEntry entry

/-- After legal owner steps, readback joins both the frozen request and the
terminal row at the original ticket. In particular a retry cannot replace
the observation of an earlier successful claim. -/
theorem ClaimUse.rows {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {live config mode plan} {token : NU8BatchOwner.Token plan} {entries u s t rows}
    (claimed : ClaimUse live h lock config token mode entries u)
    (continued : (lock.state u).Continues (lock.state s))
    (trace : NU8BatchOwner.sessionTrace h s = .ok rows t) :
    ∀ entry ∈ entries, rows[entry.row.sequence]? = some (entry.request,entry.row) :=
  fun entry member => lock.entry_at_trace (claimed.trace entry member) continued trace

set_option maxHeartbeats 1500000 in
private theorem selected_batch {p : NU8Acceptance.Providers} {check : Action}
    {h mode session traces record q s live} {P : Except Failure (Ready q) → Prop} (actionMode : ActionMode p check)
    (selected : BatchSelection p h mode live s)
    (body : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → live t →
      At (NU8Acceptance.attemptWithAction p session traces id (some h)
      (check.map fun c => (c,some mode)) q record) t (fun r u => live u ∧ P r)) :
    At (selectedWorker p check session traces record q) s (fun r t => live t ∧ P r) := by
  cases record with
  | none =>
    cases check with
    | none =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,NU8Acceptance.attemptSelected,selected.handle]
      apply (At.capture selected.snapshot).bind
      intro chosen t ⟨read,same,ht⟩
      subst chosen
      exact body t read ht
    | some check =>
      have compatible : p.redpallas.isSome = false := by simpa using actionMode.compatible
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,compatible,Bool.false_eq_true,↓reduceIte,
        selected.handle]
      apply (At.capture selected.snapshot).bind
      intro chosen t ⟨read,same,ht⟩
      subst chosen
      exact body t read ht
  | some emit =>
    simp only [selectedWorker,NU8Acceptance.attemptRecordAuthorized,actionMode.compatible,
      Bool.false_eq_true,↓reduceIte,selected.handle]
    apply (At.capture selected.snapshot).bind
    intro chosen t ⟨read,same,ht⟩
    subst chosen
    exact body t read ht

abbrev BatchPrimitives (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Mode) (check : Action) (session : Nat)
    (m : Meaning) (q : Scope) (x : Prescription) (s : World) (job : Nat) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) u, config.Reached p live q entry job u →
    Services live m (config.backend p session h check mode).ordinary q x ∧
      BatchSelectedTrees live m p config.toSetup (config.backend p session h check mode) q x u

abbrev BatchCollectors (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Mode) (lock : NU8BatchOwner.LockModel h)
    (check : Action) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (s : World) (job : Nat) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    ∀ c, Demanded q x c →
    let b := config.backend p session h check mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ u, live u → CollectReached b.ordinary q start c x.header u →
    Nonempty (BatchDelivery live config p h check mode lock bp r u)

abbrev BatchFunding (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Mode) (lock : NU8BatchOwner.LockModel h)
    (check : Action) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (s : World) (job : Nat) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    ∀ c, Demanded q x c →
    let b := config.backend p session h check mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ u, live u → CollectReached b.ordinary q start c x.header u →
    ∀ (d : BatchDelivery live config p h check mode lock bp r u) pool limits trace token v,
    BatchWireAt config p h check mode bp u pool d.coins d.scripts limits trace token v → live v →
    BatchWireAdmission p check bp limits ∧ ∃ groups, batchGroups p check bp limits = .ok groups ∧ Funded h lock groups v

abbrev BatchLifecycle (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Mode) (lock : NU8BatchOwner.LockModel h)
    (check : Action) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (s : World) (job : Nat) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    BatchUses live config p h lock check mode session q x plan start

set_option maxHeartbeats 1500000 in
/-- Adequacy on the real selected batch branch, including its private
claim, retirement, and the original recording callback. -/
theorem batch_authorized_complete {p : NU8Acceptance.Providers} {live h mode check session traces record q x plan r s m job}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p check)
    (profile : Profile p q) (e : Effects p live) (selection : BatchSelection p h mode live s)
    (rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → RoundSetup p live t job)
    (source : Acceptance.Admitted m q x plan p.scripts.pq.identity r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (primitives : BatchPrimitives live p h mode check session m q x s job)
    (lock : NU8BatchOwner.LockModel h)
    (funding : BatchFunding live p h mode lock check session q x plan r s job)
    (collect : BatchCollectors live p h mode lock check session q x plan r s job)
    (uses : BatchLifecycle live p h mode lock check session q x plan s job)
    (output : RecordOutput live traces record) :
    At (selectedWorker p check session traces record q) s
      (fun result t => live t ∧ PrescribedOut lock mode q x result) := by
  apply selected_batch actionMode selection
  intro u modeRead _
  let round := rounds u modeRead
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  simp only [noConflict,Bool.false_eq_true,↓reduceIte,id_eq]
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.middle)
    ⟨_,_,round.sapling,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.finish)
    ⟨_,_,round.action,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  let s₂ := round.finish
  have l₂ := round.ready
  simp only [BEq.rfl,↓reduceIte]
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₂ l₂)).bind
  intro sapling s₃ ⟨rS,l₃⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₃ l₃)).bind
  intro action s₄ ⟨rA,l₄⟩
  apply (At.capture (e.refs.alloc (#[] : Array String) s₄ l₄)).bind
  intro stages s₅ ⟨rStages,l₅⟩
  apply (At.capture (log_alloc_owned e.refs _ s₅ l₅)).bind
  intro log s₆ ⟨rLog,fieldsOwned,docsOwned,l₆⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₆ l₆)).bind
  intro jubjub s₇ ⟨rJ,l₇⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₇ l₇)).bind
  intro localSapling s₈ ⟨rLS,l₈⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₈ l₈)).bind
  intro pallas s₉ ⟨rP,l₉⟩
  let a : Setup := ⟨job,sapling,action,stages,log,jubjub,localSapling,pallas⟩
  have allocated : Setup.allocate q job s₂ = .ok a s₉ := by
    unfold Setup.allocate initialLog
    rw [bind_at_ok rS,bind_at_ok rA,bind_at_ok rStages,bind_at_ok rLog,
      bind_at_ok rJ,bind_at_ok rLS,bind_at_ok rP]
    rfl
  have setup : SetupReach p live q u job a s₉ := ⟨⟨round,allocated⟩,rfl⟩
  have limitsLive : Live live (NU8Acceptance.planLimits p (p.workers.getD 1)) := by
    intro w hw
    unfold NU8Acceptance.planLimits
    io_ref e.refs at w using hw; intro _ v hv
    io_ref e.refs at v using hv; intro _ z hz
    exact At.pure hz
  apply (At.capture (limitsLive s₉ l₉)).bind
  intro limits s₁₀ ⟨limitsRead,l₁₀⟩
  apply (At.capture (e.refs.allocOwned (none : Option NU8Acceptance.BatchLifetime) s₁₀ l₁₀)).bind
  intro lifetime s₁₁ ⟨lifetimeRead,hooksOwned,l₁₁⟩
  let config : BatchSetup := ⟨a,limits,lifetime⟩
  have reached : config.Reached p live q u job s₁₁ := ⟨s₉,s₁₀,setup,limitsRead,lifetimeRead⟩
  have own : config.Owns e.refs := ⟨fieldsOwned,docsOwned,hooksOwned⟩
  obtain ⟨services,trees⟩ := primitives u modeRead config s₁₁ reached
  have validation := batch_complete_owned
    (collectedEvidence := fun _ entered done observed => BatchCollected config p h check mode _ observed entered done)
    services ((config.build_eq p session h check mode).symm ▸ source) prior initialS initialM time
    (fun c w t demand atTrees alive =>
      (trees c w t demand atTrees alive).realize (config.channels p session h check mode))
    (fun c demand w hw entered => by
      obtain ⟨delivery⟩ := collect u modeRead config s₁₁ reached c demand w hw entered
      have accepted := AuthorizationProgress.transparent_complete source.obligations.modern
        source.obligations.resources source.obligations.historical
      have checked : ∃ ledger, Transparent.check c.prepared p.scripts.pq.identity r.scripts r.old = .ok ledger := by
        rw [demand.prepared]
        exact ⟨_,accepted⟩
      exact delivery.realize e.refs own checked
        (funding u modeRead config s₁₁ reached c demand w hw entered delivery) hw) l₁₁
  have run := checked_run profile (s := s₁₁) (post := Claimed live h lock config mode q x) (by
    obtain ⟨_,t,result,hl,out,rfl,after,c,demand,observed,
      ⟨entered,done,collectorAt,collected,collectorSite,tail⟩,_,entries,_⟩ := validation
    have path : BatchExit config p h check mode session q x c plan s₁₁ entered done t observed out :=
      ⟨collectorAt,collected,collectorSite,tail,result⟩
    obtain ⟨token,use⟩ := (uses u modeRead config s₁₁ reached).claimUse hl demand path
    exact ⟨_,t,result,hl,out,rfl,after,_,token,entries.symm ▸ use⟩)
  -- A failed claim uses the existing early return. Here the primitive
  -- `claim` is available for the exact loaded token, so execution reaches
  -- retirement and then the original batch observation tail.
  let checked (v : Except (Except Failure (Ready q)) (Except Failure (Ready q))) (t : World) : Prop :=
    live t ∧ ∃ out : Ready q, v = .ok (.ok out) ∧ out.after = x.after q.before ∧
      ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan) (u : World)
        (use : ClaimUse live h lock config token mode out.assurance.entries u), use.retirement.finish = t
  apply At.bind (p := checked)
  · let beforeCleanup (result : Except (Except Failure (Ready q)) (Except Failure (Ready q))) (t : World) : Prop :=
      ∃ (out : Ready q), result = .ok (.ok out) ∧ out.after = x.after q.before ∧
        ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan) (u : World)
          (use : ClaimUse live h lock config token mode out.assurance.entries u), use.claimedAt = t
    refine at_finally (p := beforeCleanup) ?_ ?_
    swap
    · intro _ t ⟨out,done,after,_,_,_,use,world⟩
      subst t
      exact (retire_at use.retirement).weaken (fun _ _ ⟨stillLive,finished⟩ =>
        ⟨stillLive,out,done,after,_,_,_,use,finished.symm⟩)
    apply At.bind (p := Claimed live h lock config mode q x)
    · cases hc : check <;>
        simp only [hc,BatchSetup.backend,config,Setup.base,Setup.actionTree,Setup.observers,
          Setup.pallasEnabled,Setup.workerCollector,Option.map_none,Option.map_some] at run ⊢ <;>
        exact run
    · intro result w ⟨hw,out,issued,after,_,token,⟨use⟩⟩
      subst result
      have read := use.loaded
      unfold BatchSetup.Loaded at read
      refine At.bind (p := fun hooks t =>
        hooks = some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩ ∧ t = use.readAt)
        ⟨_,_,read,rfl,rfl⟩ ?_
      rintro _ _ ⟨rfl,rfl⟩
      refine At.bind (p := fun accepted z => accepted = true ∧ z = use.claimedAt)
        ⟨_,_,use.claim,rfl,rfl⟩ ?_
      rintro _ _ ⟨rfl,rfl⟩
      exact At.pure ⟨out,rfl,after,_,token,w,use,rfl⟩
  · intro terminal w ⟨hw,out,done,after,_,_,_,use,finished⟩
    subst terminal w
    try simp only [EarlyReturn.runK,io_pure_bind]
    apply (selection.report use).bind
    intro _ v hv
    io_ref e.refs at v using hv; intro _ y hy
    io_ref e.refs at y using hy; intro _ z hz
    io_ref e.refs at z using hz; intro _ u hu
    io_ref e.refs at u using hu; intro _ v hv
    io_ref e.refs at v using hv; intro _ y hy
    io_ref e.refs at y using hy; intro _ z hz
    io_ref e.refs at z using hz; intro _ u hu
    io_ref e.refs at u using hu; intro _ w hw
    have result : PrescribedOut lock mode q x (.ok out) := ⟨out,rfl,after,use.strict,use.retirement.finish,use.entriesAfterRetire⟩
    cases localSaplingMode : p.localSapling <;> cases record <;>
      (try simp only [localSaplingMode,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,io_pure_bind]) <;>
      attempt_tail e recording output into traces at w with hw and result

end Zcash.Runtime.NU8AttemptCapacity
