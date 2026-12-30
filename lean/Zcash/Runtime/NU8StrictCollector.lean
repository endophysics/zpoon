module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8RedJubjubCollector
public import Zcash.Runtime.NU8BatchPublication
public import Zcash.Runtime.NU8ParallelWire

public section
namespace Zcash.Runtime.NU8StrictCollector

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open NU8BatchWire (World)

abbrev Log := IO.Ref (List (String × Json))

/-- The selected serial transparent and recovery engines are the production
ones. Calls are recorded at their real argument and world boundaries. -/
def ordinary (p : Providers) (session : Nat) (log : Log) :=
  NU8Acceptance.collect p session log

/-- The production audit path installs this same generation's lifetime hooks.
The proof exposes the actual closure, not a second implementation. -/
structure BatchCollector (p : Providers) (h : NU8BatchOwner.Handle) where private mk ::
  log : Log
  observe : NU8RedJubjub.Observers
  private localTrace : NU8LocalSapling.Trace
  private lifetime : IO.Ref (Option BatchLifetime)

def BatchCollector.run {p h} (c : BatchCollector p h) :=
  collectBatch p h c.log c.observe c.localTrace c.lifetime

/-- Refer to the collector in the worker readback configuration, with its
actual private lifetime reference and signature observers. -/
def BatchCollector.ofConfiguration (config : NU8BatchPublication.Configuration)
    (p : Providers) (h : NU8BatchOwner.Handle) : BatchCollector p h :=
  ⟨config.log,config.observe p,config.localSapling,config.lifetime⟩

theorem batch_backend {config : NU8BatchPublication.Configuration} {p h session} :
    (BatchCollector.ofConfiguration config p h).run = (config.backend p session h).collect := by
  unfold BatchCollector.run BatchCollector.ofConfiguration NU8BatchPublication.Configuration.backend
  rfl

theorem backend_session {config : NU8BatchPublication.Configuration} {p h session} :
    (config.backend p session h).session = session := by
  unfold NU8BatchPublication.Configuration.backend
  rfl

theorem backend_build {config : NU8BatchPublication.Configuration} {p h session} :
    (config.backend p session h).ordinary.build = p.scripts.pq.identity := by
  unfold NU8BatchPublication.Configuration.backend
  cases p.localPedersen <;> cases p.localSinsemilla <;> rfl

/-- The production local authorization adapter used by local RedPallas and
local Sinsemilla when the gate is not run before recovery. -/
def localOrdinary (p : Providers) (session : Nat) (log : Log)
    (observe : List RedPallas.Observation → IO Unit) :=
  RedPallas.collect observe (ordinary p session log)

abbrev ScriptEngine := NU8PolicyProviders.Backends → String → Json → Policy.Prepared → Nat →
  IO (Except NU8Transparent.CollectFailure NU8Transparent.Collected)

/-- Raw script family reply passed by `withTransparent` to the reached
native or audited shielded stage. Only its prescribed request is interpreted. -/
@[expose] def ScriptsObserved (engine : ScriptEngine) (p : Providers) (session : Nat)
    (candidate : Economics.Candidate) (scripts : NU8Transparent.Collected) : Prop :=
  ∃ cap s t, engine p.scripts s!"{session}:{candidate.original.input.job}"
    (Json.mkObj [("session",toJson session),("generation",toJson candidate.original.input.job),
      ("block",.str candidate.prepared.block.headerId.displayHex),
      ("fingerprint",.str candidate.prepared.block.fingerprint.displayHex)])
    candidate.prepared cap s = .ok (.ok scripts) t

/-- The selected engines are determined before collection. For a scheduled
batch the pool here is the one allocated by this invocation, not a second
pool with the same plan. -/
inductive CollectorEngine where
  | serial
  | parallel (pool : NU8ParallelPool.Pool)

def CollectorEngine.scripts : CollectorEngine → ScriptEngine
  | .serial => @NU8Transparent.collect
  | .parallel pool => NU8ParallelVM.collect pool

def CollectorEngine.recovery : CollectorEngine → NU8Recovery.Selection → String → NU8ParallelWire.RecoveryCollector
  | .serial => NU8Recovery.selected
  | .parallel pool => NU8ParallelWire.recoverySelected pool

/-- Named collector routes, not decompositions of arbitrary `IO` functions. -/
inductive CollectorPath (p : Providers) where
  | native (session : Nat) (log : Log) (candidate : Economics.Candidate) (plan : MixedShielded.Plan)
  | batch {h : NU8BatchOwner.Handle} (config : BatchCollector p h) (plan : Parallel.Plan)

def CollectorPath.Result : CollectorPath p → Type
  | .native .. => Except Failure Answers
  | .batch _ plan => Except Failure (Batch.Answers plan)

def CollectorPath.run (path : CollectorPath p) : IO path.Result :=
  match path with
  | .native session log candidate plan => ordinary p session log candidate plan
  | .batch config plan => config.run plan

def CollectorPath.session : CollectorPath p → Nat
  | .native session .. => session
  | .batch _ plan => plan.owner.session

def CollectorPath.candidate : CollectorPath p → Economics.Candidate
  | .native _ _ c _ => c
  | .batch _ plan => plan.owner.candidate

def CollectorPath.log : CollectorPath p → Log
  | .native _ log .. => log
  | .batch config _ => config.log

noncomputable def CollectorPath.select : CollectorPath p → IO CollectorEngine
  | .native .. => pure .serial
  | .batch _ plan => match p.workers with
    | none => pure .serial
    | some _ => CollectorEngine.parallel <$> NU8ParallelPool.create plan

private noncomputable def scriptPrefix (p : Providers) (session : Nat) (log : Log) (c : Economics.Candidate)
    (scripts : ScriptEngine) : IO (Option NU8Transparent.Collected) := do
  let job := c.original.input.job
  let id := s!"{session}:{job}"
  let original := Json.mkObj [("session",toJson session),("generation",toJson job),
    ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]
  let .ok coins := TypedCoinReport.report id c.prepared.request.parent c.prepared.proposal
    | return none
  log.modify ([("resolution",coins),("scope",original),("deferred",toJson c.schedule.deferred),
    ("fdldf",toJson c.schedule.fdldf),("revision",.str c.schedule.revision)] ++ ·)
  let oldLimit ← p.oldTranscriptLimit.get
  let .ok t ← scripts p.scripts id original c.prepared oldLimit | return none
  unless t.old.records.isEmpty do p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes
  log.modify ([("transparent",NU8PolicyProviders.report t.observations),
    ("old",.arr (t.old.records.toArray.map oldRecord))] ++ ·)
  return some t

/-- Proof-only projection ending just before the transparent gate. -/
noncomputable def CollectorPath.scripts (path : CollectorPath p) : IO (Option (CollectorEngine × NU8Transparent.Collected)) := do
  let engine ← path.select
  let reply ← scriptPrefix p path.session path.log path.candidate engine.scripts
  return reply.map fun t => (engine,t)

private theorem bind_ok {x : IO α} {f : α → IO β} {s a w}
    (ran : x s = .ok a w) : (x >>= f) s = f a w := by
  change EST.bind x f s = _
  simp only [EST.bind,ran]

private theorem actual_transparent {p : Providers} {engine : Engines} {session log candidate}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {s t result}
    (ran : withTransparent engine p session log candidate next s = .ok result t) :
    (∃ (f : Failure), (∀ reason, f ≠ .rejected reason) ∧ result = .error f) ∨
    ∃ collected entered, ScriptsObserved engine.scripts p session candidate collected ∧
      scriptPrefix p session log candidate engine.scripts s = .ok (some collected) entered ∧
      match (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
        collected.answers collected.old).mapError transparentError with
      | .error f => result = .error f
      | .ok _ => next collected entered = .ok result t := by
  unfold withTransparent at ran
  dsimp only at ran
  cases coins : TypedCoinReport.report s!"{session}:{candidate.original.input.job}"
      candidate.prepared.request.parent candidate.prepared.proposal with
  | error e => simp only [coins] at ran; exact .inl ⟨_,by simp,(EST.Out.ok.inj ran).1.symm⟩
  | ok rows =>
    simp only [coins] at ran
    obtain ⟨⟨⟩,_,logged,ran⟩ := returned_bind ran
    obtain ⟨_,_,cap,ran⟩ := returned_bind ran
    obtain ⟨scripts,_,exchanged,ran⟩ := returned_bind ran
    cases scripts with
    | error e =>
      cases e
      case' oldResource => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals exact Or.inl ⟨_,by simp,(EST.Out.ok.inj ran).1.symm⟩
    | ok scripts =>
      by_cases empty : scripts.old.records.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' neg => obtain ⟨⟨⟩,_,reset,ran⟩ := returned_bind ran
      all_goals
        replace ran := NU8RedJubjub.skipPure ran
        obtain ⟨⟨⟩,entered,reported,ran⟩ := returned_bind ran
        refine .inr ⟨scripts,entered,⟨_,_,_,exchanged⟩,?_,?_⟩
        · unfold scriptPrefix
          simp only [coins, bind_ok logged, bind_ok cap, bind_ok exchanged, empty, Bool.false_eq_true, ↓reduceIte]
          first | exact bind_ok reported | rw [bind_ok reset, bind_ok reported]; rfl
        · split <;> rename_i eq <;> simp only [eq] at ran
          · exact (EST.Out.ok.inj ran).1.symm
          · exact ran

/-- The reply and post-script world are produced by the selected route from
collector entry, including the actual script limit read and reset. -/
structure ScriptsAt (p : Providers) (session : Nat) (candidate : Economics.Candidate)
    (run : IO α) (start : World) where private mk ::
  reply : NU8Transparent.Collected
  path : CollectorPath p
  origin : HEq path.run run
  identity : path.session = session ∧ path.candidate = candidate
  engine : CollectorEngine
  done : World
  reached : path.scripts start = .ok (some (engine,reply)) done
  observed : ScriptsObserved engine.scripts p session candidate reply

theorem ScriptsAt.unique {p session candidate run start}
    (a b : @ScriptsAt α p session candidate run start) (path : a.path = b.path) : a = b := by
  cases a
  rename_i replyA pathA _ _ engineA doneA reachedA _
  cases b
  rename_i replyB pathB _ _ engineB doneB reachedB _
  change pathA = pathB at path
  subst pathB
  have eq := EST.Out.ok.inj (reachedA.symm.trans reachedB)
  obtain ⟨engine,reply⟩ := Prod.mk.inj (Option.some.inj eq.1)
  have := eq.2
  subst engineB replyB doneB
  rfl

def scriptGate (p : Providers) (candidate : Economics.Candidate) (scripts : NU8Transparent.Collected) :=
  (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
    scripts.answers scripts.old).mapError transparentError

def BatchCollector.full {p h} (config : BatchCollector p h) : NU8BatchWire.ExtraCheck :=
  batchFullCheck p config.observe

def BatchCollector.residual {p h} (config : BatchCollector p h) : NU8BatchWire.ExtraCheck :=
  batchResidualCheck config.observe

def BatchCollector.saplingGate {p h} (config : BatchCollector p h) (plan : Parallel.Plan) :
    Option NU8LocalSapling.Gate :=
  p.localSapling.map fun keys => NU8LocalSapling.check keys plan.owner.session plan.mixed config.localTrace

theorem BatchCollector.saplingGate_none {p h} (config : BatchCollector p h) (plan : Parallel.Plan)
    (nativeSapling : p.localSapling = none) : config.saplingGate plan = none := by
  simp only [BatchCollector.saplingGate,nativeSapling,Option.map_none]

noncomputable def shieldedPrefix (p : Providers) (empty : Bool) :
    IO (NU8MixedShieldedWire.Limits × IO.Ref (List Json)) := do
  let trace ← IO.mkRef []
  let limits ← p.shieldedLimits.get
  unless empty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits
  return (limits,trace)

noncomputable def batchPrefix {p h} (config : BatchCollector p h) (plan : Parallel.Plan) :
    IO (NU8BatchOwner.Token plan × NU8MixedShieldedWire.Limits × IO.Ref (List Json)) := do
  let (limits,trace) ← shieldedPrefix p plan.shielded.isEmpty
  let live ← NU8BatchOwner.begin h plan
  config.lifetime.set (some ⟨NU8BatchOwner.claim h live,NU8BatchOwner.retire h live⟩)
  return (live,limits,trace)

private def logShielded (log : Log) (rows : List Json) : IO Unit :=
  log.modify (("shielded",toJson rows) :: ·)

noncomputable def batchWireLog (log : Log) (trace : IO.Ref (List Json)) (result : Except Failure α) : IO Unit := do
  let rows ← trace.get
  match result with
  | .error _ => unless rows.isEmpty do logShielded log rows
  | .ok _ => logShielded log rows

noncomputable def nativeWireLog (log : Log) (trace : IO.Ref (List Json)) : IO Unit := do
  let rows ← trace.get
  unless rows.isEmpty do logShielded log rows

/-- The wire follows the actual successful script gate, allocation, limit
read/reset, `begin`, and installation of that token's lifetime hooks. -/
structure ActiveBatch {p : Providers} {h : NU8BatchOwner.Handle} (config : BatchCollector p h)
    (plan : Parallel.Plan) (start : World) where private mk ::
  scripts : ScriptsAt p plan.owner.session plan.owner.candidate (config.run plan) start
  scriptPath : scripts.path = .batch config plan
  checked : Policy.PolicyChecked
  transparent : scriptGate p plan.owner.candidate scripts.reply = .ok checked
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  wireAt : World
  installed : batchPrefix config plan scripts.done = .ok (live,limits,trace) wireAt
  wireDone : World
  wireResult : Except Failure (List (Batch.Reply plan))
  wire : NU8BatchWire.run h live limits p.shielded trace config.full config.residual
    (config.saplingGate plan) wireAt = .ok wireResult wireDone
  logDone : World
  logged : batchWireLog config.log trace wireResult wireDone = .ok () logDone

theorem ActiveBatch.unique {p h} {config : BatchCollector p h} {plan start}
    (a b : ActiveBatch config plan start) : a = b := by
  cases a
  rename_i sa pa ca ga tokA limA trA atA preA doneA outA wireA logA loggedA
  cases b
  rename_i sb pb cb gb tokB limB trB atB preB doneB outB wireB logB loggedB
  have := sa.unique sb (pa.trans pb.symm)
  subst sb
  have := Except.ok.inj (ga.symm.trans gb)
  subst cb
  obtain ⟨values,world⟩ := EST.Out.ok.inj (preA.symm.trans preB)
  obtain ⟨live,rest⟩ := Prod.mk.inj values
  obtain ⟨limits,trace⟩ := Prod.mk.inj rest
  subst tokB limB trB atB
  obtain ⟨answer,done⟩ := EST.Out.ok.inj (wireA.symm.trans wireB)
  subst outB doneB
  have := (EST.Out.ok.inj (loggedA.symm.trans loggedB)).2
  subst logB
  rfl

/-- The selected native shielded engine, before the authorization guard and
recovery. In particular a returned guard rejection does not erase its input. -/
structure NativeShielded (p : Providers) (session : Nat) (log : Log) (candidate : Economics.Candidate)
    (plan : MixedShielded.Plan) (start : World) where private mk ::
  scripts : ScriptsAt p session candidate (ordinary p session log candidate plan) start
  scriptPath : scripts.path = .native session log candidate plan
  checked : Policy.PolicyChecked
  transparent : scriptGate p candidate scripts.reply = .ok checked
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  entered : World
  prepared : shieldedPrefix p (MixedShielded.jobs plan).isEmpty scripts.done = .ok (limits,trace) entered
  exited : World
  answer : Except String (List MixedShielded.Evidence × List Json)
  wire : NU8MixedShieldedWire.runWithTrace limits p.shielded plan trace entered = .ok answer exited
  logDone : World
  logged : nativeWireLog log trace exited = .ok () logDone

@[expose] def nativeWireFailure : String → Failure := NU8LocalSapling.wireFailure

def nativeGuard (p : Providers) (plan : MixedShielded.Plan) (es : List MixedShielded.Evidence) :=
  (shieldedCheck p plan es).result

theorem NativeShielded.unique {p session log candidate plan start}
    (a b : NativeShielded p session log candidate plan start) : a = b := by
  cases a
  rename_i sa pa ca ga limA trA atA preA doneA outA wireA logA loggedA
  cases b
  rename_i sb pb cb gb limB trB atB preB doneB outB wireB logB loggedB
  have := sa.unique sb (pa.trans pb.symm)
  subst sb
  have := Except.ok.inj (ga.symm.trans gb)
  subst cb
  obtain ⟨values,world⟩ := EST.Out.ok.inj (preA.symm.trans preB)
  obtain ⟨limits,trace⟩ := Prod.mk.inj values
  subst limB trB atB
  obtain ⟨answer,done⟩ := EST.Out.ok.inj (wireA.symm.trans wireB)
  subst outB doneB
  have := (EST.Out.ok.inj (loggedA.symm.trans loggedB)).2
  subst logB
  rfl

noncomputable def nativeRecoveryPrefix (p : Providers) (log : Log) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) (rows : List Json) : IO (Option (IO.Ref (List Json))) := do
  if rows.isEmpty then logShielded log rows
  let .ok () ← checkBeforeRecovery p log plan es | return none
  let trace ← IO.mkRef []
  return some trace

/-- Only the concrete success branches can enter recovery. The relation
keeps the selected engine and actual pre-recovery world. -/
inductive RecoveryEntry {p : Providers} :
    CollectorPath p → World → CollectorEngine → IO.Ref (List Json) → World → Prop
  | batch {trace : IO.Ref (List Json)} (active : ActiveBatch config plan start) (ok : active.wireResult = .ok rows)
      (allocated : (IO.mkRef ([] : List Json) : IO _) active.logDone = .ok trace entered) :
      RecoveryEntry (.batch config plan) start active.scripts.engine trace entered
  | native {log : Log} {trace : IO.Ref (List Json)}
      (active : NativeShielded p session log candidate plan start) (ok : active.answer = .ok (es,rows))
      (ready : nativeRecoveryPrefix p log plan es rows active.logDone = .ok (some trace) entered) :
      RecoveryEntry (.native session log candidate plan) start .serial trace entered

private theorem RecoveryEntry.unique {p} {path : CollectorPath p} {start engine engine' trace trace' entered entered'}
    (a : RecoveryEntry path start engine trace entered)
    (b : RecoveryEntry path start engine' trace' entered') :
    engine = engine' ∧ trace = trace' ∧ entered = entered' := by
  cases a with
  | batch left leftOk leftAlloc =>
    cases b with
    | batch right _ rightAlloc =>
      rw [left.unique right] at leftAlloc ⊢
      exact ⟨rfl, EST.Out.ok.inj (leftAlloc.symm.trans rightAlloc)⟩
  | native left leftOk leftReady =>
    cases b with
    | native right rightOk rightReady =>
      rw [left.unique right] at leftOk leftReady
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (leftOk.symm.trans rightOk))
      have eq := EST.Out.ok.inj (leftReady.symm.trans rightReady)
      exact ⟨rfl, Option.some.inj eq.1, eq.2⟩

noncomputable def logRecovery (log : Log) (trace : IO.Ref (List Json)) : IO Unit := do
  log.modify (("recovery",toJson (← trace.get)) :: ·)

/-- A selected recovery exchange, from the concrete wire and post-wire
gates of this route through its own allocation, exchange, and logging. -/
structure RecoveryAt (p : Providers) (job : Economics.RecoveryJob) (run : IO α) (start : World) where private mk ::
  trace : IO.Ref (List Json)
  entered : World
  exited : World
  answer : Except Failure Economics.Replies
  path : CollectorPath p
  origin : HEq path.run run
  sameJob : path.candidate.job = job
  engine : CollectorEngine
  reached : RecoveryEntry path start engine trace entered
  exchange : engine.recovery p.recoveryMode p.shielded job trace entered = .ok answer exited
  done : World
  logged : logRecovery path.log trace exited = .ok () done

theorem RecoveryAt.unique {p job run start}
    (a b : @RecoveryAt α p job run start) (path : a.path = b.path) : a = b := by
  cases a
  rename_i trA atA outA ansA pathA runA jobA engA preA ioA doneA logA
  cases b
  rename_i trB atB outB ansB pathB runB jobB engB preB ioB doneB logB
  change pathA = pathB at path
  subst pathB
  obtain ⟨engine,trace,entry⟩ := preA.unique preB
  subst engB trB atB
  obtain ⟨answer,exit⟩ := EST.Out.ok.inj (ioA.symm.trans ioB)
  subst ansB outB
  have := (EST.Out.ok.inj (logA.symm.trans logB)).2
  subst doneB
  rfl

inductive RecoveryTail (p : Providers) (job : Economics.RecoveryJob) (run : IO α) (start : World)
    (finish : Except Failure Economics.Replies → α) : α → Prop
  | returned (recovery : RecoveryAt p job run start) : RecoveryTail p job run start finish (finish recovery.answer)

private def scriptsAt {p} (path : CollectorPath p) {s engine entered reply done}
    (select : path.select s = .ok engine entered)
    (observed : ScriptsObserved engine.scripts p path.session path.candidate reply)
    (ran : scriptPrefix p path.session path.log path.candidate engine.scripts entered = .ok (some reply) done) :
    ScriptsAt p path.session path.candidate path.run s :=
  ⟨reply,path,HEq.rfl,⟨rfl,rfl⟩,engine,done,by
    unfold CollectorPath.scripts
    rw [bind_ok select,bind_ok ran]
    rfl,observed⟩

set_option maxHeartbeats 800000 in
theorem batch_reached_selected {p : Providers} {h : NU8BatchOwner.Handle} {c : BatchCollector p h} {plan s t result}
    (ran : c.run plan s = .ok result t) :
    (∃ f, (∀ reason, f ≠ .rejected reason) ∧ result = .error f) ∨
    (∃ (stage : ScriptsAt p plan.owner.session plan.owner.candidate (c.run plan) s) (f : Failure),
      scriptGate p plan.owner.candidate stage.reply = .error f ∧ result = .error f) ∨
    ∃ active : ActiveBatch c plan s,
      match active.wireResult with
      | .error f => result = .error f
      | .ok rows => RecoveryTail p plan.owner.candidate.job (c.run plan) s
          (·.map fun replies => ⟨active.scripts.reply.answers,active.scripts.reply.old,rows,replies⟩) result := by
  cases mode : p.workers
  case' none =>
    simp only [BatchCollector.run,collectBatch,collectBatchWithAction,mode] at ran
    have chosen : (CollectorPath.batch c plan).select s = .ok .serial s := by
      simp only [CollectorPath.select,mode]; rfl
  case' some workers =>
    simp only [BatchCollector.run,collectBatch,collectBatchWithAction,mode] at ran
    obtain ⟨pool,poolAt,created,ran⟩ := returned_bind ran
    obtain ⟨_,ran⟩ := NU8BatchPublication.finally_at ran
    have chosen : (CollectorPath.batch c plan).select s = .ok (.parallel pool) poolAt := by
      simp only [CollectorPath.select,mode]
      change EST.bind (NU8ParallelPool.create plan) (fun pool => pure (CollectorEngine.parallel pool)) s = _
      simp only [EST.bind,created]
      rfl
  all_goals
    rcases actual_transparent ran with ⟨f,no,ret⟩ | ⟨scripts,atScripts,observed,scripted,ran⟩
    · exact .inl ⟨f,no,ret⟩
    let stage := scriptsAt (.batch c plan) chosen observed scripted
    change (match scriptGate p plan.owner.candidate scripts with
      | .error f => result = .error f
      | .ok _ => _) at ran
    cases gate : scriptGate p plan.owner.candidate scripts with
    | error f =>
      rw [gate] at ran
      exact .inr (.inl ⟨stage,f,gate,ran⟩)
    | ok checked =>
      rw [gate] at ran
      apply Or.inr ∘ Or.inr
      obtain ⟨trace,_,allocated,ran⟩ := returned_bind ran
      obtain ⟨limits,limitAt,limit,ran⟩ := returned_bind ran
      by_cases empty : plan.shielded.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' pos => let ownerAt := limitAt
      case' neg => obtain ⟨⟨⟩,ownerAt,reset,ran⟩ := returned_bind ran
      all_goals
        obtain ⟨live,_,began,ran⟩ := returned_bind ran
        obtain ⟨⟨⟩,wireAt,installed,ran⟩ := returned_bind ran
        have pre : shieldedPrefix p plan.shielded.isEmpty atScripts = .ok (limits,trace) ownerAt := by
          simp only [shieldedPrefix,bind_ok allocated,bind_ok limit,empty,Bool.false_eq_true,↓reduceIte]
          first | rfl | rw [bind_ok reset]; rfl
        have setup : batchPrefix c plan stage.done = .ok (live,limits,trace) wireAt := by
          change batchPrefix c plan atScripts = _
          unfold batchPrefix
          rw [bind_ok pre]
          dsimp only
          rw [bind_ok began,bind_ok installed]
          rfl
        obtain ⟨wireResult,wireDone,wire,ran⟩ := returned_bind ran
        obtain ⟨rows,rowsAt,read,ran⟩ := returned_bind ran
        cases wireResult with
        | error f =>
          by_cases emptyRows : rows.isEmpty = true <;> simp only [emptyRows,↓reduceIte] at ran
          case' pos => let loggedAt := rowsAt
          case' neg => obtain ⟨⟨⟩,loggedAt,written,ran⟩ := returned_bind ran
          all_goals
            refine ⟨⟨stage,rfl,checked,gate,live,limits,trace,wireAt,setup,wireDone,.error f,wire,loggedAt,?_⟩,?_⟩
            · simp only [batchWireLog,logShielded,bind_ok read,emptyRows,Bool.false_eq_true,↓reduceIte]
              first | rfl | exact written
            · exact (EST.Out.ok.inj ran).1.symm
        | ok rs =>
          obtain ⟨⟨⟩,loggedAt,written,ran⟩ := returned_bind ran
          replace ran := NU8RedJubjub.skipPure ran
          let active : ActiveBatch c plan s :=
            ⟨stage,rfl,checked,gate,live,limits,trace,wireAt,setup,wireDone,.ok rs,wire,loggedAt,by
              simp only [batchWireLog,logShielded,bind_ok read]
              exact written⟩
          refine ⟨active,?_⟩
          obtain ⟨rec,entered,allocated,ran⟩ := returned_bind ran
          obtain ⟨observed,exited,recovered,ran⟩ := returned_bind ran
          obtain ⟨exchanges,_,read,ran⟩ := returned_bind ran
          obtain ⟨⟨⟩,done,written,ran⟩ := returned_bind ran
          exact (EST.Out.ok.inj ran).1 ▸ RecoveryTail.returned
            ⟨rec,entered,exited,observed,.batch c plan,HEq.rfl,rfl,stage.engine,.batch active rfl allocated,recovered,done,by
              simp only [logRecovery,CollectorPath.log,bind_ok read]
              exact written⟩

theorem batch_reached {p : Providers} {h : NU8BatchOwner.Handle} {c : BatchCollector p h} {plan s t result}
    (serial : p.workers = none) (ran : c.run plan s = .ok result t) :
    (∃ f, (∀ reason, f ≠ .rejected reason) ∧ result = .error f) ∨
    (∃ (stage : ScriptsAt p plan.owner.session plan.owner.candidate (c.run plan) s) (f : Failure),
      scriptGate p plan.owner.candidate stage.reply = .error f ∧ result = .error f) ∨
    ∃ active : ActiveBatch c plan s,
      match active.wireResult with
      | .error f => result = .error f
      | .ok rows => RecoveryTail p plan.owner.candidate.job (c.run plan) s
          (·.map fun replies => ⟨active.scripts.reply.answers,active.scripts.reply.old,rows,replies⟩) result := by
  clear serial
  exact batch_reached_selected ran

private theorem guard_value {p log plan es s t outcome}
    (ran : checkBeforeRecovery p log plan es s = .ok outcome t) : outcome = nativeGuard p plan es := by
  unfold checkBeforeRecovery at ran
  split at ran
  · obtain ⟨_,_,_,ran⟩ := returned_bind ran
    exact (EST.Out.ok.inj ran).1.symm
  · exact (EST.Out.ok.inj ran).1.symm

set_option maxHeartbeats 800000 in
theorem ordinary_reached {p : Providers} {session log candidate plan s t result}
    (ran : ordinary p session log candidate plan s = .ok result t) :
    (∃ f, (∀ reason, f ≠ .rejected reason) ∧ result = .error f) ∨
    (∃ (stage : ScriptsAt p session candidate (ordinary p session log candidate plan) s) (f : Failure),
      scriptGate p candidate stage.reply = .error f ∧ result = .error f) ∨
    ∃ active : NativeShielded p session log candidate plan s,
      match active.answer with
      | .error e => result = .error (nativeWireFailure e)
      | .ok (es, _) => match nativeGuard p plan es with
        | .error f => result = .error f
        | .ok () => RecoveryTail p candidate.job (ordinary p session log candidate plan) s
            (·.map fun replies => ⟨active.scripts.reply.answers,active.scripts.reply.old,es,replies⟩) result := by
  unfold ordinary NU8Acceptance.collect collectWith collectWithGate at ran
  rcases actual_transparent ran with ⟨f,no,ret⟩ | ⟨scripts,atScripts,observed,scripted,ran⟩
  · exact .inl ⟨f,no,ret⟩
  let stage := scriptsAt (.native session log candidate plan) (engine := .serial) rfl observed scripted
  cases gate : scriptGate p candidate scripts with
  | error f =>
    change (match scriptGate p candidate scripts with
      | .error f => result = .error f
      | .ok _ => _) at ran
    rw [gate] at ran
    exact .inr (.inl ⟨stage,f,gate,ran⟩)
  | ok checked =>
    change (match scriptGate p candidate scripts with
      | .error f => result = .error f
      | .ok _ => _) at ran
    rw [gate] at ran
    apply Or.inr ∘ Or.inr
    obtain ⟨trace,_,allocated,ran⟩ := returned_bind ran
    obtain ⟨limits,limitAt,limit,ran⟩ := returned_bind ran
    by_cases emptyJobs : (MixedShielded.jobs plan).isEmpty = true <;> simp only [emptyJobs,↓reduceIte] at ran
    case' pos => let wireAt := limitAt
    case' neg => obtain ⟨⟨⟩,wireAt,reset,ran⟩ := returned_bind ran
    all_goals
      obtain ⟨received,exited,wire,ran⟩ := returned_bind ran
      simp only [ordinaryEngines,nativeBundles] at wire
      obtain ⟨native,exited,wire,mapped⟩ := returned_bind wire
      rw [← (EST.Out.ok.inj mapped).2] at ran
      have received_eq := (EST.Out.ok.inj mapped).1.symm
      have prepared : shieldedPrefix p (MixedShielded.jobs plan).isEmpty stage.done = .ok (limits,trace) wireAt := by
        change shieldedPrefix p (MixedShielded.jobs plan).isEmpty atScripts = _
        simp only [shieldedPrefix,bind_ok allocated,bind_ok limit,emptyJobs,Bool.false_eq_true,↓reduceIte]
        first | rfl | rw [bind_ok reset]; rfl
      obtain ⟨rows,rowsAt,read,ran⟩ := returned_bind ran
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' pos => let loggedAt := rowsAt
      case' neg => obtain ⟨⟨⟩,loggedAt,logged,ran⟩ := returned_bind ran
    all_goals
      let active : NativeShielded p session log candidate plan s :=
        ⟨stage,rfl,checked,gate,limits,trace,_,prepared,exited,native,wire,loggedAt,by
          simp only [nativeWireLog,logShielded,bind_ok read,empty,Bool.false_eq_true,↓reduceIte]
          first | rfl | exact logged⟩
      refine ⟨active,?_⟩
      cases native with
      | error f =>
        change result = .error (nativeWireFailure f)
        rw [received_eq] at ran
        exact (EST.Out.ok.inj ran).1.symm
      | ok pair =>
        obtain ⟨es,rows⟩ := pair
        rw [received_eq] at ran
        change match nativeGuard p plan es with
          | .error f => result = .error f
          | .ok () => RecoveryTail p candidate.job (ordinary p session log candidate plan) s
              (·.map fun replies => ⟨scripts.answers,scripts.old,es,replies⟩) result
        replace ran := NU8RedJubjub.skipPure ran
        by_cases emptyProtocol : rows.isEmpty = true <;> simp only [emptyProtocol,↓reduceIte] at ran
        case' pos => obtain ⟨⟨⟩,_,loggedProtocol,ran⟩ := returned_bind ran
        all_goals
          obtain ⟨guard,_,checkedGuard,ran⟩ := returned_bind ran
          rw [← guard_value checkedGuard]
          cases guard with
          | error f => exact (EST.Out.ok.inj ran).1.symm
          | ok u =>
            cases u
            obtain ⟨rec,entered,allocatedRecovery,ran⟩ := returned_bind ran
            obtain ⟨observed,exited,recovered,ran⟩ := returned_bind ran
            obtain ⟨_,_,readRecovery,ran⟩ := returned_bind ran
            obtain ⟨⟨⟩,done,loggedRecovery,ran⟩ := returned_bind ran
            have prep : nativeRecoveryPrefix p log plan es rows active.logDone = .ok (some rec) entered := by
              change nativeRecoveryPrefix p log plan es rows loggedAt = _
              simp only [nativeRecoveryPrefix,logShielded,emptyProtocol,Bool.false_eq_true,↓reduceIte]
              try rw [bind_ok loggedProtocol]
              rw [bind_ok checkedGuard]
              dsimp only
              rw [bind_ok allocatedRecovery]
              rfl
            exact (EST.Out.ok.inj ran).1 ▸ RecoveryTail.returned
              ⟨rec,entered,exited,observed,.native session log candidate plan,HEq.rfl,rfl,.serial,
                .native active rfl prep,recovered,done,by
                  simp only [CollectorPath.log,logRecovery,bind_ok readRecovery]
                  exact loggedRecovery⟩

/-- The wrapper either forwarded the native/recovery refusal unchanged,
or inspected exactly the native answers. -/
theorem local_returned {p : Providers} {session log observe candidate plan s t actual}
    (ran : localOrdinary p session log observe candidate plan s = .ok actual t) :
    ∃ next a, ordinary p session log candidate plan s = .ok a next ∧
      actual = a.bind (fun a => (RedPallas.inspect plan a.shielded).result.map (fun _ => a)) := by
  unfold localOrdinary RedPallas.collect at ran
  obtain ⟨answer,next,entered,ran⟩ := returned_bind ran
  cases answer with
  | error f => exact ⟨next,.error f,entered,(EST.Out.ok.inj ran).1.symm⟩
  | ok a =>
    obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
    exact ⟨next,.ok a,entered,(EST.Out.ok.inj ran).1.symm⟩

end Zcash.Runtime.NU8StrictCollector
