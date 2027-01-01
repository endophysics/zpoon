module

import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8StrictVerdicts
import all Zcash.Runtime.NU8StrictVerdicts
import all Zcash.Runtime.NU8BatchWireTrace
import Zcash.Primitives.EthLib.Base.Proofs.MapM
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8RedJubjub
import all Zcash.Runtime.NU8RedJubjubProofs
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Check
import all Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

public section
namespace Zcash.Runtime.NU8StrictAdapters

open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open NU8StrictCollector NU8StrictVerdicts
open NU8BatchWire (World Request OwnerCall Visit Visits RunTrace)
open NU8MixedShieldedWire (Diagnostics Limits Packet decodeEvidence)
open NU8ParallelWire (DiskPacket LazySend)
open Authorization.Shielded (Receipt)

/-- The selected ordinary worker collector, before the optional Action-only
post-collection inspection. The local signature route selects the same
ordered join whether the native exchanges were serial or pooled. -/
def baseCollect (p : Providers) (session : Nat) (log : NU8StrictCollector.Log)
    (observe : NU8RedJubjub.Observers) :=
  if p.localRedJubjub then NU8RedJubjub.configuredCollect p session log observe
  else NU8RedJubjub.ordinaryCollect p session log

def postPallas (p : Providers) : Bool :=
  p.localSapling.isNone && !p.localRedJubjub && !gateBeforeRecovery p && (p.localSinsemilla || p.redpallas.isSome)

/-- The additional observer is used only when the production worker runs
local RedPallas *after* collection. Local Sinsemilla uses the same inspector.
With non-native recovery the gate is already inside `collectWith`; local
RedJubjub uses its per-job join instead of either outer inspector. -/
def selectedCollect (p : Providers) (session : Nat) (log : NU8StrictCollector.Log)
    (observe : NU8RedJubjub.Observers) (action : List RedPallas.Observation → IO Unit) :=
  if postPallas p
  then RedPallas.collect action (baseCollect p session log observe)
  else baseCollect p session log observe

/-- Phase before entering `withTransparent`. The parallel route must read
this attempt's configured caps and create the pool for this exact plan. -/
def poolPrefix (p : Providers) (session : Nat) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) : IO (Option NU8ParallelPool.Pool) :=
  match p.workers with
  | none => pure none
  | some workers => do
    let k ← p.shieldedLimits.get
    let cap ← p.oldTranscriptLimit.get
    let limits : Parallel.Limits := {
      workers, oldTranscriptBytes := cap
      shielded := ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩ }
    return some (← NU8ParallelPool.create (Parallel.Plan.ofPrepared session (realization p) limits c plan))

def scriptEngine : Option NU8ParallelPool.Pool → NU8StrictCollector.ScriptEngine
  | none => @NU8Transparent.collect
  | some pool => NU8ParallelVM.collect pool

def recoveryEngine : Option NU8ParallelPool.Pool → NU8Recovery.Selection → String → NU8ParallelWire.RecoveryCollector
  | none => NU8Recovery.selected
  | some pool => NU8ParallelWire.recoverySelected pool

def shieldedEngine (p : Providers) (session : Nat) (observe : NU8RedJubjub.Observers)
    (pool : Option NU8ParallelPool.Pool) :
    Limits → String → MixedShielded.Plan → IO.Ref (List Json) →
      IO (Except String (List MixedShielded.Evidence × List Json)) :=
  if p.localRedJubjub then NU8RedJubjub.run session pool observe
  else match pool with
    | none => NU8MixedShieldedWire.runWithTrace
    | some pool => NU8ParallelWire.shielded pool

private def engines (p : Providers) (session : Nat) (observe : NU8RedJubjub.Observers)
    (pool : Option NU8ParallelPool.Pool) : NU8Acceptance.Engines :=
  ⟨scriptEngine pool,nativeBundles (shieldedEngine p session observe pool),recoveryEngine pool⟩

def requestId (session : Nat) (c : Economics.Candidate) : String := s!"{session}:{c.original.input.job}"

def scriptRequest (session : Nat) (c : Economics.Candidate) : Json :=
  Json.mkObj [("session",toJson session),("generation",toJson c.original.input.job),
    ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]

def exchangeScope (log : NU8StrictCollector.Log) (session : Nat) (c : Economics.Candidate)
    (coins : Report.Document) : IO Unit :=
  logScope log (scriptRequest session c) c coins

def logScripts (log : NU8StrictCollector.Log) (t : NU8Transparent.Collected) : IO Unit :=
  logTransparent log t

def resetScripts (p : Providers) (scripts : NU8Transparent.Collected) : IO Unit :=
  unless scripts.old.records.isEmpty do p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes

def resetShielded (p : Providers) (plan : MixedShielded.Plan) : IO Unit :=
  unless (MixedShielded.jobs plan).isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits

/-- The ordinary transparent exchange is reached through the actual pool
selection and request logging from this invocation's entry world. -/
structure OrdinaryScripts (p : Providers) (session : Nat) (log : NU8StrictCollector.Log) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) (start : World) where private mk ::
  pool : Option NU8ParallelPool.Pool
  bodyAt : World
  poolOpened : poolPrefix p session c plan start = .ok pool bodyAt
  coins : Report.Document
  scopeReady : TypedCoinReport.reportDocument (requestId session c) c.prepared.request.parent c.prepared.proposal =
    .ok coins
  scopeWorld : World
  scopeLogged : exchangeScope log session c coins bodyAt = .ok () scopeWorld
  cap : Nat
  entered : World
  limitRead : (p.oldTranscriptLimit.get : IO Nat) scopeWorld = .ok cap entered
  reply : NU8Transparent.Collected
  exited : World
  returned : scriptEngine pool p.scripts (requestId session c) (scriptRequest session c) c.prepared cap entered =
    .ok (.ok reply) exited

/-- Exact ordinary shielded entry, including consumption of the per-call
limits. `exchange` is the concrete serial wire, bounded wave, or local join. -/
structure OrdinaryShielded (p : Providers) (session : Nat) (log : NU8StrictCollector.Log)
    (observe : NU8RedJubjub.Observers) (c : Economics.Candidate) (plan : MixedShielded.Plan) (start : World)
    where private mk ::
  scripts : OrdinaryScripts p session log c plan start
  resetAt : World
  reset : resetScripts p scripts.reply scripts.exited = .ok () resetAt
  loggedAt : World
  logged : logScripts log scripts.reply resetAt = .ok () loggedAt
  checked : Policy.PolicyChecked
  transparent : scriptGate p c scripts.reply = .ok checked
  trace : IO.Ref (List Json)
  allocated : World
  allocation : (IO.mkRef ([] : List Json) : IO _) loggedAt = .ok trace allocated
  limits : Limits
  readAt : World
  limitRead : (p.shieldedLimits.get : IO Limits) allocated = .ok limits readAt
  entered : World
  limitReset : resetShielded p plan readAt = .ok () entered
  answer : Except String (List MixedShielded.Evidence × List Json)
  exited : World
  exchange : shieldedEngine p session observe scripts.pool limits p.shielded plan trace entered = .ok answer exited

def logShielded (log : NU8StrictCollector.Log) (trace : IO.Ref (List Json)) (rows : List Json) : IO Unit := do
  let rs ← trace.get
  unless rs.isEmpty do log.modify (("shielded",toJson rs) :: ·)
  if rows.isEmpty then log.modify (("shielded",toJson rows) :: ·)

def recoveryGuard (p : Providers) (log : NU8StrictCollector.Log) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) : IO (Except Failure Unit) := checkBeforeRecovery p log plan es

/-- The actually reached recovery invocation, not the result of substituting
another provider after the shielded gate. -/
structure OrdinaryRecovery {p session log observe c plan start}
    (shielded : OrdinaryShielded p session log observe c plan start) where private mk ::
  es : List MixedShielded.Evidence
  rows : List Json
  received : shielded.answer = .ok (es,rows)
  loggedAt : World
  logged : logShielded log shielded.trace rows shielded.exited = .ok () loggedAt
  guardedAt : World
  guard : recoveryGuard p log plan es loggedAt = .ok (.ok ()) guardedAt
  trace : IO.Ref (List Json)
  entered : World
  allocation : (IO.mkRef ([] : List Json) : IO _) guardedAt = .ok trace entered
  answer : Except Failure Economics.Replies
  exited : World
  exchange : recoveryEngine shielded.scripts.pool p.recoveryMode p.shielded c.job trace entered = .ok answer exited

private theorem return_bind {x : IO α} {k : α → IO β} {s u a w out}
    (head : x s = .ok a w) (tail : k a w = .ok out u) : (x >>= k) s = .ok out u := by
  change EST.bind x k s = _
  simp only [EST.bind,head,tail]

private theorem skipPure {x : α} {f : α → IO β} {s value t}
    (step : (pure x >>= f) s = .ok value t) : f x s = .ok value t := step

private theorem base_reached {p session log observe c plan s t out}
    (ran : baseCollect p session log observe c plan s = .ok out t) :
    ∃ (pool : Option NU8ParallelPool.Pool) (body done : World),
      poolPrefix p session c plan s = .ok pool body ∧
      collectWith (engines p session observe pool) p session log c plan body = .ok out done := by
  cases workers : p.workers with
  | none =>
    refine ⟨none,s,t,by simp only [poolPrefix,workers]; rfl,?_⟩
    cases localMode : p.localRedJubjub <;>
      simpa only [baseCollect,NU8RedJubjub.configuredCollect,NU8RedJubjub.ordinaryCollect,
        workers,localMode,Bool.false_eq_true,↓reduceIte,NU8Acceptance.collect,ordinaryEngines,
        collectComparison,engines,scriptEngine,shieldedEngine,recoveryEngine] using ran
  | some width =>
    have scheduled : NU8Acceptance.schedule p session width log c plan
        (if p.localRedJubjub then some observe else none) none s = .ok out t := by
      cases localMode : p.localRedJubjub <;>
        simpa only [baseCollect,NU8RedJubjub.configuredCollect,NU8RedJubjub.ordinaryCollect,
          workers,localMode,Bool.false_eq_true,↓reduceIte] using ran
    unfold NU8Acceptance.schedule at scheduled
    obtain ⟨k,u,read,scheduled⟩ := returned_bind scheduled
    obtain ⟨cap,v,readCap,scheduled⟩ := returned_bind scheduled
    obtain ⟨pool,body,created,scheduled⟩ := returned_bind scheduled
    obtain ⟨done,ran,_⟩ := NU8RedJubjub.after_cleanup scheduled
    refine ⟨some pool,body,done,?_,?_⟩
    · simp only [poolPrefix,workers]
      exact return_bind read (return_bind readCap (return_bind created rfl))
    · cases h : p.localRedJubjub <;>
        simpa only [engines,scriptEngine,recoveryEngine,shieldedEngine,h,Bool.false_eq_true,↓reduceIte] using ran

private inductive OrdinaryResult {p session log observe c plan s}
    (active : OrdinaryShielded p session log observe c plan s) : Except Failure Answers → Prop
  | shieldedError (failed : active.answer = .error e) : OrdinaryResult active (.error (nativeWireFailure e))
  | guardError (received : active.answer = .ok (es,rows)) (guard : nativeGuard p plan es = .error f) :
      OrdinaryResult active (.error f)
  | recovered (rec : OrdinaryRecovery active) : OrdinaryResult active
      (rec.answer.map fun r => ⟨active.scripts.reply.answers,active.scripts.reply.old,rec.es,r⟩)

set_option maxHeartbeats 1000000 in
private theorem ordinary_reached {p session log observe c plan s t out}
    (ran : baseCollect p session log observe c plan s = .ok out t) :
    (∃ f, Refusal f ∧ out = .error f) ∨
    (∃ (stage : OrdinaryScripts p session log c plan s) (f : Failure), scriptGate p c stage.reply = .error f ∧ out = .error f) ∨
    ∃ active : OrdinaryShielded p session log observe c plan s, OrdinaryResult active out := by
  obtain ⟨pool,body,done,opened,ran⟩ := base_reached ran
  unfold collectWith collectWithGate withTransparent at ran
  dsimp only at ran
  cases scopeWorld : TypedCoinReport.reportDocument (requestId session c) c.prepared.request.parent c.prepared.proposal with
  | error e =>
    simp only [requestId] at scopeWorld
    simp only [scopeWorld] at ran
    exact .inl ⟨_,by simp [Refusal],(EST.Out.ok.inj ran).1.symm⟩
  | ok coins =>
    have scopeReady := scopeWorld
    simp only [requestId] at scopeWorld
    simp only [scopeWorld] at ran
    obtain ⟨⟨⟩,scopeAt,scopeLogged,ran⟩ := returned_bind ran
    obtain ⟨cap,entered,limitRead,ran⟩ := returned_bind ran
    obtain ⟨answers,exited,returned,ran⟩ := returned_bind ran
    cases answers with
    | error e =>
      cases e
      case' oldResource => obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      all_goals exact .inl ⟨_,by simp [Refusal],(EST.Out.ok.inj ran).1.symm⟩
    | ok scripts =>
      let stage : OrdinaryScripts p session log c plan s :=
        ⟨pool,body,opened,coins,scopeReady,scopeAt,scopeLogged,cap,entered,limitRead,scripts,exited,returned⟩
      by_cases empty : scripts.old.records.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' pos =>
        have reset : resetScripts p scripts exited = .ok () exited := by
          simp only [resetScripts,empty,↓reduceIte]; rfl
      case' neg =>
        obtain ⟨⟨⟩,resetAt,ranReset,ran⟩ := returned_bind ran
        have reset : resetScripts p scripts exited = .ok () resetAt := by
          simpa only [resetScripts,empty,Bool.false_eq_true,↓reduceIte] using ranReset
      all_goals
        replace ran := skipPure ran
        obtain ⟨⟨⟩,loggedAt,logged,ran⟩ := returned_bind ran
        generalize gate : (Transparent.checkLocal p.scripts.legacy.script c.prepared p.scripts.pq.identity
          scripts.answers scripts.old).mapError transparentError = paid at ran
        cases paid
        case' error f => exact .inr (.inl ⟨stage,f,gate,(EST.Out.ok.inj ran).1.symm⟩)
        rename_i charged
        obtain ⟨trace,allocated,allocation,ran⟩ := returned_bind ran
        obtain ⟨limits,readAt,limitRead,ran⟩ := returned_bind ran
        by_cases emptyJobs : (MixedShielded.jobs plan).isEmpty = true <;> simp only [emptyJobs,↓reduceIte] at ran
        case' pos =>
          have limitReset : resetShielded p plan readAt = .ok () readAt := by
            simp only [resetShielded,emptyJobs,↓reduceIte]; rfl
        case' neg =>
          obtain ⟨⟨⟩,wireAt,resetLimit,ran⟩ := returned_bind ran
          have limitReset : resetShielded p plan readAt = .ok () wireAt := by
            simpa only [resetShielded,emptyJobs,Bool.false_eq_true,↓reduceIte] using resetLimit
        all_goals
          obtain ⟨answer,wireDone,exchanged,ran⟩ := returned_bind ran
          simp only [engines,nativeBundles] at exchanged
          obtain ⟨native,wireDone,exchanged,mapped⟩ := returned_bind exchanged
          rw [← (EST.Out.ok.inj mapped).2] at ran
          have mappedValue := (EST.Out.ok.inj mapped).1.symm
          let active : OrdinaryShielded p session log observe c plan s :=
            ⟨stage,_,reset,loggedAt,logged,charged,gate,trace,allocated,allocation,
              limits,readAt,limitRead,_,limitReset,native,wireDone,exchanged⟩
          refine .inr (.inr ⟨active,?_⟩)
          obtain ⟨diagnostics,readRows,gotRows,ran⟩ := returned_bind ran
          by_cases emptyRows : diagnostics.isEmpty = true <;> simp only [emptyRows,↓reduceIte] at ran
          case' neg => obtain ⟨⟨⟩,_,logRows,ran⟩ := returned_bind ran
        all_goals
          cases native with
          | error f =>
            have failed : active.answer = .error f := rfl
            rw [mappedValue] at ran
            have eq : out = .error (nativeWireFailure f) := (EST.Out.ok.inj ran).1.symm
            exact eq.symm ▸ OrdinaryResult.shieldedError failed
          | ok pair =>
            obtain ⟨es,rows⟩ := pair
            rw [mappedValue] at ran
            replace ran := skipPure ran
            by_cases emptyResult : rows.isEmpty = true <;> simp only [emptyResult,↓reduceIte] at ran
            case' pos => obtain ⟨⟨⟩,_,loggedResult,ran⟩ := returned_bind ran
            all_goals
              obtain ⟨guard,guardedAt,guarded,ran⟩ := returned_bind ran
              cases guard with
              | error f =>
                exact (EST.Out.ok.inj ran).1 ▸ OrdinaryResult.guardError rfl (guard_value guarded).symm
              | ok u =>
                cases u
                obtain ⟨rec,entered,allocated,ran⟩ := returned_bind ran
                obtain ⟨result,exited,exchanged,ran⟩ := returned_bind ran
                obtain ⟨_,_,_,ran⟩ := returned_bind ran
                obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
                let reached : OrdinaryRecovery active :=
                  ⟨es,rows,rfl,_,by
                    simp only [logShielded]
                    apply return_bind gotRows
                    simp only [emptyRows,emptyResult,Bool.false_eq_true,↓reduceIte]
                    first
                    | exact rfl
                    | exact loggedResult
                    | exact return_bind logRows rfl
                    | exact return_bind logRows loggedResult,
                   guardedAt,guarded,rec,entered,allocated,result,exited,exchanged⟩
                exact (EST.Out.ok.inj ran).1 ▸ OrdinaryResult.recovered reached

def localFetch := @NU8RedJubjub.fetch

def localDebit := @NU8RedJubjub.debit

def localFrame := @NU8RedJubjub.frame

/-- A packet position reached by the real local join. Earlier positions
must have passed their cumulative byte debit, frame and signature checks. -/
inductive LocalSite (limits : Limits) (native : String) (observe : NU8RedJubjub.Observers) :
    Nat → Nat → Diagnostics → Option (List DiskPacket) → List LazySend → World → Nat → Json → Prop
  | here (fetch : localFetch limits native (emit ()) parallel s = .ok (some (raw,rest)) u)
      (debit : localDebit limits used raw = some bytes)
      (frame : (NU8MixedShieldedWire.frames [emit ()] raw).result = .ok [packet]) :
      LocalSite limits native observe i used rows parallel ((j,emit)::jobs) s 0 packet
  | later (fetch : localFetch limits native (emit ()) parallel s = .ok (some (raw,rest)) u)
      (debit : localDebit limits used raw = some bytes)
      (frame : localFrame (emit ()) raw rows = (cells,.ok e))
      (checked : NU8RedJubjub.check observe i j e u = .ok (.ok ()) v)
      (suffix : LocalSite limits native observe (i+1) bytes cells rest jobs v k packet) :
      LocalSite limits native observe i used rows parallel ((j,emit)::jobs) s (k+1) packet

def localEncode (session : Nat) (plan : MixedShielded.Plan) (limits : Limits) :=
  (MixedShielded.jobs plan).zipIdx.mapM (NU8RedJubjub.sendJob session plan limits)

/-- The only parallel prefix before joined packet interpretation. The pool
is the one selected by the collector, not one with a matching report. -/
def shieldedWave (dir : System.FilePath) (pool : NU8ParallelPool.Pool) (limits : Limits)
    (native : String) (jobs : List LazySend) := do
  pool.mark "shielded-encoded"
  let out ← NU8ParallelWire.dispatch dir pool limits native jobs
  pool.mark "shielded-joined"
  return out

/-- The selected bulk collector marks the transparent barrier before
encoding; the local join marks it after admission, at the wave boundary. -/
def shieldedBarrier (pool : NU8ParallelPool.Pool) : IO Unit := pool.mark "transparent-checked"

inductive WaveAt (limits : Limits) (native : String) (jobs : List LazySend) :
    Option NU8ParallelPool.Pool → World → World → Option (List DiskPacket) → Prop
  | serial : WaveAt limits native jobs none s s none
  | parallel (opened : IO.FS.createTempDir s = .ok dir openedAt)
      (marked : shieldedBarrier pool openedAt = .ok () u)
      (wave : shieldedWave dir pool limits native jobs u = .ok (.ok packets) t) :
      WaveAt limits native jobs (some pool) s t (some packets)

/-- The bulk decoder visits only the prefix through its first failed row. -/
def DecodePrefix (packets : List Json) (k : Nat) : Prop :=
  ∀ i (earlier : i < k) n, packets[i]? = some n → ∃ e, decodeEvidence n = .ok e

/-- Authenticated native evidence packets at reached physical positions.
The serial and parallel inventories are proof projections of their spool
readers, not diagnostic logs. Frame and wave failures require no correspondence. -/
inductive PacketAt {p session log observe c plan s}
    (a : OrdinaryShielded p session log observe c plan s) : Nat → Json → Prop
  | serial (noLocal : p.localRedJubjub = false) (noPool : a.scripts.pool = none)
      (received : NU8MixedShieldedWire.collectChecked a.limits p.shielded (MixedShielded.jobs plan)
        (NU8MixedShieldedWire.requestFor a.limits plan) Except.ok a.trace (fun _ => pure ()) a.entered =
          .ok (.ok (.ok packets)) t)
      (slot : packets[k]? = some packet) (earlier : DecodePrefix packets k) : PacketAt a k packet
  | parallel (noLocal : p.localRedJubjub = false) (selected : a.scripts.pool = some pool)
      (marked : shieldedBarrier pool a.entered = .ok () u)
      (encoded : NU8ParallelWire.shieldedSends a.limits plan = .ok requests)
      (admitted : NU8ParallelWire.admitFrom a.limits.requestBytes (some ∘ LazySend.packet) requests = true)
      (scheduled : pool.mark "shielded-encoded" u = .ok () setup)
      (opened : IO.FS.createTempDir setup = .ok dir openedAt)
      (dispatched : NU8ParallelWire.dispatch dir pool a.limits p.shielded requests openedAt = .ok (.ok raw) drained)
      (joined : pool.mark "shielded-joined" drained = .ok () entered)
      (received : NU8ParallelWire.readSpool a.limits requests raw a.trace Except.ok entered =
        .ok (.ok (.ok packets)) t)
      (slot : packets[k]? = some packet) (earlier : DecodePrefix packets k) : PacketAt a k packet
  | localJoin (localMode : p.localRedJubjub = true)
      (encoded : localEncode session plan a.limits = .ok jobs)
      (admitted : NU8ParallelWire.admitFrom a.limits.requestBytes (some ∘ LazySend.packet) jobs = true)
      (wave : WaveAt a.limits p.shielded jobs a.scripts.pool a.entered t raw)
      (site : LocalSite a.limits p.shielded observe 0 0 {} raw jobs t k packet) : PacketAt a k packet

private inductive BadSite (localMode : Bool) (observe : NU8RedJubjub.Observers)
    (i : Nat) (j : MixedShielded.Job) (n : Json) : Prop
  | decoding (decoded : decodeEvidence n = .error "invalid")
  | checking (enabled : localMode = true) (decoded : decodeEvidence n = .ok e)
      (checked : NU8RedJubjub.check observe i j e s = .ok (.error "invalid") t)

private inductive ShieldedRows (localMode : Bool) (observe : NU8RedJubjub.Observers) (start : Nat)
    (jobs : List MixedShielded.Job) (site : Nat → Json → Prop) :
    Except String (List MixedShielded.Evidence × List Json) → Prop
  | completed (packets : List Json) (count : packets.length = jobs.length)
      (decodes : packets.mapM decodeEvidence = .ok es)
      (sites : ∀ i n, packets[i]? = some n → site i n) : ShieldedRows localMode observe start jobs site (.ok (es,rows))
  | bad (job : jobs[i]? = some j) (seen : site i n) (rejected : BadSite localMode observe (start+i) j n) :
      ShieldedRows localMode observe start jobs site (.error "invalid")
  | stopped (other : e ≠ "invalid") : ShieldedRows localMode observe start jobs site (.error e)

private theorem decoder_rows {observe start jobs site packets rows out}
    (ran : ((packets.mapM decodeEvidence).mapError NU8MixedShieldedWire.decodeStatus).map (·,rows) = out)
    (count : packets.length = jobs.length)
    (sites : ∀ i n, packets[i]? = some n → DecodePrefix packets i → site i n) :
    ShieldedRows localMode observe start jobs site out := by
  cases decoded : packets.mapM decodeEvidence with
  | ok es =>
    simp only [decoded,Except.mapError,Except.map] at ran
    cases ran
    refine .completed _ count decoded (fun i n seen => sites i n seen ?_)
    intro j _ earlier eq
    obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp eq
    exact ⟨_,same ▸ EthLib.Base.mapM_ok_getElem decoded j inside⟩
  | error f =>
    simp only [decoded,Except.mapError,NU8MixedShieldedWire.decodeStatus,Except.map] at ran
    split at ran
    · cases ran
      by_cases invalid : f = "invalid"
      · subst f
        obtain ⟨i,inside,bad,prior⟩ := EthLib.Base.mapM_error decoded
        have atJob : i < jobs.length := count ▸ inside
        refine .bad (List.getElem?_eq_getElem atJob) (sites i _ (List.getElem?_eq_getElem inside) ?_) (.decoding bad)
        intro j earlier n found
        obtain ⟨jn,same⟩ := List.getElem?_eq_some_iff.mp found
        exact same ▸ prior j earlier
      · exact .stopped invalid
    · cases ran; exact .stopped (by decide)

private theorem frames_length {jobs : List Json} {response : Packet} {packets}
    (ran : (NU8MixedShieldedWire.frames jobs response).result = .ok packets) : packets.length = jobs.length := by
  cases response with
  | error => cases ran
  | ok text =>
    unfold NU8MixedShieldedWire.frames at ran
    dsimp only at ran
    split at ran
    · rename_i empty
      cases ran
      simp [List.isEmpty_iff.mp empty]
    · split at ran
      · cases ran
      · rename_i size
        simp only [Bool.or_eq_true,bne_iff_ne,not_or,Classical.not_not] at size
        rw [EthLib.Base.bind_ok_iff] at ran
        obtain ⟨_,_,endOf⟩ := ran
        cases endOf
        simp [size.2]

private theorem frame_one {q raw rows}
    (h : (localFrame q raw rows).2 = .error "invalid" ∨ ∃ e, (localFrame q raw rows).2 = .ok e) :
    ∃ n, (NU8MixedShieldedWire.frames [q] raw).result = .ok [n] ∧
      decodeEvidence n = (localFrame q raw rows).2 := by
  unfold localFrame NU8RedJubjub.frame at h ⊢
  dsimp only at h ⊢
  generalize eq : (NU8MixedShieldedWire.frames [q] raw).result = reply at h ⊢
  cases reply with
  | error f =>
    simp only [NU8MixedShieldedWire.evidence,NU8MixedShieldedWire.frameStatus,Except.mapError,bind,Except.bind] at h
    split at h
    · rename_i selected
      rcases h with bad | ⟨_,bad⟩
      · split at bad
        · exact ((by decide : "association" ≠ "invalid") (Except.error.inj bad)).elim
        · have invalid := Except.error.inj bad
          subst f
          exact ((by decide : ¬ _) selected).elim
      · split at bad <;> cases bad
    · simp at h
  | ok packets =>
    have count := frames_length eq
    cases packets with
    | nil => simp at count
    | cons n rest =>
      cases rest with
      | cons => simp at count
      | nil =>
        refine ⟨n,rfl,?_⟩
        simp only [NU8MixedShieldedWire.evidence,NU8MixedShieldedWire.decodeStatus,Except.mapError,
          bind,Except.bind,List.mapM_cons,List.mapM_nil,pure,Except.pure] at h ⊢
        cases decoded : decodeEvidence n with
        | ok e => simp [decoded]
        | error f =>
          simp only [decoded] at h ⊢
          by_cases invalid : f = "invalid"
          · subst f; rfl
          · exfalso
            rcases h with bad | ⟨_,bad⟩
            · split at bad <;> split at bad <;> simp_all
            · split at bad <;> split at bad <;> cases bad

private theorem join_rows {limits native observe trace i used rows parallel jobs s out t localMode}
    (enabled : localMode = true)
    (ran : NU8RedJubjub.join limits native observe trace i used rows parallel jobs s = .ok out t) :
    ShieldedRows localMode observe i (jobs.map Prod.fst) (LocalSite limits native observe i used rows parallel jobs s) out := by
  induction jobs generalizing i used rows parallel s out t with
  | nil =>
    rw [NU8RedJubjub.join] at ran
    split at ran
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases ran
      exact .completed [] rfl rfl (by simp)
    · cases ran; exact .stopped (by decide)
  | cons head jobs ih =>
    obtain ⟨j,emit⟩ := head
    rw [NU8RedJubjub.join] at ran
    dsimp only at ran
    obtain ⟨found,u,fetched,ran⟩ := returned_bind ran
    rcases found with _ | ⟨raw,rest⟩
    · cases ran; exact .stopped (by decide)
    dsimp only at ran
    cases debit : localDebit limits used raw with
    | none =>
      simp only [localDebit] at debit
      simp only [debit] at ran
      cases ran; exact .stopped (by decide)
    | some bytes =>
      simp only [localDebit] at debit
      simp only [debit] at ran
      generalize frameEq : localFrame (emit ()) raw rows = framed at ran
      -- `join` names the same frame through the proof-only alias.
      obtain ⟨cells,replied⟩ := framed
      have frameEq' : NU8RedJubjub.frame (emit ()) raw rows = (cells,replied) := frameEq
      simp only [frameEq'] at ran
      cases replied with
      | error f =>
        obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
        cases ran
        by_cases invalid : f = "invalid"
        · subst f
          have failed : (localFrame (emit ()) raw rows).2 = .error "invalid" := by rw [frameEq]
          obtain ⟨n,framed,decodes⟩ := frame_one (.inl failed)
          exact .bad (i := 0) rfl (.here fetched debit framed) (.decoding (decodes.trans failed))
        · exact .stopped invalid
      | ok e =>
        have decoded : (localFrame (emit ()) raw rows).2 = .ok e := by rw [frameEq]
        obtain ⟨n,framed,same⟩ := frame_one (.inr ⟨e,decoded⟩)
        have thisSite : LocalSite limits native observe i used rows parallel ((j,emit)::jobs) s 0 n :=
          .here fetched debit framed
        obtain ⟨checked,v,called,ran⟩ := returned_bind ran
        cases checked with
        | error f =>
          obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
          cases ran
          by_cases invalid : f = "invalid"
          · subst f
            exact .bad (i := 0) rfl thisSite (.checking enabled (same.trans decoded) called)
          · exact .stopped invalid
        | ok unit =>
          cases unit
          obtain ⟨later,w,got,ran⟩ := returned_bind ran
          cases ran
          cases ih got with
          | completed packets count decodes sites =>
            refine .completed (n :: packets) (by simp [count]) ?_ ?_
            · simp [List.mapM_cons,same.trans decoded,decodes,pure,Except.pure,bind,Except.bind]
            · intro k packet atSlot
              cases k with
              | zero =>
                have eq : n = packet := Option.some.inj atSlot
                exact eq ▸ thisSite
              | succ k => exact .later fetched debit frameEq called (sites k packet atSlot)
          | bad atJob seen bad =>
            apply ShieldedRows.bad (i := _+1) (by simpa using atJob) (.later fetched debit frameEq called seen)
            simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1] using bad
          | stopped stop => exact .stopped stop

private theorem ShieldedRows.raise {observe start jobs site out} (h : ShieldedRows localMode observe start jobs site out)
    {there : Nat → Json → Prop} (weaken : ∀ i n, site i n → there i n) : ShieldedRows localMode observe start jobs there out := by
  cases h with
  | completed packets count decodes sites => exact .completed packets count decodes (fun i n h => weaken i n (sites i n h))
  | bad job source negative => exact .bad job (weaken _ _ source) negative
  | stopped stop => exact .stopped stop

private theorem sends_noninvalid {limits plan f} (encoded : NU8ParallelWire.shieldedSends limits plan = .error f) :
    f ≠ "invalid" := by
  unfold NU8ParallelWire.shieldedSends at encoded
  obtain ⟨i,inside,failed,_⟩ := EthLib.Base.mapM_error encoded
  intro invalid
  subst f
  cases req : NU8MixedShieldedWire.prepareJob limits plan.prepared (MixedShielded.jobs plan)[i] with
  | ok q => simp [req,Except.mapError,Except.map] at failed
  | error e =>
    simp only [req,Except.mapError,Except.map,Except.error.injEq] at failed
    split at failed
    · rename_i unsupported
      have same : e = "unsupported" := beq_iff_eq.mp unsupported
      simp [same] at failed
    · simp at failed

private theorem spool_rows
    {read : IO (Except NU8MixedShieldedWire.Refusal (Except String (List Json)))}
    {trace : IO.Ref (List Json)} {observe start jobs site s t out}
    (ran : (do
      let received ← (read >>= fun raw => pure (NU8MixedShieldedWire.mapDecoded decodeEvidence raw))
      match received with
      | .error reason => return .error (NU8MixedShieldedWire.frameStatus reason.detail)
      | .ok (.error e) => return .error (NU8MixedShieldedWire.decodeStatus e)
      | .ok (.ok rows) => return .ok (rows,← trace.get) :
      IO (Except String (List MixedShielded.Evidence × List Json))) s = .ok out t)
    (observed : ∀ r done, read s = .ok r done →
      (∃ refusal, r = .error refusal) ∨
      ∃ packets, r = .ok (.ok packets) ∧ packets.length = jobs.length ∧
        ∀ i n, packets[i]? = some n → DecodePrefix packets i → site i n) :
    ShieldedRows localMode observe start jobs site out := by
  obtain ⟨received,_,mapped,ran⟩ := returned_bind ran
  obtain ⟨raw,done,exchanged,mapped⟩ := returned_bind mapped
  have same := (EST.Out.ok.inj mapped).1
  subst received
  rcases observed raw done exchanged with ⟨refusal,rfl⟩ | ⟨packets,rfl,count,sites⟩
  · simp only [NU8MixedShieldedWire.mapDecoded,Except.map] at ran
    refine (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped ?_
    unfold NU8MixedShieldedWire.frameStatus
    split
    · exact refusal.notInvalid
    · decide
  · simp only [NU8MixedShieldedWire.mapDecoded,Except.map,Except.bind] at ran
    cases decoded : packets.mapM decodeEvidence with
    | error e =>
      simp only [decoded] at ran
      refine decoder_rows (packets := packets) (rows := []) ?_ count sites
      simpa only [decoded,Except.mapError,Except.map] using (EST.Out.ok.inj ran).1
    | ok es =>
      simp only [decoded] at ran
      obtain ⟨rows,_,_,ran⟩ := returned_bind ran
      refine decoder_rows (packets := packets) (rows := rows) ?_ count sites
      simpa only [decoded,Except.mapError,Except.map] using (EST.Out.ok.inj ran).1

set_option maxHeartbeats 850000 in
private theorem shielded_rows {p session log observe c plan s}
    (a : OrdinaryShielded p session log observe c plan s) :
    ShieldedRows p.localRedJubjub observe 0 (MixedShielded.jobs plan) (PacketAt a) a.answer := by
  have ran := a.exchange
  cases localMode : p.localRedJubjub with
  | false =>
    cases pool : a.scripts.pool with
    | none =>
      simp only [shieldedEngine,localMode,Bool.false_eq_true,↓reduceIte,pool,NU8MixedShieldedWire.runWithTrace] at ran
      rw [NU8MixedShieldedWire.collectChecked_map] at ran
      refine spool_rows ran ?_
      intro raw done exchanged
      rcases NU8MixedShieldedWire.collectChecked_identity exchanged with failure | ⟨packets,same,count⟩
      · exact .inl failure
      · exact .inr ⟨packets,same,count,fun _ _ => .serial localMode pool (same ▸ exchanged)⟩
    | some worker =>
      simp only [shieldedEngine,localMode,Bool.false_eq_true,↓reduceIte,pool,NU8ParallelWire.shielded] at ran
      obtain ⟨⟨⟩,u,marked,ran⟩ := returned_bind ran
      cases encoded : NU8ParallelWire.shieldedSends a.limits plan with
      | error f =>
        simp only [encoded] at ran
        exact (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped (sends_noninvalid encoded)
      | ok requests =>
        simp only [encoded] at ran
        by_cases admitted : NU8ParallelWire.admitFrom a.limits.requestBytes (some ∘ LazySend.packet) requests = true
        · simp only [admitted,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ran
          obtain ⟨⟨⟩,_,markEncoded,ran⟩ := returned_bind ran
          rcases NU8ParallelWire.withSpool_returned ran with stopped | ⟨dir,opened,_,created,ran⟩
          · rw [stopped]; exact .stopped (by decide)
          unfold NU8ParallelWire.shieldedIn at ran
          obtain ⟨out,_,executed,ran⟩ := returned_bind ran
          obtain ⟨⟨⟩,entered,joined,ran⟩ := returned_bind ran
          cases out with
          | error f => exact (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped (by decide : "operational" ≠ "invalid")
          | ok raw =>
            change (do
              match ← NU8ParallelWire.readSpool a.limits requests raw a.trace decodeEvidence with
              | .error reason => return .error (NU8MixedShieldedWire.frameStatus reason.detail)
              | .ok (.error e) => return .error (NU8MixedShieldedWire.decodeStatus e)
              | .ok (.ok rows) => return .ok (rows,← a.trace.get) :
              IO (Except String (List MixedShielded.Evidence × List Json))) entered = _ at ran
            rw [NU8ParallelWire.readSpool_map] at ran
            refine spool_rows ran ?_
            intro result done exchanged
            rcases NU8ParallelWire.readSpool_identity exchanged with failure | ⟨packets,same,count,_⟩
            · exact .inl failure
            · exact .inr ⟨packets,same,count.trans (EthLib.Base.mapM_ok_length encoded),
                fun _ _ => .parallel localMode pool marked encoded admitted markEncoded created executed joined
                  (same ▸ exchanged)⟩
        · simp only [Bool.not_eq_true',Bool.eq_false_iff.mpr admitted,↓reduceIte] at ran
          exact (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped (by decide : "limit" ≠ "invalid")
  | true =>
    simp only [shieldedEngine,localMode,↓reduceIte,NU8RedJubjub.run] at ran
    cases encoded : localEncode session plan a.limits with
    | error f =>
      simp only [localEncode] at encoded
      simp only [encoded] at ran
      apply (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped
      split <;> decide
    | ok jobs =>
      have jobsOrder : jobs.map Prod.fst = MixedShielded.jobs plan := by
        simpa using NU8RedJubjub.send_jobs encoded
      simp only [localEncode] at encoded
      simp only [encoded] at ran
      by_cases admitted : NU8ParallelWire.admitFrom a.limits.requestBytes (some ∘ LazySend.packet) jobs = true
      · simp only [admitted,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ran
        have close {raw t done} (wave : WaveAt a.limits p.shielded jobs a.scripts.pool a.entered t raw)
            (localRun : NU8RedJubjub.join a.limits p.shielded observe a.trace 0 0 {} raw jobs t =
              .ok a.answer done) :
            ShieldedRows true observe 0 (MixedShielded.jobs plan) (PacketAt a) a.answer :=
          jobsOrder ▸ (join_rows rfl localRun).raise (fun _ _ => .localJoin localMode encoded admitted wave)
        cases pool : a.scripts.pool with
        | none =>
          simp only [pool] at ran
          exact close (pool.symm ▸ WaveAt.serial) ran
        | some worker =>
          simp only [pool] at ran
          rcases NU8ParallelWire.withSpool_returned ran with stopped | ⟨dir,opened,_,created,ran⟩
          · rw [stopped]; exact .stopped (by decide)
          obtain ⟨⟨⟩,u,marked,ran⟩ := returned_bind ran
          obtain ⟨⟨⟩,_,encodedMark,ran⟩ := returned_bind ran
          obtain ⟨out,_,executed,ran⟩ := returned_bind ran
          obtain ⟨⟨⟩,t,joined,ran⟩ := returned_bind ran
          cases out with
          | error f => exact (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped (by decide : "operational" ≠ "invalid")
          | ok raw =>
            have wave : shieldedWave dir worker a.limits p.shielded jobs u = .ok (.ok raw) t :=
              return_bind encodedMark (return_bind executed (return_bind joined rfl))
            exact close (pool.symm ▸ WaveAt.parallel created marked wave) ran
      · simp only [Bool.not_eq_true',Bool.eq_false_iff.mpr admitted,↓reduceIte] at ran
        exact (EST.Out.ok.inj ran).1 ▸ ShieldedRows.stopped (by decide : "limit" ≠ "invalid")

/-- Source decoding and typed Sapling call association for a successfully
decoded primitive. These facts do not choose a proof or signature bit. -/
structure LocalSource (p : Providers) (j : MixedShielded.Job) (e : MixedShielded.Evidence) : Prop where
  sapling : p.localRedJubjub = true → j.pool = .sapling →
    (∀ fields, RedJubjub.prepare j ≠ .error (.fields fields)) ∧ MixedShielded.association j e = true
  action : p.localRedJubjub = true → j.pool ≠ .sapling →
    Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.provider "invalid")

private theorem jubjub_calls_negative {i j steps rs reason}
    (ran : (RedJubjub.checkCalls i j steps rs).result = .error (.rejected reason)) :
    rs.all Receipt.accepted = false := by
  induction steps generalizing rs with
  | nil => cases rs <;> simp [RedJubjub.checkCalls,RedJubjub.mismatch,RedJubjub.stop] at ran
  | cons step steps ih =>
    cases rs with
    | nil => simp [RedJubjub.checkCalls,RedJubjub.mismatch,RedJubjub.stop] at ran
    | cons r rs =>
      cases step with
      | proof => cases h : r.accepted <;> simp_all [RedJubjub.checkCalls,RedJubjub.stop]
      | signature site use =>
        cases h : r.accepted <;> cases v : use.verify site <;>
          simp_all [RedJubjub.checkCalls]

private theorem jubjub_negative {i j e reason}
    (source : ∀ fields, RedJubjub.prepare j ≠ .error (.fields fields))
    (ran : (RedJubjub.checkJob i j e).result = .error (.rejected reason)) : e.receipts.all Receipt.accepted = false := by
  unfold RedJubjub.checkJob at ran
  cases prep : RedJubjub.prepare j with
  | error fail =>
    cases fail <;> simp_all [RedJubjub.prepareFailure,RedJubjub.stop]
  | ok o =>
    cases o with
    | none =>
      simp only [prep,RedJubjub.unrelated] at ran
      split at ran
      · simp [RedJubjub.mismatch,RedJubjub.stop] at ran
      · split at ran
        · cases ran
        · exact Bool.eq_false_iff.mpr (by assumption)
    | some x =>
      obtain ⟨w,inps⟩ := x
      simp only [prep,RedJubjub.checkInputs] at ran
      split at ran
      · exact jubjub_calls_negative ran
      · simp [RedJubjub.mismatch,RedJubjub.stop] at ran

private theorem full_negative {p h} {config : BatchCollector p h} {i j e s t reason}
    (localSource : LocalSource p j e)
    (source : ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (ran : config.full i j e s = .ok (.error (.rejected reason)) t) :
    MixedShielded.association j e = true ∧ e.receipts.all Receipt.accepted = false := by
  cases localMode : p.localRedJubjub with
  | false => exact batchFull_negative localMode source ran
  | true =>
    by_cases pool : j.pool = .sapling
    · simp only [BatchCollector.full,batchFullCheck,localMode,pool,beq_self_eq_true,Bool.and_self,↓reduceIte] at ran
      obtain ⟨_,_,_,ran⟩ := returned_bind ran
      obtain ⟨decoded,associated⟩ := localSource.sapling localMode pool
      exact ⟨associated,jubjub_negative decoded (EST.Out.ok.inj ran).1⟩
    · have action : (j.pool != .sapling) = true := by simpa using pool
      have sapling : (j.pool == .sapling) = false := by simpa using pool
      cases obs : config.observe.action with
      | none =>
        simp only [BatchCollector.full,batchFullCheck,localMode,sapling,action,obs,Bool.and_false,Bool.false_eq_true,
          ↓reduceIte] at ran
        cases ran
      | some o =>
        simp only [BatchCollector.full,batchFullCheck,localMode,sapling,action,obs,Bool.and_false,Bool.false_eq_true,
          ↓reduceIte] at ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        exact checkJob_negative source (EST.Out.ok.inj ran).1

private theorem pallas_calls_not_invalid {i j cs rs}
    (yes : rs.all Receipt.accepted = true) :
    (RedPallas.checkCalls i j cs rs).result.mapError NU8RedJubjub.code ≠ .error "invalid" := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [RedPallas.checkCalls,RedPallas.mismatch,RedPallas.stop,Except.mapError,NU8RedJubjub.code]
  | cons c cs ih =>
    cases rs with
    | nil => simp [RedPallas.checkCalls,RedPallas.mismatch,RedPallas.stop,Except.mapError,NU8RedJubjub.code]
    | cons r rs =>
      simp only [List.all_cons,Bool.and_eq_true] at yes
      cases h : RedPallas.operation i j c with
      | none => simpa only [RedPallas.checkCalls,h,yes.1,↓reduceIte] using ih yes.2
      | some op =>
        cases v : op.verify
        · simp [RedPallas.checkCalls,h,v,yes.1,Except.mapError,NU8RedJubjub.code]
        · simpa only [RedPallas.checkCalls,h,v,yes.1,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] using ih yes.2

private theorem jubjub_calls_not_invalid {i j steps rs}
    (yes : rs.all Receipt.accepted = true) :
    (RedJubjub.checkCalls i j steps rs).result.mapError NU8RedJubjub.code ≠ .error "invalid" := by
  induction steps generalizing rs with
  | nil => cases rs <;> simp [RedJubjub.checkCalls,RedJubjub.mismatch,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
  | cons step steps ih =>
    cases rs with
    | nil => simp [RedJubjub.checkCalls,RedJubjub.mismatch,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
    | cons r rs =>
      simp only [List.all_cons,Bool.and_eq_true] at yes
      cases step with
      | proof => simpa only [RedJubjub.checkCalls,yes.1,↓reduceIte] using ih yes.2
      | signature site use =>
        cases v : use.verify site
        · simp [RedJubjub.checkCalls,v,yes.1,Except.mapError,NU8RedJubjub.code]
        · simpa only [RedJubjub.checkCalls,v,yes.1,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] using ih yes.2

private theorem pallas_not_invalid {i j e}
    (source : ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (noProvider : Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.provider "invalid"))
    (yes : e.receipts.all Receipt.accepted = true) :
    (RedPallas.checkJob i j e).result.mapError NU8RedJubjub.code ≠ .error "invalid" := by
  unfold RedPallas.checkJob
  split
  · rename_i supported
    cases prep : Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j with
    | error f =>
      cases f <;> simp_all [RedPallas.stop,Except.mapError,NU8RedJubjub.code]
    | ok pre =>
      simp only [prep]
      split
      · cases exp : pre.expected with
        | some x => simpa only [exp] using (pallas_calls_not_invalid (i := i) (j := j) (cs := x.calls) yes)
        | none =>
          simp only [exp]
          split <;> simp [yes,RedPallas.mismatch,RedPallas.stop,Except.mapError,NU8RedJubjub.code]
      · simp [RedPallas.mismatch,RedPallas.stop,Except.mapError,NU8RedJubjub.code]
  · simp [RedPallas.stop,Except.mapError,NU8RedJubjub.code]

private theorem local_check_not_invalid {p observe i j e s t}
    (enabled : p.localRedJubjub = true) (localSource : LocalSource p j e)
    (source : ∀ reason, Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason))
    (yes : e.receipts.all Receipt.accepted = true)
    (ran : NU8RedJubjub.check observe i j e s = .ok (.error "invalid") t) : False := by
  have jubjub : (RedJubjub.checkJob i j e).result.mapError NU8RedJubjub.code ≠ .error "invalid" := by
    unfold RedJubjub.checkJob
    cases prep : RedJubjub.prepare j with
    | error f =>
      cases f with
      | fields fields =>
        rcases eq_or_ne j.pool .sapling with h | h
        · exact ((localSource.sapling enabled h).1 fields prep).elim
        · rw [NU8RedJubjub.skipped h] at prep; cases prep
      | shape => simp [RedJubjub.prepareFailure,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
      | variant => simp [RedJubjub.prepareFailure,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
    | ok data =>
      cases data with
      | none =>
        simp only [prep,RedJubjub.unrelated]
        split <;> simp [yes,RedJubjub.mismatch,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
      | some x =>
        obtain ⟨w,inputs⟩ := x
        simp only [prep,RedJubjub.checkInputs]
        split
        · exact jubjub_calls_not_invalid yes
        · simp [RedJubjub.mismatch,RedJubjub.stop,Except.mapError,NU8RedJubjub.code]
  by_cases pool : (j.pool != .sapling) = true
  · cases ob : observe.action with
    | none =>
      simp only [NU8RedJubjub.check,pool,ob,↓reduceIte] at ran
      obtain ⟨_,_,_,got⟩ := returned_bind ran
      exact jubjub (EST.Out.ok.inj got).1
    | some action =>
      simp only [NU8RedJubjub.check,pool,ob,↓reduceIte] at ran
      obtain ⟨_,_,_,got⟩ := returned_bind ran
      exact pallas_not_invalid source (localSource.action enabled (by simpa using pool)) yes (EST.Out.ok.inj got).1
  · simp only [NU8RedJubjub.check,pool,↓reduceIte] at ran
    obtain ⟨_,_,_,got⟩ := returned_bind ran
    exact jubjub (EST.Out.ok.inj got).1

/-- Primitive correspondences for the actual strict and ordinary collection
entries. The wire law ranges over two authenticated positions reached on
their respective prefixes. No script gate, collector, or validator outcome
is compared by a premise. -/
structure SelectedPrimitives {p h} (config : BatchCollector p h) (plan : Parallel.Plan)
    (log : NU8StrictCollector.Log) (observe : NU8RedJubjub.Observers) (s o : World) : Prop where
  scripts : ∀ (a : NU8StrictCollector.ScriptsAt p plan.owner.session plan.owner.candidate (config.run plan) s)
    (b : OrdinaryScripts p plan.owner.session log plan.owner.candidate plan.mixed o),
    a.reply.answers = b.reply.answers ∧ a.reply.old = b.reply.old
  owner : ∀ (a : ActiveBatch config plan s),
    StrictCalls h a.live a.limits p.shielded a.trace config.full config.residual a.wireAt (config.saplingGate plan)
  packets : ∀ (a : ActiveBatch config plan s)
    (b : OrdinaryShielded p plan.owner.session log observe plan.owner.candidate plan.mixed o)
    reqs packets next calls, NU8BatchWire.requestsFor plan a.limits = .ok reqs →
    NU8BatchWire.collectNative a.limits p.shielded reqs a.trace a.wireAt = .ok (.ok packets) next →
    Visits h a.live config.full config.residual (reqs.zip packets) next a.wireDone a.wireResult calls →
    ∀ (i : Nat) (r : Request plan) packet n, (reqs.zip packets)[i]? = some (r,packet) →
      VisitPrefix h a.live config.full config.residual (reqs.zip packets) next i → PacketAt b i n →
      PacketPrimitives calls r packet n ∧ (∀ e, decodeEvidence n = .ok e → LocalSource p r.job e)
  recovery : ∀ (a : RecoveryAt p plan.owner.candidate.job (config.run plan) s)
    (b : OrdinaryShielded p plan.owner.session log observe plan.owner.candidate plan.mixed o)
    (r : OrdinaryRecovery b),
    a.answer = r.answer ∨
    (∃ f, a.answer = .error f ∧ Refusal f) ∨ (∃ f, r.answer = .error f ∧ Refusal f)

private theorem succeeded_at {h} {p : Parallel.Plan} {live : NU8BatchOwner.Token p} {full residual steps s t out calls}
    {r : Request p} {packet : Json} {k : Nat} {rows : List (Batch.Reply p)}
    (seen : Visits h live full residual steps s t out calls)
    (ok : out = .ok rows) (found : steps[k]? = some (r,packet)) :
    VisitPrefix h live full residual steps s k ∧
    ∃ beginWorld endWorld reply cs, Visit h live full residual r packet beginWorld endWorld (.ok reply) cs ∧
      ∀ c ∈ cs, c ∈ calls := by
  induction seen generalizing k rows with
  | nil => simp at found
  | stop => cases ok
  | @next r packet s t reply first rest t' out later head tail ih =>
    cases out with
    | error => cases ok
    | ok tailRows =>
      cases k with
      | zero =>
        cases Option.some.inj found
        exact ⟨.here head,_,_,_,_,head,fun _ => List.mem_append_left _⟩
      | succ k =>
        obtain ⟨pathVisit,_,_,_,_,step,included⟩ := ih (rows := tailRows) rfl found
        exact ⟨.later head pathVisit,_,_,_,_,step,fun c mem => List.mem_append_right _ (included c mem)⟩

private theorem slot_job {p : Parallel.Plan} {steps : List (Request p × Json)} {r : Request p} {packet : Json} {k : Nat}
    (order : steps.map (fun x => (x.1.job,x.1.position)) = p.shielded.zipIdx)
    (found : steps[k]? = some (r,packet)) : p.shielded[k]? = some r.job := by
  have eq := congrArg (·[k]?) order
  simp only [List.getElem?_map,found,Option.map_some,List.getElem?_zipIdx,Nat.zero_add] at eq
  cases h : p.shielded[k]? <;> simp_all

private theorem wire_success_contra {p h} {config : BatchCollector p h} {plan s o log obs rows i j n}
    (a : ActiveBatch config plan s) (ok : a.wireResult = .ok rows)
    (b : OrdinaryShielded p plan.owner.session log obs plan.owner.candidate plan.mixed o)
    (laws : SelectedPrimitives config plan log obs s o) (nativeSapling : p.localSapling = none)
    (job : plan.shielded[i]? = some j) (seen : PacketAt b i n)
    (bad : BadSite p.localRedJubjub obs (0+i) j n) : False := by
  obtain ⟨calls,flow⟩ := NU8BatchWire.wire_returned a.wire
  have onStart := laws.owner a _ _ calls flow
  rw [config.saplingGate_none plan nativeSapling,ok] at flow
  generalize beginning : a.wireAt = entered at flow
  generalize ending : a.wireDone = exited at flow
  cases flow with
  | rows built received visited =>
    rename_i requests packets next
    obtain ⟨order,groups⟩ := wire_order built received
    have size := congrArg List.length order
    simp only [List.length_map,List.length_zipIdx] at size
    have atIdx : i < (requests.zip packets).length := by
      rw [size]
      exact List.getElem?_eq_some_iff.mp job |>.1
    generalize get : (requests.zip packets)[i] = step
    obtain ⟨r,packet⟩ := step
    have found : (requests.zip packets)[i]? = some (r,packet) := (List.getElem?_eq_getElem atIdx).trans (congrArg some get)
    have same := Option.some.inj ((slot_job order found).symm.trans job)
    subst j
    obtain ⟨pathVisit,_,_,_,_,visit,included⟩ := succeeded_at visited rfl found
    obtain ⟨prim,localSource⟩ := laws.packets a b _ _ _ _ built (beginning.symm ▸ received)
      (ending.symm ▸ ok.symm ▸ visited) i r packet n found pathVisit seen
    cases bad with
    | decoding invalid =>
      obtain ⟨e,good⟩ := visit_decoded visit _ rfl
      exact prim.auditValid e good invalid
    | checking localMode decoded failed =>
      have pair := compareVisitUsing visit
        { auditValid := prim.auditValid, ordinaryValid := prim.ordinaryValid,
          evidence := fun e decoded => (prim.evidence e decoded).restrict included }
        decoded (localSource _ decoded) full_negative
        (fun call mem => onStart call (included call mem))
        (groups (r,packet) (List.mem_of_getElem? found))
      cases pair with
      | good assoc positive =>
        exact local_check_not_invalid localMode (localSource _ decoded) ((prim.evidence _ decoded).source)
          positive (by simpa using failed)

private theorem wire_compared {p h} {config : BatchCollector p h} {plan s o log obs es} {packets : List Json}
    (a : ActiveBatch config plan s)
    (b : OrdinaryShielded p plan.owner.session log obs plan.owner.candidate plan.mixed o)
    (laws : SelectedPrimitives config plan log obs s o) (nativeSapling : p.localSapling = none)
    (count : packets.length = plan.shielded.length) (decoded : packets.mapM decodeEvidence = .ok es)
    (sites : ∀ i n, packets[i]? = some n → PacketAt b i n) :
    WireVerdict plan plan.shielded 0 es a.wireResult ∧
      (∀ rows, a.wireResult = .ok rows → ∀ j ∈ plan.shielded, ∀ reason,
        Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason)) := by
  obtain ⟨calls,flow⟩ := NU8BatchWire.wire_returned a.wire
  have onStart := laws.owner a _ _ calls flow
  rw [config.saplingGate_none plan nativeSapling] at flow
  generalize beginning : a.wireAt = entered at flow
  generalize ending : a.wireDone = exited at flow
  generalize answer : a.wireResult = out at flow ⊢
  cases flow with
  | requests failed => exact ⟨.stopped (by simp [Refusal,NU8BatchWire.wireFailure,NU8BatchWire.wireError,
      NU8LocalSapling.wireFailure]),by simp⟩
  | exchange built refused => exact ⟨.stopped (wire_failure_refusal (exchange_noninvalid refused)),by simp⟩
  | rows built received visited =>
    rename_i requests responses next
    obtain ⟨order,groups⟩ := wire_order built received
    have size := congrArg List.length order
    simp only [List.length_map,List.length_zipIdx] at size
    have prim := laws.packets a b _ _ _ _ built (beginning.symm ▸ received) (ending.symm ▸ answer.symm ▸ visited)
    refine ⟨compareVisitsUsing visited full_negative order (size.trans count.symm) decoded
      (fun i r packet n step response pathVisit => prim i r packet n step pathVisit (sites i n response)) onStart groups,?_⟩
    intro rows ok j job
    obtain ⟨i,inrange,rfl⟩ := List.mem_iff_getElem.mp job
    have atAudit : i < (requests.zip responses).length := size.symm ▸ inrange
    have atOrdinary : i < packets.length := count.symm ▸ inrange
    generalize get : (requests.zip responses)[i] = step
    obtain ⟨r,packet⟩ := step
    have found : (requests.zip responses)[i]? = some (r,packet) :=
      (List.getElem?_eq_getElem atAudit).trans (congrArg some get)
    have eq := Option.some.inj ((slot_job order found).symm.trans (List.getElem?_eq_getElem inrange))
    obtain ⟨pathVisit,_⟩ := succeeded_at visited ok found
    have good := EthLib.Base.mapM_ok_getElem decoded i atOrdinary
    rw [← eq]
    exact ((prim i r packet _ found pathVisit (sites i _ (List.getElem?_eq_getElem atOrdinary))).1.evidence _ good).source

private def postInspect (p : Providers) (plan : MixedShielded.Plan) (out : Except Failure Answers) :=
  if postPallas p
  then out.bind (fun a => (RedPallas.inspect plan a.shielded).result.map (fun _ => a))
  else out

private theorem post_error {p plan f} : postInspect p plan (.error f) = .error f := by
  unfold postInspect
  split <;> rfl

private theorem selected_returned {p session log observe action c plan s out t}
    (ran : selectedCollect p session log observe action c plan s = .ok out t) :
    ∃ base u, baseCollect p session log observe c plan s = .ok base u ∧ out = postInspect p plan base := by
  unfold selectedCollect at ran
  unfold postInspect
  split at ran
  · rename_i chosen
    simp only [chosen,↓reduceIte]
    unfold RedPallas.collect at ran
    obtain ⟨base,u,ran,after⟩ := returned_bind ran
    refine ⟨base,u,ran,?_⟩
    cases base with
    | error f => exact (EST.Out.ok.inj after).1.symm
    | ok evidence =>
      obtain ⟨⟨⟩,_,_,after⟩ := returned_bind after
      exact (EST.Out.ok.inj after).1.symm
  · rename_i notChosen
    simp only [notChosen,↓reduceIte]
    exact ⟨out,t,ran,rfl⟩

private theorem post_negative {p plan build reason answers checked}
    (passed : Transparent.check plan.owner.candidate.prepared build answers.scripts answers.old = .ok checked)
    (rows : Batch.AuditRows plan 0 plan.shielded answers.shielded (.error (.invalid tx))) :
    CollectionVerdict build plan (.error (.rejected reason)) (postInspect p plan.mixed (.ok answers)) := by
  unfold postInspect
  split
  · have scanned : MixedShielded.scan plan.shielded answers.shielded = .error (.invalid tx) := rows.scan_eq.symm
    have negative : MixedShielded.finish plan.mixed answers.shielded = .error (.invalid tx) := by
      change MixedShielded.scan (MixedShielded.jobs plan.mixed) answers.shielded = _ at scanned
      simp only [MixedShielded.finish,scanned,bind,Except.bind]
    obtain ⟨f,checked⟩ := local_negative negative
    simp only [Except.bind,checked,Except.map]
    exact collector_errors
  · exact .earlyNegative passed rows

private theorem post_complete {p plan build scripts old es rows recovery}
    (complete : Batch.AuditRows plan 0 plan.shielded es (.ok rows))
    (sessions : MixedShielded.ActionSessions plan.owner.session es)
    (source : ∀ j ∈ plan.shielded, ∀ reason,
      Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j ≠ .error (.rejected reason)) :
    CollectionVerdict build plan (.ok ⟨scripts,old,rows,recovery⟩)
      (postInspect p plan.mixed (.ok ⟨scripts,old,es,recovery⟩)) := by
  unfold postInspect
  split
  · cases h : (RedPallas.inspect plan.mixed es).result with
    | ok _ => simp only [Except.bind,h,Except.map]; exact .matched (.complete complete sessions)
    | error f =>
      simp only [Except.bind,h,Except.map]
      rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
      · exact .ordinaryStop stop
      · exact (pallas_positive_not_rejected source (audit_positive complete _ rfl) h).elim
  · exact .matched (.complete complete sessions)

private theorem ordinary_failed {p h} {config : BatchCollector p h} {plan s strict}
    (a : ActiveBatch config plan s)
    (tail : match a.wireResult with
      | .error f => strict = .error f
      | .ok rows => RecoveryTail p plan.owner.candidate.job (config.run plan) s
          (·.map fun replies => ⟨a.scripts.reply.answers,a.scripts.reply.old,rows,replies⟩) strict)
    (f : Failure) (rejects : ∀ rows, a.wireResult = .ok rows → False) :
    CollectionVerdict p.scripts.pq.identity plan strict (.error f) := by
  obtain ⟨_,rfl⟩ := audit_return_error a tail rejects
  exact collector_errors

set_option maxHeartbeats 1300000 in
private theorem compare_active {p h} {config : BatchCollector p h} {plan s o log obs strict original}
    (a : ActiveBatch config plan s)
    (tail : match a.wireResult with
      | .error f => strict = .error f
      | .ok rows => RecoveryTail p plan.owner.candidate.job (config.run plan) s
          (·.map fun replies => ⟨a.scripts.reply.answers,a.scripts.reply.old,rows,replies⟩) strict)
    (b : OrdinaryShielded p plan.owner.session log obs plan.owner.candidate plan.mixed o)
    (ordinaryTail : OrdinaryResult b original)
    (laws : SelectedPrimitives config plan log obs s o) (nativeSapling : p.localSapling = none) :
    CollectionVerdict p.scripts.pq.identity plan strict (postInspect p plan.mixed original) := by
  obtain ⟨sameAnswers,sameOld⟩ := laws.scripts a.scripts b.scripts
  have observed := shielded_rows b
  cases ordinaryTail with
  | shieldedError bad =>
    rw [post_error]
    rw [bad] at observed
    cases observed with
    | stopped refusal =>
      apply CollectionVerdict.ordinaryStop
      intro reason
      unfold nativeWireFailure NU8LocalSapling.wireFailure
      split <;> simp_all
    | bad job seen negative =>
      exact ordinary_failed a tail _ (fun _ ok => wire_success_contra a ok b laws nativeSapling job seen negative)
  | @guardError es rows f received gate =>
    rw [post_error]
    rw [received] at observed
    cases observed with
    | completed packets count decodes sites =>
      obtain ⟨wire,source⟩ := wire_compared a b laws nativeSapling count decodes sites
      generalize stopped : a.wireResult = result at wire tail
      cases wire with
      | stopped stop => exact tail.symm ▸ .strictStop stop
      | rejected negative => exact tail.symm ▸ collector_errors
      | completed complete =>
        rcases refusal_or_rejected f with stop | ⟨reason,rfl⟩
        · exact .ordinaryStop stop
        · exact (guard_positive_not_rejected (source _ stopped) (audit_positive complete _ rfl) gate).elim
  | recovered rec =>
    rw [rec.received] at observed
    cases observed with
    | completed packets count decodes sites =>
      obtain ⟨wire,source⟩ := wire_compared a b laws nativeSapling count decodes sites
      generalize stopped : a.wireResult = result at wire tail
      cases wire with
      | stopped stop => exact tail.symm ▸ .strictStop stop
      | rejected negative =>
        rw [tail]
        cases eq : rec.answer with
        | error f => simpa only [eq,Except.map,post_error] using
            (collector_errors (p := plan) (build := p.scripts.pq.identity) (g := f))
        | ok replies =>
          simp only [eq,Except.map]
          exact post_negative (transparent_checked b.transparent) negative
      | completed complete =>
        cases tail with
        | returned first =>
          rcases laws.recovery first b rec with same | ⟨f,err,stop⟩ | ⟨f,err,stop⟩
          · rw [same,sameAnswers,sameOld]
            cases eq : rec.answer with
            | error f => simpa only [eq,Except.map,post_error] using
                (collector_errors (p := plan) (build := p.scripts.pq.identity) (f := f) (g := f))
            | ok replies =>
              simp only [eq,Except.map]
              exact post_complete complete
                (NU8BatchWire.decoded_actionSessions plan.owner.session decodes) (source _ stopped)
          · rw [err]; exact .strictStop stop
          · rw [err,Except.map,post_error]; exact .ordinaryStop stop

/-- Semantic collection comparison for the selected serial or bounded
parallel path. Rejection at the local join need not share the diagnostic of
the audit wire. Operational failures retain their exact constructor/value. -/
theorem selected_collectors {p h} {config : BatchCollector p h} {plan s t o u log obs action strict serial}
    (nativeSapling : p.localSapling = none)
    (audit : config.run plan s = .ok strict t)
    (ordinaryRun : selectedCollect p plan.owner.session log obs action plan.owner.candidate plan.mixed o =
      .ok serial u)
    (laws : SelectedPrimitives config plan log obs s o) :
    CollectionVerdict p.scripts.pq.identity plan strict serial := by
  obtain ⟨base,_,baseRun,rfl⟩ := selected_returned ordinaryRun
  rcases batch_reached_selected audit with ⟨f,stop,rfl⟩ | ⟨stage,f,gate,rfl⟩ | ⟨a,tail⟩
  · exact .strictStop stop
  · rcases ordinary_reached baseRun with ⟨g,stop,rfl⟩ | ⟨stage',g,gate',rfl⟩ | ⟨b,_⟩
    · rw [post_error]; exact .ordinaryStop stop
    · rw [post_error]; exact collector_errors
    · obtain ⟨answers,old⟩ := laws.scripts stage b.scripts
      have eq := same_script_gate (p := p) (c := plan.owner.candidate) answers old
      rw [gate,b.transparent] at eq
      cases eq
  · rcases ordinary_reached baseRun with ⟨g,stop,rfl⟩ | ⟨stage,g,gate,rfl⟩ | ⟨b,rest⟩
    · rw [post_error]; exact .ordinaryStop stop
    · obtain ⟨answers,old⟩ := laws.scripts a.scripts stage
      have eq := same_script_gate (p := p) (c := plan.owner.candidate) answers old
      rw [a.transparent,gate] at eq
      cases eq
    · exact compare_active a tail b rest laws nativeSapling

/-- Compare primitive observations only after the actual preparation and
header/milestone prefix on each lane, for the plan freshly made there. -/
@[expose] def PreparedSelected (config : NU8BatchPublication.Configuration) (p : Providers)
    (h : NU8BatchOwner.Handle) (session : Nat) (log : NU8StrictCollector.Log) (obs : NU8RedJubjub.Observers)
    (normal : Backend IO) (q : Scope) (past : World → World → Prop) (s o : World) : Prop :=
  let b := config.backend p session h
  ∀ c (w : Work) ss oo, CollectorEntry b.ordinary q s c w ss → CollectorEntry normal q o c w oo →
    past ss oo →
    SelectedPrimitives (BatchCollector.ofConfiguration config p h)
      (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) log obs ss oo

/-- Verdicts of the actual strict validator and the ordinary validator using
the selected production collector and adapter. The effect-frame and primitive
meanings are explicit; completed acceptance compares the whole `State`. -/
theorem validateIO_strict_selected {p h session config log obs action normal q past s o t u strict serial}
    (nativeSapling : p.localSapling = none)
    (collector : normal.collect = selectedCollect p session log obs action)
    (shared : SharedIO (NU8BatchPublication.Configuration.backend config p session h).ordinary normal q past)
    (primitives : PreparedSelected config p h session log obs normal q past s o)
    (frame : CollectorFrame (config.backend p session h) (selectedCollect p session log obs action) past)
    (start : past s o)
    (audited : validateBatchM (config.backend p session h) q s = .ok strict t)
    (ordinaryRun : validateM normal q o = .ok serial u) :
    ValidationVerdict (validateBatchM (config.backend p session h) q) (validateM normal q)
      s o t u strict serial := by
  refine ⟨audited,ordinaryRun,?_⟩
  apply validator_comparison shared _ start audited ordinaryRun
  intro c w ss oo strictEntry ordinaryEntry
  dsimp only
  intro a b tt uu linked left right
  rw [collector] at right
  refine ⟨?_,frame c w ss oo tt uu a b linked left right⟩
  have laws := primitives c w ss oo strictEntry ordinaryEntry linked
  rw [backend_build]
  rw [← batch_backend] at left
  exact selected_collectors nativeSapling left (by simpa only [backend_session,Parallel.Plan.ofPrepared] using right) laws

/-- The observers selected from the live worker options and per-attempt
signature logs. Their effects are not used to compute a decision. -/
def configuredObservers (config : NU8BatchPublication.Configuration) (p : Providers) :
    NU8RedJubjub.Observers := config.observe p

/-- Select the concrete production RedPallas inspector only on the ordinary
post-collection branch. The configuration's local Sapling and Action tree
selections remain in force in either case. -/
def selectedBackend (config : NU8BatchPublication.Configuration) (p : Providers)
    (session : Nat) (h : NU8BatchOwner.Handle) (ref : IO.Ref Json) : Backend IO :=
  let base := (config.backend p session h).ordinary
  if postPallas p then NU8RedPallas.observed ref base else base

theorem configured_base {config : NU8BatchPublication.Configuration} {p session h}
    (nativeSapling : p.localSapling = none) :
    (config.backend p session h).ordinary.collect =
      baseCollect p session config.log (configuredObservers config p) := by
  unfold NU8BatchPublication.Configuration.backend baseCollect configuredObservers
  unfold NU8RedJubjub.configuredCollect NU8RedJubjub.ordinaryCollect
  cases p.localPedersen <;> cases p.localSinsemilla <;> cases p.localRedJubjub <;> cases p.workers <;>
    simp only [nativeSapling,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem configured_selected {config : NU8BatchPublication.Configuration} {p session h ref}
    (nativeSapling : p.localSapling = none) :
    (selectedBackend config p session h ref).collect =
      selectedCollect p session config.log (configuredObservers config p) (NU8RedPallas.observe ref) := by
  unfold selectedBackend selectedCollect
  split
  · rename_i chosen
    simp only [chosen,↓reduceIte]
    unfold NU8RedPallas.observed RedPallas.withObserver
    rw [configured_base nativeSapling]
  · rename_i notChosen
    simp only [notChosen,↓reduceIte]
    exact configured_base nativeSapling

end Zcash.Runtime.NU8StrictAdapters
