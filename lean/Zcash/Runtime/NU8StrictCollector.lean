module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Acceptance.RedPallas.Check
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8RedJubjubCollector
public import Zcash.Runtime.NU8BatchPublication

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
  private lifetime : IO.Ref (Option BatchLifetime)

def BatchCollector.run {p h} (c : BatchCollector p h) :=
  collectBatch p h c.log c.observe c.lifetime

/-- Refer to the collector in the worker readback configuration, with its
actual private lifetime reference and signature observers. -/
def BatchCollector.ofConfiguration (config : NU8BatchPublication.Configuration)
    (p : Providers) (h : NU8BatchOwner.Handle) : BatchCollector p h :=
  ⟨config.log,config.observe p,config.lifetime⟩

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

private theorem actual_transparent {p : Providers} {engine : Engines} {session log candidate}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {s t result}
    (ran : withTransparent engine p session log candidate next s = .ok result t) :
    (∃ (f : Failure), (∀ reason, f ≠ .rejected reason) ∧ result = .error f) ∨
    ∃ collected, ScriptsObserved engine.scripts p session candidate collected ∧
      match (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
        collected.answers collected.old).mapError transparentError with
      | .error f => result = .error f
      | .ok _ => ∃ entered, next collected entered = .ok result t := by
  unfold withTransparent at ran
  dsimp only at ran
  cases coins : TypedCoinReport.report s!"{session}:{candidate.original.input.job}"
      candidate.prepared.request.parent candidate.prepared.proposal with
  | error e => simp only [coins] at ran; exact .inl ⟨_,by simp,(EST.Out.ok.inj ran).1.symm⟩
  | ok rows =>
    simp only [coins] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨scripts,_,exchanged,ran⟩ := returned_bind ran
    cases scripts with
    | error e =>
      cases e
      case' oldResource => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals exact Or.inl ⟨_,by simp,(EST.Out.ok.inj ran).1.symm⟩
    | ok scripts =>
      by_cases empty : scripts.old.records.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' neg => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals
        replace ran := NU8RedJubjub.skipPure ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        refine .inr ⟨scripts,⟨_,_,_,exchanged⟩,?_⟩
        split <;> rename_i eq <;> simp only [eq] at ran
        · exact (EST.Out.ok.inj ran).1.symm
        · exact ⟨_,ran⟩

/-- A script exchange reached from this exact collection invocation. The IO
closure and entry world are indices, so an observation from another execution
cannot supply the script gate for this comparison. -/
structure ScriptsAt (p : Providers) (session : Nat) (candidate : Economics.Candidate)
    (run : IO α) (start : World) where private mk ::
  reply : NU8Transparent.Collected
  observed : ScriptsObserved (@NU8Transparent.collect) p session candidate reply

/-- A selected recovery exchange reached after the preceding gates of `run`. -/
structure RecoveryAt (p : Providers) (job : Economics.RecoveryJob) (run : IO α) (start : World) where private mk ::
  trace : IO.Ref (List Json)
  entered : World
  exited : World
  answer : Except Failure Economics.Replies
  exchange : NU8Recovery.selected p.recoveryMode p.shielded job trace entered = .ok answer exited

def scriptGate (p : Providers) (candidate : Economics.Candidate) (scripts : NU8Transparent.Collected) :=
  (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
    scripts.answers scripts.old).mapError transparentError

def BatchCollector.full {p h} (config : BatchCollector p h) : NU8BatchWire.ExtraCheck :=
  batchFullCheck p config.observe

def BatchCollector.residual {p h} (config : BatchCollector p h) : NU8BatchWire.ExtraCheck :=
  batchResidualCheck config.observe

/-- Once a configured batch collector reaches the wire, the final collector
result is the wire refusal or the recovery result on exactly those rows. -/
structure ActiveBatch {p : Providers} {h : NU8BatchOwner.Handle} (config : BatchCollector p h)
    (plan : Parallel.Plan) (start : World) where private mk ::
  scripts : ScriptsAt p plan.owner.session plan.owner.candidate (config.run plan) start
  checked : Policy.PolicyChecked
  transparent : scriptGate p plan.owner.candidate scripts.reply = .ok checked
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  wireAt : World
  wireDone : World
  wireResult : Except Failure (List (Batch.Reply plan))
  wire : NU8BatchWire.run h live limits p.shielded trace config.full config.residual wireAt = .ok wireResult wireDone

inductive RecoveryTail (p : Providers) (job : Economics.RecoveryJob) (run : IO α) (start : World)
    (finish : Except Failure Economics.Replies → α) : α → Prop
  | returned (recovery : RecoveryAt p job run start) : RecoveryTail p job run start finish (finish recovery.answer)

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
  simp only [BatchCollector.run,collectBatch,serial] at ran
  rcases actual_transparent ran with ⟨f,no,ret⟩ | ⟨scripts,observed,ran⟩
  · exact .inl ⟨f,no,ret⟩
  let stage : ScriptsAt p plan.owner.session plan.owner.candidate (c.run plan) s := ⟨scripts,observed⟩
  cases gate : scriptGate p plan.owner.candidate scripts with
  | error f =>
    change (match scriptGate p plan.owner.candidate scripts with
      | .error f => result = .error f
      | .ok _ => _) at ran
    rw [gate] at ran
    exact .inr (.inl ⟨stage,f,gate,ran⟩)
  | ok checked =>
    change (match scriptGate p plan.owner.candidate scripts with
      | .error f => result = .error f
      | .ok _ => _) at ran
    rw [gate] at ran
    obtain ⟨_,ran⟩ := ran
    apply Or.inr ∘ Or.inr
    obtain ⟨trace,_,_,ran⟩ := returned_bind ran
    obtain ⟨limits,_,_,ran⟩ := returned_bind ran
    split at ran
    case' isFalse => obtain ⟨_,_,_,ran⟩ := returned_bind ran
    all_goals
      obtain ⟨live,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,wireAt,_,ran⟩ := returned_bind ran
      obtain ⟨wireResult,wireDone,wire,ran⟩ := returned_bind ran
      obtain ⟨logged,_,_,ran⟩ := returned_bind ran
      refine ⟨⟨stage,checked,gate,live,limits,trace,wireAt,wireDone,wireResult,wire⟩,?_⟩
      cases wireResult with
      | error f =>
        by_cases empty : logged.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
        · exact (EST.Out.ok.inj ran).1.symm
        · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
          exact (EST.Out.ok.inj ran).1.symm
      | ok rows =>
        obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
        replace ran := NU8RedJubjub.skipPure ran
        obtain ⟨rec,entered,_,ran⟩ := returned_bind ran
        obtain ⟨observed,exited,recovered,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        exact (EST.Out.ok.inj ran).1 ▸ RecoveryTail.returned
          ⟨rec,entered,exited,observed,recovered⟩

/-- The selected native shielded engine, before the authorization guard and
recovery. In particular a returned guard rejection does not erase its input. -/
structure NativeShielded (p : Providers) (session : Nat) (log : Log) (candidate : Economics.Candidate)
    (plan : MixedShielded.Plan) (start : World) where private mk ::
  scripts : ScriptsAt p session candidate (ordinary p session log candidate plan) start
  checked : Policy.PolicyChecked
  transparent : scriptGate p candidate scripts.reply = .ok checked
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  entered : World
  exited : World
  answer : Except String (List MixedShielded.Evidence × List Json)
  wire : NU8MixedShieldedWire.runWithTrace limits p.shielded plan trace entered = .ok answer exited

@[expose] def nativeWireFailure : String → Failure
  | "limit" => .operational "shielded representation"
  | "timeout" => .operational "shielded timeout"
  | "capability" => .operational "shielded capability"
  | "unsupported" => .unsupported "shielded request"
  | "operational" => .operational "shielded provider"
  | "foreign" => .stale "shielded association"
  | "invalid" => .rejected "shielded input"
  | e => .provider ("shielded: " ++ e)

def nativeGuard (p : Providers) (plan : MixedShielded.Plan) (es : List MixedShielded.Evidence) :=
  (shieldedCheck p plan es).result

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
  unfold ordinary NU8Acceptance.collect collectWith at ran
  rcases actual_transparent ran with ⟨f,no,ret⟩ | ⟨scripts,observed,ran⟩
  · exact .inl ⟨f,no,ret⟩
  let stage : ScriptsAt p session candidate (ordinary p session log candidate plan) s := ⟨scripts,observed⟩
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
    obtain ⟨_,ran⟩ := ran
    apply Or.inr ∘ Or.inr
    obtain ⟨trace,_,_,ran⟩ := returned_bind ran
    obtain ⟨limits,_,_,ran⟩ := returned_bind ran
    split at ran
    case' isFalse => obtain ⟨_,_,_,ran⟩ := returned_bind ran
    all_goals
      obtain ⟨received,exited,wire,ran⟩ := returned_bind ran
      simp only [ordinaryEngines] at wire
      obtain ⟨rows,_,_,ran⟩ := returned_bind ran
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' neg => obtain ⟨_,_,_,ran⟩ := returned_bind ran
    all_goals
      refine ⟨⟨stage,checked,gate,limits,trace,_,exited,received,wire⟩,?_⟩
      cases received with
      | error f =>
        change result = .error (nativeWireFailure f)
        clear wire
        generalize stuck : (Except.error f : Except String (List MixedShielded.Evidence × List Json)) = x at ran
        split at ran
        all_goals
          first
          | have value := (EST.Out.ok.inj ran).1.symm
            injection stuck with same
            subst f
            apply value.trans
            first | rfl | (unfold nativeWireFailure; split <;> first | rfl | contradiction)
          | cases stuck
      | ok pair =>
        obtain ⟨es,rows⟩ := pair
        change match nativeGuard p plan es with
          | .error f => result = .error f
          | .ok () => RecoveryTail p candidate.job (ordinary p session log candidate plan) s
              (·.map fun replies => ⟨scripts.answers,scripts.old,es,replies⟩) result
        replace ran := NU8RedJubjub.skipPure ran
        by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
        case' pos => obtain ⟨_,_,_,ran⟩ := returned_bind ran
        all_goals
          obtain ⟨guard,_,observed,ran⟩ := returned_bind ran
          rw [← guard_value observed]
          cases guard with
          | error f => exact (EST.Out.ok.inj ran).1.symm
          | ok u =>
            cases u
            obtain ⟨rec,entered,_,ran⟩ := returned_bind ran
            obtain ⟨observed,exited,recovered,ran⟩ := returned_bind ran
            obtain ⟨_,_,_,ran⟩ := returned_bind ran
            obtain ⟨_,_,_,ran⟩ := returned_bind ran
            exact (EST.Out.ok.inj ran).1 ▸ RecoveryTail.returned
              ⟨rec,entered,exited,observed,recovered⟩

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
