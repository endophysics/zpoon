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

@[expose] def scriptFailure : NU8Transparent.CollectFailure → Failure
  | .oldResource e | .operational e => .operational e
  | .provider e => .provider e
  | .oldPlan _ => .provider "old script collection"

/-- The exact transparent-phase stop, before the batch wire was entered. -/
inductive PrefixStop (engine : ScriptEngine) (p : Providers) (session : Nat)
    (candidate : Economics.Candidate) : Failure → Prop
  | coin (refused : TypedCoinReport.report s!"{session}:{candidate.original.input.job}"
      candidate.prepared.request.parent candidate.prepared.proposal = .error e) :
      PrefixStop engine p session candidate (.operational "coin observation")
  | scripts (refused : engine p.scripts s!"{session}:{candidate.original.input.job}"
      (Json.mkObj [("session",toJson session),("generation",toJson candidate.original.input.job),
        ("block",.str candidate.prepared.block.headerId.displayHex),
        ("fingerprint",.str candidate.prepared.block.fingerprint.displayHex)])
      candidate.prepared cap s = .ok (.error error) t) :
      PrefixStop engine p session candidate (scriptFailure error)
  | gate {scripts : NU8Transparent.Collected} (refused : (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
      scripts.answers scripts.old).mapError transparentError = .error f) :
      PrefixStop engine p session candidate f

/-- Raw script family reply passed by `withTransparent` to the reached
native or audited shielded stage. Only its prescribed request is interpreted. -/
def ScriptsObserved (engine : ScriptEngine) (p : Providers) (session : Nat)
    (candidate : Economics.Candidate) (scripts : NU8Transparent.Collected) : Prop :=
  ∃ cap s t, engine p.scripts s!"{session}:{candidate.original.input.job}"
    (Json.mkObj [("session",toJson session),("generation",toJson candidate.original.input.job),
      ("block",.str candidate.prepared.block.headerId.displayHex),
      ("fingerprint",.str candidate.prepared.block.fingerprint.displayHex)])
    candidate.prepared cap s = .ok (.ok scripts) t

private theorem actual_transparent {p : Providers} {engine : Engines} {session log candidate}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {s t result}
    (ran : withTransparent engine p session log candidate next s = .ok result t) :
    (∃ (f : Failure), PrefixStop engine.scripts p session candidate f ∧ result = .error f) ∨
    ∃ collected entered checked,
      ScriptsObserved engine.scripts p session candidate collected ∧
      (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
        collected.answers collected.old).mapError transparentError = .ok checked ∧
      next collected entered = .ok result t := by
  unfold withTransparent at ran
  dsimp only at ran
  cases coins : TypedCoinReport.report s!"{session}:{candidate.original.input.job}"
      candidate.prepared.request.parent candidate.prepared.proposal with
  | error e => simp only [coins] at ran; exact .inl ⟨_,.coin coins,(EST.Out.ok.inj ran).1.symm⟩
  | ok rows =>
    simp only [coins] at ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨_,_,_,ran⟩ := returned_bind ran
    obtain ⟨scripts,_,exchanged,ran⟩ := returned_bind ran
    cases scripts with
    | error e =>
      cases e
      case' oldResource => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals exact Or.inl ⟨_,.scripts exchanged,(EST.Out.ok.inj ran).1.symm⟩
    | ok scripts =>
      by_cases empty : scripts.old.records.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' neg => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals
        replace ran := NU8RedJubjub.skipPure ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        cases gate : (Transparent.checkLocal p.scripts.legacy.script candidate.prepared p.scripts.pq.identity
            scripts.answers scripts.old).mapError transparentError with
        | error f =>
          simp only [gate] at ran
          exact .inl ⟨_,.gate gate,(EST.Out.ok.inj ran).1.symm⟩
        | ok paid =>
          simp only [gate] at ran
          exact .inr ⟨_,_,_,⟨_,_,_,exchanged⟩,gate,ran⟩

@[expose] def BatchTail (p : Providers) (plan : Parallel.Plan) (scripts : NU8Transparent.Collected)
    (res : Except Failure (Batch.Answers plan)) :
    Except Failure (List (Batch.Reply plan)) → Prop
  | .error f => res = .error f
  | .ok rows => ∃ (ref : IO.Ref (List Json)) (atWorld afterWorld : World)
      (observed : Except Failure Economics.Replies),
      NU8Recovery.selected p.recoveryMode p.shielded plan.owner.candidate.job ref atWorld =
        .ok observed afterWorld ∧
      res = observed.map fun replies => ⟨scripts.answers,scripts.old,rows,replies⟩

/-- Once a configured batch collector reaches the wire, the final collector
result is the wire refusal or the recovery result on exactly those rows. -/
structure ActiveBatch (p : Providers) (h : NU8BatchOwner.Handle) (plan : Parallel.Plan)
    (res : Except Failure (Batch.Answers plan)) where
  scripts : NU8Transparent.Collected
  observed : ScriptsObserved (@NU8Transparent.collect) p plan.owner.session plan.owner.candidate scripts
  checked : Policy.PolicyChecked
  transparent : (Transparent.checkLocal p.scripts.legacy.script plan.owner.candidate.prepared p.scripts.pq.identity
    scripts.answers scripts.old).mapError transparentError = .ok checked
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  full : NU8BatchWire.ExtraCheck
  residual : NU8BatchWire.ExtraCheck
  wireAt : World
  wireDone : World
  wireResult : Except Failure (List (Batch.Reply plan))
  wire : NU8BatchWire.run h live limits p.shielded trace full residual wireAt = .ok wireResult wireDone
  tail : BatchTail p plan scripts res wireResult

private theorem finish_batch {p : Providers} {h : NU8BatchOwner.Handle} {log observe lifetime plan}
    {s t result} (serial : p.workers = none)
    (ran : collectBatch p h log observe lifetime plan s = .ok result t) :
    (∃ f, PrefixStop (@NU8Transparent.collect) p plan.owner.session plan.owner.candidate f ∧ result = .error f) ∨
      Nonempty (ActiveBatch p h plan result) := by
  simp only [collectBatch,serial] at ran
  rcases actual_transparent ran with refused | ⟨scripts,entered,checked,saw,gate,ran⟩
  · exact .inl refused
  · apply Or.inr
    obtain ⟨trace,_,_,ran⟩ := returned_bind ran
    obtain ⟨limits,_,_,ran⟩ := returned_bind ran
    split at ran
    case' isFalse => obtain ⟨_,_,_,ran⟩ := returned_bind ran
    all_goals
      obtain ⟨live,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,wireAt,_,ran⟩ := returned_bind ran
      obtain ⟨wireResult,wireDone,wire,ran⟩ := returned_bind ran
      obtain ⟨logged,_,_,ran⟩ := returned_bind ran
      refine ⟨⟨scripts,saw,checked,gate,live,limits,trace,_,_,wireAt,wireDone,wireResult,wire,?_⟩⟩
      cases wireResult with
      | error f =>
        by_cases empty : logged.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
        · exact (EST.Out.ok.inj ran).1.symm
        · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
          exact (EST.Out.ok.inj ran).1.symm
      | ok rows =>
        obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
        replace ran := NU8RedJubjub.skipPure ran
        obtain ⟨ref,atWorld,_,ran⟩ := returned_bind ran
        obtain ⟨observed,afterWorld,recover,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        obtain ⟨_,_,_,ran⟩ := returned_bind ran
        exact ⟨ref,atWorld,afterWorld,observed,recover,(EST.Out.ok.inj ran).1.symm⟩

theorem batch_reached {p : Providers} {h : NU8BatchOwner.Handle} {c : BatchCollector p h} {plan s t result}
    (serial : p.workers = none) (ran : c.run plan s = .ok result t) :
    (∃ f, PrefixStop (@NU8Transparent.collect) p plan.owner.session plan.owner.candidate f ∧ result = .error f) ∨
      Nonempty (ActiveBatch p h plan result) :=
  finish_batch serial ran

/-- Extract the actual native shielded and recovery exchanges on the serial
route, including the original prepared candidate and its typed schedule. -/
theorem ordinary_inputs {p : Providers} {session log candidate plan s t a}
    (ran : ordinary p session log candidate plan s = .ok (.ok a) t) :
    (∃ limits ref ws wt rows,
      NU8MixedShieldedWire.runWithTrace limits p.shielded plan ref ws = .ok (.ok (a.shielded,rows)) wt) ∧
    NU8RedJubjub.EnteredRecovery (NU8Recovery.selected p.recoveryMode p.shielded) candidate (.ok a) :=
  let observed := NU8RedJubjub.collectWith_reached
    (run := NU8Acceptance.ordinaryEngines) ran
  ⟨observed.1 a rfl,observed.2.1⟩

theorem ordinary_scripts {p : Providers} {session log candidate plan s t a}
    (ran : ordinary p session log candidate plan s = .ok (.ok a) t) :
    ∃ scripts, ScriptsObserved (@NU8Transparent.collect) p session candidate scripts ∧
      a.scripts = scripts.answers ∧ a.old = scripts.old := by
  unfold ordinary NU8Acceptance.collect collectWith at ran
  rcases actual_transparent ran with ⟨f,_,no⟩ | ⟨scripts,entered,checked,source,gate,ran⟩
  · cases no
  obtain ⟨trace,_,_,ran⟩ := returned_bind ran
  obtain ⟨limits,_,_,ran⟩ := returned_bind ran
  split at ran
  case' isFalse => obtain ⟨_,_,_,ran⟩ := returned_bind ran
  all_goals
    obtain ⟨received,_,_,ran⟩ := returned_bind ran
    obtain ⟨rows,_,_,ran⟩ := returned_bind ran
    by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
    case' neg => obtain ⟨_,_,_,ran⟩ := returned_bind ran
  all_goals
    cases received with
    | error f =>
      generalize stuck : (Except.error f : Except String (List MixedShielded.Evidence × List Json)) = x at ran
      split at ran <;> first | cases ran | cases stuck
    | ok pair =>
      obtain ⟨es,rows⟩ := pair
      replace ran := NU8RedJubjub.skipPure ran
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ran
      case' pos => obtain ⟨_,_,_,ran⟩ := returned_bind ran
      all_goals
        obtain ⟨guard,_,_,ran⟩ := returned_bind ran
        cases guard with
        | error f => cases ran
        | ok u =>
          cases u
          replace ran := NU8RedJubjub.skipPure ran
          obtain ⟨recovered,_,_,ran⟩ := returned_bind ran
          obtain ⟨_,_,_,ran⟩ := returned_bind ran
          obtain ⟨_,_,_,ran⟩ := returned_bind ran
          cases recovered with
          | error f => cases ran
          | ok recovery =>
            cases ran
            exact ⟨scripts,source,rfl,rfl⟩

/-- The wrapper either forwarded the native/recovery refusal unchanged,
or inspected exactly the native answers. It cannot replace those answers
or recover authorization after a local refusal. -/
theorem local_returned {p : Providers} {session log observe candidate plan s t actual}
    (ran : localOrdinary p session log observe candidate plan s = .ok actual t) :
    (∃ next f, ordinary p session log candidate plan s = .ok (.error f) next ∧ actual = .error f) ∨
    ∃ next a, ordinary p session log candidate plan s = .ok (.ok a) next ∧
      actual = (RedPallas.inspect plan a.shielded).result.map (fun _ => a) := by
  unfold localOrdinary RedPallas.collect at ran
  obtain ⟨answer,next,entered,ran⟩ := returned_bind ran
  cases answer with
  | error f => exact .inl ⟨next,f,entered,(EST.Out.ok.inj ran).1.symm⟩
  | ok a =>
    obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
    exact .inr ⟨next,a,entered,(EST.Out.ok.inj ran).1.symm⟩

end Zcash.Runtime.NU8StrictCollector
