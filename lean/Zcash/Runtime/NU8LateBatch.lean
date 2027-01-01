module

public import Zcash.Runtime.NU8LateCollect
public import Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.NU8LateChargesWire
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalBatchSlots
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8AttemptCapacity
open Parallel.SpendBatch (Mode)

/-- The selected observer and native callbacks in the ordinary/batch wire
    prefix. A local refusal does not execute the later residual callback. -/
@[no_expose] def batchActionObserver (config : BatchSetup) : NU8LocalAction.Observer :=
  NU8Acceptance.actionObserver config.log

@[no_expose] def batchLateFull (config : BatchSetup) (p : Providers) (verify : ActionCheck) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck p (config.toSetup.observers p (some verify))

@[no_expose] def batchLateResidual (config : BatchSetup) (p : Providers) (verify : ActionCheck) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (config.toSetup.observers p (some verify))

/-- Entered through the original header/plan and the real successful Script
    phase. Any native or local operations that issued work before this wire
    refusal have already happened on the same live owner. -/
structure BatchCollectorRefusal (live : World → Prop) (config : BatchSetup) (p : Providers)
    (h : NU8BatchOwner.Handle) (verify : ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (entry : World) (why : Failure) : Prop where
  reached : ∃ pool coins scripts limits trace token t charged reqs target u z observed,
    let sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed
    let observe := batchActionObserver config
    TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins ∧
    scriptDecision p bp.owner.candidate scripts = .ok charged ∧
    BatchWireAt config p h (some verify) mode bp entry pool coins scripts limits trace token t ∧
    NU8BatchWire.localRequestsFor bp limits sapling.isSome = .ok reqs ∧
    NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true ∧
    NU8BatchWire.BeforeLocal h token limits p.shielded trace (batchLateFull config p verify)
      (batchLateResidual config p verify) sapling verify observe target reqs 0 #[] #[] t u ∧
    target.packet = none ∧
    NU8BatchWire.LocalRowTrace h token verify observe sapling target u z (.error why) observed ∧ live z
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u → Live live pool.report

private theorem localRowExecutes {h : NU8BatchOwner.Handle} {token : NU8BatchOwner.Token bp}
    {verify observe sapling target s t result calls}
    (recorded : NU8BatchWire.LocalRowTrace h token verify observe sapling target s t result calls) :
    NU8LocalBatch.selectedVisit h token verify observe sapling target s = .ok result t := by
  unfold NU8LocalBatch.selectedVisit NU8BatchWire.visitLocalAction
  cases recorded with
  | individual covered slot checked =>
    simp only [covered,↓reduceIte,slot,NU8BatchWire.localVisit]
    exact bind_run checked rfl
  | sapling uncovered chosen checked =>
    simp only [uncovered,Bool.false_eq_true,↓reduceIte,chosen,NU8BatchWire.localVisit]
    exact bind_run checked rfl
  | schedule uncovered absent => simp only [uncovered,Bool.false_eq_true,↓reduceIte,absent] <;> rfl
  | owned call covered slot tail =>
    simp only [covered,↓reduceIte,slot]
    apply bind_run call.returned
    generalize call.result = decision at tail ⊢
    cases tail with
    | ownerRefused logged => exact bind_run logged rfl
    | rejected checked => exact bind_run checked rfl
    | joinRefused checked joined logged =>
      apply bind_run checked
      simp only [NU8BatchWire.localJoined] at joined
      simp only [joined]
      exact bind_run logged rfl
    | accepted checked joined logged =>
      apply bind_run checked
      simp only [NU8BatchWire.localJoined] at joined
      simp only [joined]
      exact bind_run logged rfl

private theorem follow {a : IO α} {k : α → IO β} {s t x P} (ran : a s = .ok x t)
    (tail : At (k x) t P) : At (a >>= k) s P := by
  obtain ⟨result,finish,done,post⟩ := tail
  exact ⟨result,finish,bind_run ran done,post⟩

private theorem batchScriptPrefix {live : World → Prop} {config : BatchSetup} {p : Providers} {bp : Parallel.Plan}
    {pool coins scripts cap body scope scriptAt readReset resetAt logs}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {why : Failure}
    (coin : TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
       bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins)
    (scopeLogged : config.toSetup.ScopeLogged bp.owner.session bp.owner.candidate coins body scope)
    (capRead : (p.oldTranscriptLimit.get : IO Nat) scope = .ok cap scriptAt)
    (scriptDone : batchScript p bp pool cap scriptAt = .ok (.ok scripts) readReset)
    (resetDone : resetOld p scripts.old readReset = .ok () resetAt)
    (scriptLogged : config.toSetup.ScriptsLogged scripts resetAt logs)
    (tail : At (match scriptDecision p bp.owner.candidate scripts with
      | .error e => pure (.error e)
      | .ok _ => next scripts) logs (fun result t => result = .error why ∧ live t)) :
    At (NU8Acceptance.withTransparent (batchEngines pool) p bp.owner.session config.log bp.owner.candidate next) body
      (fun result t => result = .error why ∧ live t) := by
  unfold NU8Acceptance.withTransparent
  unfold collectorId at coin
  simp only [coin]
  unfold Setup.ScopeLogged at scopeLogged
  apply follow scopeLogged
  apply follow capRead
  have engine : batchScript p bp pool cap = (batchEngines pool).scripts p.scripts
      (collectorId bp.owner.session bp.owner.candidate) (collectorOrigin bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared cap := by cases pool <;> rfl
  rw [engine] at scriptDone
  unfold collectorId at scriptDone
  apply follow scriptDone
  simp only [join_unless]
  apply follow resetDone
  rw [io_pure_bind]
  apply follow scriptLogged
  exact tail

private theorem finishCollector {live config p h verify mode bp entry why session pool body}
    (refs : References live) (own : config.Owns refs)
    (opening : BatchPoolAt p bp entry pool body)
    (core : At (batchUse config p h (some verify) mode bp pool) body
      (fun result t => result = .error why ∧ live t))
    (report : ∀ pool u, BatchPoolAt p bp entry (some pool) u → Live live pool.report) :
    At ((config.backend p session h (some verify) mode).collect bp) entry
      (fun result t => result = .error why ∧ live t) := by
  rw [batchUse_eq]
  cases opening with
  | serial selected => simpa only [selected] using core
  | parallel selected opened =>
    cases workers : p.workers with
    | none => simp [workers] at selected
    | some n =>
      simp only [workers]
      apply follow opened
      apply at_finally core
      intro result t ⟨refused,ht⟩
      apply (report _ body (.parallel selected opened) t ht).bind
      intro _ u hu
      exact (refs.modify _ _ own.1 u hu).weaken fun _ _ alive => ⟨refused,alive⟩

/-- Only the stages actually reached before transparent authorization
    stops. The transcript contains Script/PQ events, not a provider verdict
    on the block or a batch-wire response. -/
structure BatchScriptRefusal (live : World → Prop) (config : BatchSetup) (p : Providers)
    (bp : Parallel.Plan) (entry : World) (why : Failure) : Prop where
  reached : ∃ pool coins cap scripts scriptAt readReset resetAt logs,
    TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins ∧
    BatchScriptAt config p bp entry pool coins cap scriptAt ∧
    batchScript p bp pool cap scriptAt = .ok (.ok scripts) readReset ∧
    resetOld p scripts.old readReset = .ok () resetAt ∧
    config.toSetup.ScriptsLogged scripts resetAt logs ∧
    LateTransparent.Refuses LateAuthority.transparent bp.owner.candidate.prepared
      p.scripts.pq.identity scripts.answers scripts.old why ∧
    Transparent.scriptCheck p.scripts.legacy.script scripts.answers scripts.old = true ∧ live logs
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u → Live live pool.report

/-- Replays the original failing Script/PQ occurrence, then returns before
    trace allocation for the shielded wire, before the owner begin and before
    writing lifetime hooks. A pooled Script invocation still emits its
    ordinary pool report. -/
theorem BatchScriptRefusal.realize {live config p h verify mode bp entry why session}
    (stop : BatchScriptRefusal live config p bp entry why)
    (refs : References live) (own : config.Owns refs) :
    At ((config.backend p session h (some verify) mode).collect bp) entry
      (fun result t => result = .error why ∧ live t) := by
  obtain ⟨pool,coins,cap,scripts,scriptAt,readReset,resetAt,logs,coin,entered,scriptDone,resetDone,logged,
    invalid,readback,alive⟩ := stop.reached
  obtain ⟨body,scope,opening,scopeLogged,capRead⟩ := entered.reached
  apply finishCollector refs own opening _ stop.report
  unfold batchUse
  apply batchScriptPrefix coin scopeLogged capRead scriptDone resetDone logged
  have refused : scriptDecision p bp.owner.candidate scripts = .error why := invalid.checkLocal readback
  rw [refused]
  exact At.pure ⟨rfl,alive⟩

private theorem failedBatchLive {live config p h verify mode} {bp : Parallel.Plan}
    {pool scripts trace limits} {token : NU8BatchOwner.Token bp} {install start why}
    (refs : References live) (own : config.Owns refs)
    (installed : config.Installed h token install start)
    (wire : At (batchWire config p h (some verify) token limits trace) start
      (fun result t => result = .error why ∧ live t)) :
    At (batchLive config p h (some verify) mode pool scripts trace limits token) install
      (fun result t => result = .error why ∧ live t) := by
  unfold batchLive
  apply follow installed
  simp only [io_bind_assoc]
  apply wire.bind
  intro result wireDone ⟨refused,hw⟩
  subst result
  simp only [Except.bind,io_pure_bind]
  apply (refs.read trace wireDone hw).bind
  intro rows s hs
  have noted : At (if rows.isEmpty then pure () else logBatchRows config rows) s (fun _ t => live t) := by
    split
    · exact At.pure hs
    · exact refs.modify _ _ own.1 s hs
  apply noted.bind
  intro _ _ done
  exact At.pure ⟨rfl,done⟩

set_option maxHeartbeats 600000 in
private theorem collectorPrefix {live config p h verify mode} {bp : Parallel.Plan} {entry why session}
    {pool coins scripts limits trace beginAt installedAt charged} {token : NU8BatchOwner.Token bp}
    (refs : References live) (own : config.Owns refs)
    (coin : TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
       bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins)
    (transparent : scriptDecision p bp.owner.candidate scripts = .ok charged)
    (reached : BatchBeginAt config p bp entry pool coins scripts limits trace beginAt)
    (began : batchBegin h (some verify) mode bp beginAt = .ok (.ok token) installedAt)
    (tail : At (batchLive config p h (some verify) mode pool scripts trace limits token) installedAt
      (fun result t => result = .error why ∧ live t))
    (report : ∀ pool u, BatchPoolAt p bp entry (some pool) u → Live live pool.report) :
    At ((config.backend p session h (some verify) mode).collect bp) entry
      (fun result t => result = .error why ∧ live t) := by
  obtain ⟨cap,scriptAt,readReset,logs,allocAt,readAt,scriptStart,scriptDone,resetAt,
    resetDone,scriptLogged,allocated,limitRead,limitReset⟩ := reached.reached
  obtain ⟨body,afterScope,opening,scopeLogged,capRead⟩ := scriptStart.reached
  apply finishCollector refs own opening _ report
  unfold batchUse
  apply batchScriptPrefix coin scopeLogged capRead scriptDone resetDone scriptLogged
  rw [transparent]
  apply follow allocated
  apply follow limitRead
  apply follow limitReset
  apply follow began
  exact tail

/-- A stopped wire result flows through the actual collector finalizer; it
    cannot be replaced by an invented later recovery or a publication. -/
theorem BatchCollectorRefusal.realize {live config p h verify mode bp entry why session}
    (stop : BatchCollectorRefusal live config p h verify mode bp entry why)
    (refs : References live) (own : config.Owns refs) :
    At ((config.backend p session h (some verify) mode).collect bp) entry
      (fun result t => result = .error why ∧ live t) := by
  obtain ⟨pool,coins,scripts,limits,trace,token,started,charged,reqs,target,u,z,observed,
    coin,transparent,reached,built,admission,before,localSlot,recorded,alive⟩ := stop.reached
  obtain ⟨returned,_⟩ := before.run_refuses built admission localSlot (localRowExecutes recorded) recorded
  have ran : batchWire config p h (some verify) token limits trace started = .ok (.error why) z := by
    simpa only [batchWire,batchLateFull,batchLateResidual,selectedSaplingGate,batchActionObserver] using returned
  obtain ⟨beginAt,installedAt,reached,began,installed⟩ := reached.reached
  exact collectorPrefix refs own coin transparent reached began
    (failedBatchLive refs own installed ⟨.error why,z,ran,rfl,alive⟩) stop.report

/-- A completed shielded prefix (including any real reservations or
    conditional certificates) is followed by local recovery of the original
    selected coinbase. The recovery task may stop without refunding it. -/
structure BatchRecoveryRefusal (live : World → Prop) {refs : References live} (config : BatchSetup) (p : Providers)
    (h : NU8BatchOwner.Handle) (verify : ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (entry : World) (i : Nat) (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop) : Prop where
  source : LateRecovery.Refuses bp.owner.candidate.job i stop
  localMode : p.recoveryMode.mode = .lean
  reached : ∃ pool coins scripts rows trace t charged,
    TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins ∧
    scriptDecision p bp.owner.candidate scripts = .ok charged ∧
    BatchRecoveryAt config p h (some verify) mode bp entry pool coins scripts rows trace t ∧
    live t ∧ RecoveryLane live p bp.owner.candidate.job pool
  traceWritable : ∀ pool coins scripts rows trace t,
    BatchRecoveryAt config p h (some verify) mode bp entry pool coins scripts rows trace t → refs.owns trace
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u → Live live pool.report

set_option maxHeartbeats 600000 in
theorem BatchRecoveryRefusal.realize {q live config p h verify mode bp entry i stop session refs}
    (source : BatchRecoveryRefusal (refs := refs) live config p h verify mode bp entry i stop)
    (prepared : Economics.PreparedFrom Digest.sha q bp.owner.candidate) (own : config.Owns refs) :
    At ((config.backend p session h (some verify) mode).collect bp) entry
      (fun result t => result = .error (noteFailure i stop) ∧ live t) := by
  obtain ⟨pool,coins,scripts,rows,trace,entered,charged,coin,transparent,reached,alive,lane⟩ := source.reached
  have owned := source.traceWritable pool coins scripts rows trace entered reached
  obtain ⟨limits,mixedTrace,token,start,done,docs,read,logged,wireAt,wire,shielded,diagnostics,wrote,allocated⟩ :=
    reached.reached
  obtain ⟨beginAt,installedAt,ready,began,installed⟩ := wireAt.reached
  refine collectorPrefix refs own coin transparent ready began ?_ source.report
  unfold batchLive
  apply follow installed
  simp only [io_bind_assoc]
  apply follow wire
  simp only [Except.bind,shielded.gate rfl,Except.map,io_pure_bind]
  apply follow diagnostics
  apply follow wrote
  apply follow allocated
  have recovery := lane.refuses prepared source.source source.localMode refs trace owned alive
  have engine : selectedRecovery p pool bp.owner.candidate.job trace = batchRecovery p bp pool trace := by
    cases pool <;> rfl
  rw [engine] at recovery
  apply recovery.bind
  intro result next ⟨failed,hl⟩
  subst result
  apply (refs.read trace next hl).bind
  intro rows s hs
  apply (refs.modify _ _ own.1 s hs).bind
  intro _ t ht
  exact At.pure ⟨rfl,ht⟩

end Zcash.Runtime.NU8AcceptanceSession
