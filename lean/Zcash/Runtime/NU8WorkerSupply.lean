module

import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8LocalBatchOwnerSupply
import all Zcash.Runtime.NU8LocalBatchSupply
public import Zcash.Runtime.NU8LocalBatchConsumers
public import Zcash.Runtime.NU8WorkerCapacity
public import Zcash.Runtime.NU8GateSupply
public import Zcash.Runtime.NU8ScriptSupply
public import Zcash.Runtime.NU8BundleSupply
public import Zcash.Runtime.NU8RecoverySupply

@[expose] public section

namespace Zcash.Runtime.NU8Capacity
open Lean Zcash.Experimental.NU8 Acceptance NU8AttemptCapacity

/-- A single initialized collector at its actual entry. Optional workers
and one-shot quotas are operating effects, not consensus assumptions. -/
structure CollectorSupply (m : Meaning) {live : World → Prop} (refs : References live) (a : Setup)
    (p : NU8Acceptance.Providers) (check : Action) (session : Nat) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) (r : Answers) (entry : World) (coins : Report.Document)
    (frames : NU8ScriptSupply.Contexts (collectorId session c) (collectorOrigin session c) c.prepared r) where
  entered : live entry
  pool : ∀ workers, p.workers = some workers →
    ∀ cap u, readLimits p workers entry = .ok cap u → live u →
      At (NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p) cap c plan))
        u (fun _ t => live t)
  report : ∀ pool u, PoolAt p session c plan entry (some pool) u → Live live pool.report
  script : NU8ScriptSupply.Inputs live a p check session c plan r entry coins
  oldReset : ∀ pool cap u v scripts, ScriptsAt a p session c plan entry pool coins cap u →
    a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap u =
      .ok (.ok scripts) v → live v → At (resetOld p scripts.old) v (fun _ t => live t)
  mixedReset : ∀ pool limits trace u,
    MixedReadAt a p check session c plan entry pool coins (script.supplied entered frames).scripts limits trace u →
    live u → At (resetMixed p plan) u (fun _ t => live t)
  rows : List Json
  bundle : NU8BundleSupply.Inputs live a p check session c plan r entry coins (script.supplied entered frames).scripts rows
  gate : NU8GateSupply.OrdinaryGate p check plan r.shielded
  recoveryModel : p.recoveryMode.mode ≠ .native →
    m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives
  recovery : NU8RecoverySupply.Services refs a p check session c plan r entry coins (script.supplied entered frames).scripts rows

/-- At each reached candidate use the concrete producer inputs. No
successful `collect`, `scripts`, `bundles`, or `recovery` invocation is an
availability premise of this construction. -/
abbrev WorkerInputs (m : Meaning) {live : World → Prop} (refs : References live) (p : NU8Acceptance.Providers)
    (check : Action) (q : Scope) (x : Prescription) (session job : Nat) (plan : MixedShielded.Plan)
    (r : Answers) (start : World) :=
  ∀ entry, Individual.Entered p start entry → ∀ (a : Setup) u, SetupReach p live q entry job a u →
    ∀ observations t, ObservationAt p check u observations t →
    ∀ c, Demanded q x c → ∀ v, CollectReached (a.backend p check session observations) q t c x.header v →
    ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
      c.prepared.proposal = .ok coins →
      ∀ frames : NU8ScriptSupply.Contexts (collectorId session c) (collectorOrigin session c) c.prepared r,
      Nonempty (CollectorSupply m refs a p check session c plan r v coins frames)

theorem WorkerInputs.delivered {m check session q x plan original r live job start}
    {p : NU8Acceptance.Providers} {refs : References live}
    (selected : NU8SelectedEvidence.Selected m p.localSapling check session q x plan p.scripts.pq.identity original r)
    (sessionWidth : session < 2 ^ 64) (jobWidth : q.input.job < 2 ^ 64)
    (inputs : WorkerInputs m refs p check q x session job plan r start) :
    WorkerCollectors live p check q x session job plan r start := by
  intro entry entered a u reached observations t setup c demand v atCollect
  obtain ⟨coins,priced⟩ := NU8GateSupply.coin_report selected.admitted.toPreparedSource demand session
  have frames := NU8ScriptSupply.reached_contexts selected.admitted demand sessionWidth jobWidth
  obtain ⟨d⟩ := inputs entry entered a u reached observations t setup c demand v atCollect coins priced frames
  let scripts := d.script.supplied d.entered frames
  obtain ⟨parent,prepared,_,source⟩ := selected.admitted.toPreparedSource.complete
  have same := source.unique demand
  subst parent
  have admitted := selected.admitted.obligations
  have recovery := NU8RecoverySupply.SourceRows.ofPrepared (p := p) (r := r.recovery)
    (Economics.prepare_sound prepared).policy (Economics.prepare_sound prepared).job
    (admitted.recoveryOwner.trans demand.job.symm)
    (model := m.recovery) (by rw [demand.job]; exact admitted.recovery) d.recoveryModel
  obtain ⟨before,after⟩ := NU8GateSupply.selected_gates selected d.gate
  exact ⟨⟨d.pool,d.report,coins,priced,scripts.scripts,scripts.scriptRows,scripts.scriptDelivery,
    scripts.scriptReadback,(fun pool cap u v => d.oldReset pool cap u v _),d.mixedReset,d.rows,
    NU8BundleSupply.delivery d.bundle,before,NU8RecoverySupply.delivery refs recovery d.recovery,after⟩⟩

open Resources.RouteCapacity

@[no_expose] def localBatchObserver (config : BatchSetup) : NU8LocalAction.Observer :=
  NU8Acceptance.actionObserver config.log

@[no_expose] def localBatchFullCheck (config : BatchSetup) (p : NU8Acceptance.Providers)
    (verify : LocalActionCheck.Checker) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck p (config.toSetup.observers p (some verify))

/-- Batch-specific operating inputs. Only the original native mode supplies
a wire exchange; selected local slots are constructed from their source
judgments, synchronized owner transitions and reached effects. -/
structure BatchCollectorSupply (m : Meaning) {live : World → Prop} (refs : References live)
    (config : BatchSetup) (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (check : Action) (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h)
    (bp : Parallel.Plan) (r : Answers) (entry : World) (coins : Report.Document) where
  pool : p.workers.isSome = true → At (NU8ParallelPool.create bp) entry (fun _ t => live t)
  script : NU8ScriptSupply.BatchInputs live config p bp r entry coins
  resetScripts : ∀ pool cap u v, BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok (NU8ScriptSupply.BatchInputs.scripts p bp r)) v → live v →
    At (resetOld p (NU8ScriptSupply.BatchInputs.scripts p bp r).old) v (fun _ t => live t)
  resetLimits : ∀ pool cap u v w z a b trace limits,
    BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok (NU8ScriptSupply.BatchInputs.scripts p bp r)) v →
    resetOld p (NU8ScriptSupply.BatchInputs.scripts p bp r).old v = .ok () w →
    config.toSetup.ScriptsLogged (NU8ScriptSupply.BatchInputs.scripts p bp r) w z →
    (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) z = .ok trace a →
    (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) a = .ok limits b → live b →
    At (resetBatch p bp) b (fun _ t => live t)
  beginOwner : ∀ pool limits trace s,
    BatchBeginAt config p bp entry pool coins (NU8ScriptSupply.BatchInputs.scripts p bp r) limits trace s →
    live s → At (batchBegin h check mode bp) s (fun out t => live t ∧ ∃ token, out = .ok token)
  nativeWire : check = none → ∀ pool limits trace token s,
    BatchWireAt config p h check mode bp entry pool coins (NU8ScriptSupply.BatchInputs.scripts p bp r)
      limits trace token s →
    BatchWireAdmission p check bp limits →
    ∀ groups, batchGroups p check bp limits = .ok groups → Funded h lock groups s → live s →
    At (batchWire config p h check token limits trace) s (fun out t =>
      live t ∧ ∃ rows, out = .ok rows ∧ BatchShieldedSource check mode bp rows)
  localWire : ∀ verify, check = some verify → ∀ pool limits trace token s,
    BatchWireAt config p h check mode bp entry pool coins (NU8ScriptSupply.BatchInputs.scripts p bp r)
      limits trace token s → live s →
    Nonempty (NU8LocalBatch.Supply live lock token mode verify p.localSapling
      (localBatchObserver config) config.localSapling limits p.shielded trace (localBatchFullCheck config p verify) s)
  recoveryModel : p.recoveryMode.mode ≠ .native →
    m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives
  recovery : NU8RecoverySupply.BatchServices refs config p h check mode bp r entry coins
    (NU8ScriptSupply.BatchInputs.scripts p bp r)
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u →
    ∀ shielded trace recoveryAt readAt logAt diagnostics t,
    BatchRecoveryAt config p h check mode bp entry (some pool) coins (NU8ScriptSupply.BatchInputs.scripts p bp r)
      shielded trace recoveryAt →
    batchRecovery p bp (some pool) trace recoveryAt = .ok (.ok r.recovery) readAt →
    (trace.get : IO (List Json)) readAt = .ok diagnostics logAt →
    logBatchRecovery config diagnostics logAt = .ok () t → live t →
    At pool.report t (fun _ next => live next)

theorem BatchCollectorSupply.localRealize {m live config p h mode lock bp r entry coins verify pool limits trace token s}
    {refs : References live}
    (d : BatchCollectorSupply m refs config p h (some verify) mode lock bp r entry coins)
    (reached : BatchWireAt config p h (some verify) mode bp entry pool coins
      (NU8ScriptSupply.BatchInputs.scripts p bp r) limits trace token s)
    (admission : BatchWireAdmission p (some verify) bp limits)
    {groups} (schedule : batchGroups p (some verify) bp limits = .ok groups)
    (funded : Funded h lock groups s) (hs : live s) :
    At (batchWire config p h (some verify) token limits trace) s (fun out t =>
      live t ∧ ∃ rows, out = .ok rows ∧ BatchShieldedSource (some verify) mode bp rows ∧
        BatchWireUse lock (some verify) mode token rows t) := by
  obtain ⟨requests,built,admitted⟩ := admission
  simp only [Option.isSome_some,↓reduceIte] at built
  have exactGroups : groups = requests.filterMap (·.group) := by
    unfold batchGroups at schedule
    simp only [built,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at schedule
    exact schedule.symm
  subst groups
  obtain ⟨io⟩ := d.localWire verify rfl pool limits trace token s reached hs
  unfold batchWire
  exact io.run (residual := NU8Acceptance.batchResidualCheck (config.toSetup.observers p (some verify)))
    hs built admitted funded.1 funded.2

theorem BatchCollectorSupply.wire {m live config p h check mode lock bp r entry coins}
    {refs : References live}
    (d : BatchCollectorSupply m refs config p h check mode lock bp r entry coins)
    (pool limits trace token s)
    (reached : BatchWireAt config p h check mode bp entry pool coins
      (NU8ScriptSupply.BatchInputs.scripts p bp r) limits trace token s)
    (admission : BatchWireAdmission p check bp limits)
    (groups) (schedule : batchGroups p check bp limits = .ok groups)
    (funded : Funded h lock groups s) (hs : live s) :
    At (batchWire config p h check token limits trace) s (fun out t =>
      live t ∧ ∃ rows, out = .ok rows ∧ BatchShieldedSource check mode bp rows) := by
  cases check with
  | none => exact d.nativeWire rfl pool limits trace token s reached admission groups schedule funded hs
  | some verify =>
    exact (d.localRealize reached admission schedule funded hs).weaken
      fun _ _ ⟨ht,rows,returned,source,_⟩ => ⟨ht,rows,returned,source⟩

abbrev BatchWorkerInputs (m : Meaning) {live : World → Prop} (refs : References live)
    (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode)
    (lock : NU8BatchOwner.LockModel h) (check : Action) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (s : World) (job : Nat) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    ∀ c, Demanded q x c →
    let b := config.backend p session h check mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ u, live u → CollectReached b.ordinary q start c x.header u →
    ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
        c.prepared.proposal = .ok coins →
      Nonempty (BatchCollectorSupply m refs config p h check mode lock bp r u coins)

theorem BatchWorkerInputs.delivered {m p h mode lock check session q x plan r live job start}
    {refs : References live}
    (source : Admitted m q x plan p.scripts.pq.identity r)
    (sessionWidth : session < 2 ^ 64) (jobWidth : q.input.job < 2 ^ 64)
    (inputs : BatchWorkerInputs m refs p h mode lock check session q x plan r start job) :
    BatchCollectors live p h mode lock check session q x plan r start job := by
  intro entry read config start configAt c demand _ _ u hu collect
  obtain ⟨coins,priced⟩ := NU8GateSupply.coin_report source.toPreparedSource demand session
  have frames := NU8ScriptSupply.reached_contexts source demand sessionWidth jobWidth
  obtain ⟨d⟩ := inputs entry read config start configAt c demand u hu collect coins priced
  obtain ⟨parent,prepared,_,original⟩ := source.toPreparedSource.complete
  have same := original.unique demand
  subst parent
  have admitted := source.obligations
  have recovery := NU8RecoverySupply.SourceRows.ofPrepared (p := p) (r := r.recovery)
    (Economics.prepare_sound prepared).policy (Economics.prepare_sound prepared).job
    (admitted.recoveryOwner.trans demand.job.symm)
    (model := m.recovery) (by rw [demand.job]; exact admitted.recovery) d.recoveryModel
  exact ⟨⟨d.pool,coins,priced,_,d.script.rows,d.script.guard hu frames,d.script.delivery frames,d.resetScripts,d.resetLimits,
    d.beginOwner,d.wire,NU8RecoverySupply.batch_delivery refs recovery d.recovery,d.report⟩⟩

/-- The selected individual worker (including the local Sapling/Action arms)
allocates its real provider rounds and mandatory observation sink. The
subeffect contract is demand-local and receives the derived transport proof;
no successful worker return is a premise. -/
theorem individual_worker_complete {m s g raw i live check session} {p : NU8Acceptance.Providers}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (sessionWidth : session < 2 ^ 64)
    (realization : ∀ trees mmr jobs original,
      Admitted m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity original →
        NU8SelectedEvidence.Realization m p.localSapling check jobs)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : NU8AttemptCapacity.ActionMode p check)
    (profile : NU8AttemptCapacity.Profile p (scope s g raw)) (effects : NU8AttemptCapacity.Effects p live) :
    ∃ trees mmr plan r, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r ∧
      ∀ job host traces record atWorld, live atWorld →
      NU8AttemptCapacity.Individual p live atWorld → WorkerRounds p live atWorld job →
      Covers host (workerNeed m s g raw i p check session job plan r) →
      NU8AttemptCapacity.RecordOutput live traces record →
      (CoveredIndividual host p check m (scope s g raw) i.block session job plan r →
        WorkerPrimitives live p check m (scope s g raw) (i.fill trees mmr) session job atWorld) →
      (CoveredIndividual host p check m (scope s g raw) i.block session job plan r →
        WorkerInputs m effects.refs p check (scope s g raw) (i.fill trees mmr) session job plan r atWorld) →
      At (NU8AttemptCapacity.selectedWorker p check session traces record (scope s g raw)) atWorld
        (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,original,canonical,prior⟩ := domain.admitted valid
  obtain ⟨r,selected⟩ := (realization _ _ _ _ prior).admitted session prior
  have source := selected.admitted
  refine ⟨trees,mmr,plan,r,canonical,source.obligations,?_⟩
  intro job host traces record atWorld liveAt individual rounds cover output primitives available
  have funded := worker_individual_covered domain source.obligations.schedule.prepared cover
  have delivered := WorkerInputs.delivered selected sessionWidth domain.generationABI (available funded)
  have run := NU8AttemptCapacity.individual_complete (traces := traces) noConflict actionMode profile effects individual rounds
    source domain.faithful domain.initialS domain.initialM valid.time (primitives funded)
    (fun entry allowed a u reached obs t observed c hit v opened =>
      Classical.choice (delivered entry allowed a u reached obs t observed c hit v opened)) output liveAt
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  exact run.weaken fun _ _ ⟨live,out,seen,post,_⟩ => ⟨live,out,seen,post,post.symm ▸ validSource⟩

end Zcash.Runtime.NU8Capacity
