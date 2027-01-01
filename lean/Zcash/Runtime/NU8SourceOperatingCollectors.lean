module

public import Zcash.Runtime.NU8SourceOperatingPrimitive
public import Zcash.Runtime.NU8SourceOperatingBundle
public import Zcash.Runtime.NU8SourceOperatingBatch
import all Zcash.Runtime.NU8WorkerSupply
import all Zcash.Runtime.NU8RecoverySupply
import all Zcash.Runtime.NU8ScriptSupply
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open NU8ScriptSupply (Waves WaveSource)
open NU8BundleSupply.ParallelSupply (WaveFiles)

/-- The selected Script lane shares the source computations. Channels here
are a fault-reference operation or reached parallel scheduling effects. -/
inductive ScriptHost (live : World → Prop) (p : NU8Acceptance.Providers)
    (id : String) (origin : Json) (prepared : Policy.Prepared) (r : Answers)
    (reached : NU8ParallelPool.Pool → Nat → World → Prop) where
  | serial (selected : p.workers = none) (clearFault : NU8AttemptCapacity.Live live p.scripts.legacy.takeFailure)
  | parallel (selected : p.workers.isSome = true)
      (waves : ∀ pool cap s, reached pool cap s → Waves live pool p.scripts id origin prepared r cap)

private def scriptInputs {live a p check session c plan r entry coins m q x}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x plan p.scripts.pq.identity r) (candidate : Demanded q x c)
    (io : ScriptHost live p (collectorId session c) (collectorOrigin session c) c.prepared r
      (fun pool cap s => ScriptsAt a p session c plan entry (some pool) coins cap s))
    (quota : NU8ScriptSupply.Quota a p session c plan r entry coins) :
    NU8ScriptSupply.Inputs live a p (some check) session c plan r entry coins := by
  refine ⟨?_,quota⟩
  cases io with
  | serial serial clear =>
    refine .serial serial ?_
    rw [candidate.prepared]
    exact scriptTurns profile concrete source clear
  | parallel parallel waves =>
    refine .parallel parallel ?_ waves
    rw [candidate.prepared]
    exact waveSource profile concrete source

private def batchScriptInputs {live cfg p check bp r entry coins m q x}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x bp.mixed p.scripts.pq.identity r) (candidate : Demanded q x bp.owner.candidate)
    (io : ScriptHost live p (collectorId bp.owner.session bp.owner.candidate)
      (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r
      (fun pool cap s => BatchScriptAt cfg p bp entry (some pool) coins cap s))
    (quota : ∀ pool cap s, BatchScriptAt cfg p bp entry pool coins cap s → cap = 0 ∨ NU8ScriptSupply.oldNeed r.old ≤ cap) :
    NU8ScriptSupply.BatchInputs live cfg p bp r entry coins := by
  refine ⟨?_,quota⟩
  cases io with
  | serial serial clear =>
    refine .serial serial ?_
    rw [candidate.prepared]
    exact scriptTurns profile concrete source clear
  | parallel parallel waves =>
    refine .parallel parallel ?_ waves
    rw [candidate.prepared]
    exact waveSource profile concrete source

/-- Concrete ordinary collector effects, indexed by its independently
specified Script transcript and the exact demanded coins. No shielded or
recovery result, encoded request list, or postgate is supplied. -/
structure OrdinaryHost {live : World → Prop} (refs : References live) (a : Setup) (p : NU8Acceptance.Providers)
    (check : LocalActionCheck.Checker) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (r : Answers) (entry : World) (coins : Report.Document) where
  entered : live entry
  pool : ∀ workers, p.workers = some workers → ∀ cap u, readLimits p workers entry = .ok cap u → live u →
    At (NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p) cap c plan))
      u (fun _ t => live t)
  report : ∀ pool u, PoolAt p session c plan entry (some pool) u → Live live pool.report
  script : ScriptHost live p (collectorId session c) (collectorOrigin session c) c.prepared r
    (fun pool cap s => ScriptsAt a p session c plan entry (some pool) coins cap s)
  quota : NU8ScriptSupply.Quota a p session c plan r entry coins
  oldReset : ∀ pool cap u v scripts, ScriptsAt a p session c plan entry pool coins cap u →
    a.scripts p (some check) session pool (collectorId session c) (collectorOrigin session c) c cap u =
      .ok (.ok scripts) v → live v → At (resetOld p scripts.old) v (fun _ t => live t)
  mixedReset : ∀ pool limits trace u scripts,
    MixedReadAt a p (some check) session c plan entry pool coins scripts limits trace u → live u →
    At (resetMixed p plan) u (fun _ t => live t)
  serialSinks : ∀ limits trace s scripts,
    BundleAt a p (some check) session c plan entry none coins scripts limits trace s → BundleSinks live a trace
  parallelSinks : ∀ pool limits trace s scripts,
    BundleAt a p (some check) session c plan entry (some pool) coins scripts limits trace s →
    ∃ wave : WaveFiles live pool limits p.shielded [] [], ∀ dir, BundleSinks (wave.owns dir) a trace
  recoveryTrace : ∀ pool trace s scripts,
    RecoveryAt a p (some check) session c plan entry pool coins scripts (r.shielded,[]) trace s →
    live s → refs.owns trace
  recoveryPool : ∀ pool trace s scripts,
    RecoveryAt a p (some check) session c plan entry (some pool) coins scripts (r.shielded,[]) trace s →
    live s → NU8RecoverySupply.PoolIO live p pool c.job

@[no_expose] noncomputable def OrdinaryHost.supply {live a p check session c plan r entry coins m q x original}
    {refs : References live} (io : OrdinaryHost refs a p check session c plan r entry coins)
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r) (candidate : Demanded q x c)
    (frames : NU8ScriptSupply.Contexts (collectorId session c) (collectorOrigin session c) c.prepared r) :
    CollectorSupply m refs a p (some check) session c plan r entry coins frames := by
  let script := scriptInputs profile concrete selected.admitted.obligations candidate io.script io.quota
  refine ⟨io.entered,io.pool,io.report,script,io.oldReset,?_,[],?_,.local_action _ _ _ _,fun _ => concrete.recovery,?_⟩
  · intro pool limits trace u reached alive
    exact io.mixedReset pool limits trace u _ reached alive
  · exact bundleInputs profile selected (fun _ _ _ h => io.serialSinks _ _ _ _ h)
      (fun _ _ _ _ h => io.parallelSinks _ _ _ _ _ h)
  · refine ⟨?_,?_,?_⟩
    · intro pool trace s here alive
      exact io.recoveryTrace pool trace s _ here alive
    · intro pool trace s here alive
      exact fun notLocal _ => False.elim (notLocal profile.recovery_eq)
    · intro pool trace s here alive
      exact io.recoveryPool pool trace s _ here alive

/-- Supply only the actual reached ordinary collector's refs/pool effects.
Its constructor derives the source's Script, both shielded slots and Lean
recovery, with no `collect` or `scripts` success as a host obligation. -/
theorem workerInputs {m q x plan original r p check session job start live} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (reached : ∀ entry, Individual.Entered p start entry → ∀ a u, SetupReach p live q entry job a u →
      ∀ obs t, ObservationAt p (some check) u obs t → ∀ c, Demanded q x c →
      ∀ v, CollectReached (a.backend p (some check) session obs) q t c x.header v →
      ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
        c.prepared.proposal = .ok coins → Nonempty (OrdinaryHost refs a p check session c plan r v coins)) :
    WorkerInputs m refs p (some check) q x session job plan r start := by
  intro entry entered a u setup obs t observations c demand v atCollect coins atCoins frames
  obtain ⟨io⟩ := reached entry entered a u setup obs t observations c demand v atCollect coins atCoins
  exact ⟨io.supply profile concrete selected demand frames⟩

/-- Enabled-collector host effects at the positions the real collector
reaches. The source group and all native-wire impossibility cases are
constructed by `supply`; the installed token's synchronization and entropy
stay with the actual owner. -/
structure BatchHost {live : World → Prop} (refs : References live) (config : BatchSetup)
    (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (check : LocalActionCheck.Checker)
    (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h)
    (bp : Parallel.Plan) (r : Answers) (entry : World) (coins : Report.Document) where
  pool : p.workers.isSome = true → At (NU8ParallelPool.create bp) entry (fun _ t => live t)
  script : ScriptHost live p (collectorId bp.owner.session bp.owner.candidate)
    (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r
    (fun pool cap s => BatchScriptAt config p bp entry (some pool) coins cap s)
  quota : ∀ pool cap s, BatchScriptAt config p bp entry pool coins cap s →
    cap = 0 ∨ NU8ScriptSupply.oldNeed r.old ≤ cap
  resetScripts : ∀ pool cap u v scripts, BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok scripts) v → live v →
    At (resetOld p scripts.old) v (fun _ t => live t)
  resetLimits : ∀ pool cap u v w z a b trace limits scripts,
    BatchScriptAt config p bp entry pool coins cap u →
    batchScript p bp pool cap u = .ok (.ok scripts) v → resetOld p scripts.old v = .ok () w →
    config.toSetup.ScriptsLogged scripts w z → (IO.mkRef ([] : List Json) : IO (IO.Ref (List Json))) z = .ok trace a →
    (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) a = .ok limits b → live b →
    At (resetBatch p bp) b (fun _ t => live t)
  beginOwner : ∀ pool limits trace s scripts,
    BatchBeginAt config p bp entry pool coins scripts limits trace s → live s →
    At (batchBegin h (some check) mode bp) s (fun out t => live t ∧ ∃ token, out = .ok token)
  wire : ∀ pool limits trace token s scripts,
    BatchWireAt config p h (some check) mode bp entry pool coins scripts limits trace token s → live s →
    Nonempty (BatchWireEffects live lock token mode (localBatchObserver config) config.localSapling s)
  recoveryTrace : ∀ pool shielded trace s scripts,
    BatchRecoveryAt config p h (some check) mode bp entry pool coins scripts shielded trace s →
    live s → refs.owns trace
  recoveryPool : ∀ pool shielded trace s scripts,
    BatchRecoveryAt config p h (some check) mode bp entry (some pool) coins scripts shielded trace s →
    live s → NU8RecoverySupply.PoolIO live p pool bp.owner.candidate.job
  report : ∀ pool u, BatchPoolAt p bp entry (some pool) u →
    ∀ shielded trace recoveryAt readAt logAt diagnostics t scripts,
    BatchRecoveryAt config p h (some check) mode bp entry (some pool) coins scripts shielded trace recoveryAt →
    batchRecovery p bp (some pool) trace recoveryAt = .ok (.ok r.recovery) readAt →
    (trace.get : IO (List Json)) readAt = .ok diagnostics logAt →
    logBatchRecovery config diagnostics logAt = .ok () t → live t → At pool.report t (fun _ next => live next)

@[no_expose] noncomputable def BatchHost.supply {live config p h check mode lock bp r entry coins m q x}
    {refs : References live} (io : BatchHost refs config p h check mode lock bp r entry coins)
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Obligations m q x bp.mixed p.scripts.pq.identity r)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) bp.mixed)
    (candidate : Demanded q x bp.owner.candidate) :
    BatchCollectorSupply m refs config p h (some check) mode lock bp r entry coins := by
  refine ⟨io.pool,batchScriptInputs profile concrete source candidate io.script io.quota,?_,?_,?_,?_,?_,
    fun _ => concrete.recovery,?_,?_⟩
  · intro pool cap u v reached ran alive
    exact io.resetScripts pool cap u v _ reached ran alive
  · intro pool cap u v w z a b trace limits reached ran reset logged created read alive
    exact io.resetLimits pool cap u v w z a b trace limits _ reached ran reset logged created read alive
  · intro pool limits trace s reached alive
    exact io.beginOwner pool limits trace s _ reached alive
  · intro native
    cases native
  · intro verify chosen pool limits trace token s reached alive
    cases Option.some.inj chosen
    obtain ⟨wire⟩ := io.wire pool limits trace token s _ reached alive
    exact ⟨wire.supply profile realization⟩
  · refine ⟨?_,?_,?_⟩
    · intro pool rows trace s here alive
      exact io.recoveryTrace pool rows trace s _ here alive
    · intro pool rows trace s here alive
      exact fun notLocal _ => False.elim (notLocal profile.recovery_eq)
    · intro pool rows trace s here alive
      exact io.recoveryPool pool rows trace s _ here alive
  · intro pool u entered shielded trace recoveryAt readAt logAt diagnostics t reached ran read log alive
    exact io.report pool u entered shielded trace recoveryAt readAt logAt diagnostics t _ reached ran read log alive

/-- Enabled and strict-audit collectors use the same source realizations.
Only the owner operations, phases and reachable IO turns differ. -/
theorem batchWorkerInputs {m q x plan r p h check session job start live mode lock} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (source : Admitted m q x plan p.scripts.pq.identity r)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) plan)
    (reached : ∀ entry, NU8BatchOwner.mode h start = .ok (some mode) entry →
      ∀ cfg setup, BatchSetup.Reached cfg p live q entry job setup → ∀ c, Demanded q x c →
      let b := cfg.backend p session h (some check) mode
      let bp := Parallel.Plan.ofPrepared session (Setup.realization p) cfg.limits c plan
      ∀ u, live u → CollectReached b.ordinary q setup c x.header u →
      ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
        c.prepared.proposal = .ok coins → Nonempty (BatchHost refs cfg p h check mode lock bp r u coins)) :
    BatchWorkerInputs m refs p h mode lock (some check) session q x plan r start job := by
  intro entry read cfg setup formed c demand b bp u alive collect coins price
  obtain ⟨io⟩ := reached entry read cfg setup formed c demand u alive collect coins price
  exact ⟨io.supply profile concrete source.obligations realization demand⟩

end Zcash.Runtime.NU8SourceOperating
