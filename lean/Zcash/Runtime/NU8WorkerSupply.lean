module

import all Zcash.Runtime.NU8AttemptCapacity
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
    (plan : MixedShielded.Plan) (r : Answers) (entry : World) (coins : NU8Report.Document) where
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
    MixedReadAt a p check session c plan entry pool coins (script.supplied entered).scripts limits trace u →
    live u → At (resetMixed p plan) u (fun _ t => live t)
  rows : List Json
  bundle : NU8BundleSupply.Inputs live a p check session c plan r entry coins (script.supplied entered).scripts rows
  gate : NU8GateSupply.OrdinaryGate p check plan r.shielded
  recoveryModel : p.recoveryMode.mode ≠ .native →
    m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives
  recovery : NU8RecoverySupply.Services refs a p check session c plan r entry coins (script.supplied entered).scripts rows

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
      c.prepared.proposal = .ok coins → Nonempty (CollectorSupply m refs a p check session c plan r v coins)

theorem WorkerInputs.delivered {m check session q x plan original r live job start}
    {p : NU8Acceptance.Providers} {refs : References live}
    (selected : NU8SelectedEvidence.Selected m p.localSapling check session q x plan p.scripts.pq.identity original r)
    (inputs : WorkerInputs m refs p check q x session job plan r start) :
    WorkerCollectors live p check q x session job plan r start := by
  intro entry entered a u reached observations t setup c demand v atCollect
  obtain ⟨coins,priced⟩ := NU8GateSupply.coin_report selected.admitted.toPreparedSource demand session
  obtain ⟨d⟩ := inputs entry entered a u reached observations t setup c demand v atCollect coins priced
  let scripts := d.script.supplied d.entered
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

/-- The selected individual worker (including the local Sapling/Action arms)
allocates its real provider rounds and mandatory observation sink. The
subeffect contract is demand-local and receives the derived transport proof;
no successful worker return is a premise. -/
theorem individual_worker_complete {m s g raw i live check session} {p : NU8Acceptance.Providers}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (realization : ∀ trees mmr jobs original,
      Admitted m (scope s g raw) (i.fill trees mmr) jobs p.scripts.pq.identity original →
        NU8SelectedEvidence.Realization m p.localSapling check jobs)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : NU8AttemptCapacity.Profile p (scope s g raw)) (effects : NU8AttemptCapacity.Effects p live) :
    ∃ trees mmr plan r rows, SourceHistory.Canonical m s g raw i trees mmr ∧
      Obligations m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r ∧
      (MixedShielded.jobs plan).mapM (NU8ResourceTransport.project plan.prepared) = .ok rows ∧
      ∀ job host traces record atWorld, live atWorld →
      NU8AttemptCapacity.Individual p live atWorld → WorkerRounds p live atWorld job →
      Transport.OldCoordinates plan raw.raw.size →
      Covers host (workerNeed m s g raw i p check session job plan r rows) →
      NU8AttemptCapacity.RecordOutput live traces record →
      (CoveredWorker host p check m (scope s g raw) i.block session job plan r →
        WorkerPrimitives live p check m (scope s g raw) (i.fill trees mmr) session job atWorld) →
      (CoveredWorker host p check m (scope s g raw) i.block session job plan r →
        WorkerInputs m effects.refs p check (scope s g raw) (i.fill trees mmr) session job plan r atWorld) →
      At (NU8AttemptCapacity.selectedWorker p check session traces record (scope s g raw)) atWorld
        (fun result next => live next ∧
          ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after) := by
  obtain ⟨trees,mmr,plan,original,canonical,prior⟩ := domain.admitted valid
  obtain ⟨r,selected⟩ := (realization _ _ _ _ prior).admitted session prior
  have source := selected.admitted
  obtain ⟨rows,shape⟩ := NU8ResourceTransport.projected plan.prepared source.obligations.shielded
  refine ⟨trees,mmr,plan,r,rows,canonical,source.obligations,shape,?_⟩
  intro job host traces record atWorld liveAt individual rounds coordinates cover output primitives available
  have native := domain.native_of_coordinates source.obligations.schedule coordinates shape
  have funded := worker_covered domain source.obligations.schedule.prepared shape native cover
  have delivered := WorkerInputs.delivered selected (available funded)
  have run := NU8AttemptCapacity.individual_complete (traces := traces) noConflict noCompare profile effects individual rounds
    source domain.faithful domain.initialS domain.initialM valid.time (primitives funded)
    (fun entry allowed a u reached obs t observed c hit v opened =>
      Classical.choice (delivered entry allowed a u reached obs t observed c hit v opened)) output liveAt
  have validSource := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  exact run.weaken fun _ _ ⟨live,out,seen,post⟩ => ⟨live,out,seen,post,post.symm ▸ validSource⟩

end Zcash.Runtime.NU8Capacity
