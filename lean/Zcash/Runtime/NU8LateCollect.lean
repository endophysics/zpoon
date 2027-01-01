module

public import Zcash.Runtime.NU8LateChecks
public import Zcash.Runtime.NU8LateJoin
public import Zcash.Runtime.NU8LateRecoveryWorker
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8AttemptCapacity

/-- The selected collector's scope frame and transparent event collection.
    Returning these transcripts is not a verdict: the ordinary finalizer
    still checks the V7/PQ/old Script source order and readback. -/
structure CollectorOpening (live : World → Prop) (a : Setup) (p : Providers) (check : Action)
    (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan) (entry : World) where
  coins : Report.Document
  coinReport : TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
    c.prepared.proposal = .ok coins
  scripts : NU8Transparent.Collected
  scriptDelivery : ∀ pool cap s, ScriptsAt a p session c plan entry pool coins cap s → live s →
    At (a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap) s
      (fun r t => r = .ok scripts ∧ live t)
  oldReset : ∀ pool cap u v, ScriptsAt a p session c plan entry pool coins cap u →
    a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap u = .ok (.ok scripts) v →
    live v → At (resetOld p scripts.old) v (fun _ t => live t)
  pool : ∀ workers, p.workers = some workers → ∀ cap u, readLimits p workers entry = .ok cap u → live u →
    At (NU8ParallelPool.create (Parallel.Plan.ofPrepared session (Setup.realization p) cap c plan))
      u (fun _ t => live t)
  report : ∀ pool u, PoolAt p session c plan entry (some pool) u → Live live pool.report

abbrev scriptDecision (p : Providers) (c : Economics.Candidate) (scripts : NU8Transparent.Collected) :=
  (Transparent.checkLocal p.scripts.legacy.script c.prepared p.scripts.pq.identity scripts.answers scripts.old).mapError
    transparentError

inductive LateBundleTail {live a p check session c plan entry}
    (openAt : CollectorOpening live a p check session c plan entry) : Failure → Prop where
  | bundle (localAction : check = some verify)
      (bundle : ∀ pool limits trace u,
        BundleAt a p check session c plan entry pool openAt.coins openAt.scripts limits trace u → live u →
          OrdinaryBundleRefusal live a p verify session plan pool limits why) :
      LateBundleTail openAt why
  | recovery (localAction : ∃ verify, check = some verify)
      (bundle : ∀ pool limits trace u,
        BundleAt a p check session c plan entry pool openAt.coins openAt.scripts limits trace u → live u →
          At (a.bundles p check session pool limits plan trace) u (fun out t => out = .ok rows ∧ live t))
      (authorized : Setup.preGate p check session plan rows.1 = .ok ())
      (prepared : Economics.PreparedFrom Digest.sha q c)
      (source : LateRecovery.Refuses c.job i stop)
      (selected : p.recoveryMode.mode = .lean)
      (lane : ∀ pool trace u, RecoveryAt a p check session c plan entry pool openAt.coins openAt.scripts rows trace u →
        live u → RecoveryLane live p c.job pool) :
      LateBundleTail openAt (noteFailure i stop)

/-- Only the next reached component can fail here. The original source
    decision is separate from the real IO acts that delivered its inputs. -/
inductive OrdinaryCollectorStop {live a p check session c plan entry}
    (openAt : CollectorOpening live a p check session c plan entry) : Failure → Prop where
  | script (invalid : LateTransparent.Refuses LateAuthority.transparent c.prepared p.scripts.pq.identity openAt.scripts.answers
        openAt.scripts.old why)
      (readback : Transparent.scriptCheck p.scripts.legacy.script openAt.scripts.answers openAt.scripts.old = true) :
      OrdinaryCollectorStop openAt why
  | tail (transparent : scriptDecision p c openAt.scripts = .ok charged)
      (reset : ∀ pool limits trace u,
        MixedReadAt a p check session c plan entry pool openAt.coins openAt.scripts limits trace u → live u →
          At (resetMixed p plan) u (fun _ t => live t))
      (stops : LateBundleTail openAt why) : OrdinaryCollectorStop openAt why

set_option maxHeartbeats 600000 in
private theorem OrdinaryCollectorStop.body {live a p check session c plan entry why}
    {o : CollectorOpening live a p check session c plan entry} (stop : OrdinaryCollectorStop o why)
    (refs : References live) (writes : SetupWrites refs a)
    (pool : Option NU8ParallelPool.Pool) {body : World} (poolAt : PoolAt p session c plan entry pool body)
    (initial : live body) :
    At (NU8Acceptance.collectWithGate (a.engines p check session pool) p session a.log
      (a.gate p check session) c plan) body (fun result t => result = .error why ∧ live t) := by
  unfold NU8Acceptance.collectWithGate NU8Acceptance.withTransparent
  have coin := o.coinReport
  unfold collectorId at coin
  simp only [coin]
  have scopeLog : At (NU8Acceptance.logScope a.log (collectorOrigin session c) c o.coins) body
      (fun _ t => live t) := by
    unfold NU8Acceptance.logScope NU8Acceptance.Log.document
    exact (refs.modify _ _ writes.documents body initial).bind fun _ t ht => refs.modify _ _ writes.fields t ht
  apply (At.capture scopeLog).bind
  intro ⟨⟩ t ⟨logged,ht⟩
  apply (At.capture (refs.read p.oldTranscriptLimit t ht)).bind
  intro cap u ⟨read,hu⟩
  have observed : ScriptsAt a p session c plan entry pool o.coins cap u := ⟨body,t,poolAt,logged,read⟩
  apply (At.capture (o.scriptDelivery pool cap u observed hu)).bind
  intro result v ⟨delivered,association,hv⟩
  subst result
  simp only [pure_bind,join_when,join_unless]
  apply (At.capture (o.oldReset pool cap u v observed delivered hv)).bind
  intro ⟨⟩ w ⟨resetDone,hw⟩
  rw [io_pure_bind]
  have emit : At (NU8Acceptance.logTransparent a.log o.scripts) w (fun _ t => live t) := by
    unfold NU8Acceptance.logTransparent NU8Acceptance.Log.document
    exact (refs.modify _ _ writes.documents w hw).bind fun _ t ht => refs.modify _ _ writes.fields t ht
  apply (At.capture emit).bind
  intro ⟨⟩ z ⟨scriptLogged,hz⟩
  cases stop with
  | script bad readback =>
    rw [bad.checkLocal readback]
    exact At.pure ⟨rfl,hz⟩
  | tail transparent reset stops =>
    unfold scriptDecision at transparent
    rw [transparent]
    apply (At.capture (refs.alloc ([] : List Json) z hz)).bind
    intro trace a₁ ⟨allocated,h₁⟩
    apply (At.capture (refs.read p.shieldedLimits a₁ h₁)).bind
    intro limits a₂ ⟨limitsRead,h₂⟩
    try simp only [join_unless]
    have mixedRead : MixedReadAt a p check session c plan entry pool o.coins o.scripts limits trace a₂ :=
      ⟨cap,_,v,w,z,a₁,observed,delivered,resetDone,scriptLogged,allocated,limitsRead⟩
    apply (At.capture (reset pool limits trace a₂ mixedRead h₂)).bind
    intro ⟨⟩ a₃ ⟨limitsReset,h₃⟩
    have bundleAt : BundleAt a p check session c plan entry pool o.coins o.scripts limits trace a₃ :=
      ⟨cap,_,v,w,z,a₁,a₂,observed,delivered,resetDone,scriptLogged,allocated,limitsRead,limitsReset⟩
    have note (rows : List Json) (s : World) (hs : live s) : At (noteBuffered a.log rows) s (fun _ t => live t) := by
      unfold noteBuffered
      split <;> first | exact refs.modify _ _ writes.fields s hs | exact At.pure hs
    cases stops with
    | bundle selected bundle =>
      subst check
      apply ((bundle pool limits trace a₃ bundleAt h₃).deliver refs writes a₃ h₃).bind
      intro answer a₄ ⟨refused,h₄⟩
      subst answer
      apply (refs.read trace a₄ h₄).bind
      intro rows a₅ h₅
      try simp only [pure_bind,join_when,join_unless]
      apply (note rows a₅ h₅).bind
      intro _ _ ht
      exact At.pure ⟨rfl,ht⟩
    | recovery localAction bundle authorized prepared source selected lane =>
      rename_i rows q index stop
      have gate : Service live (a.gate p check session plan rows.1) (.ok ()) := by
        obtain ⟨verify,rfl⟩ := localAction
        simp only [Setup.preGate] at authorized
        simp only [Setup.gate,authorized]
        exact Service.pure _ _
      apply (At.capture (bundle pool limits trace a₃ bundleAt h₃)).bind
      intro out a₄ ⟨ranBundle,accepted,h₄⟩
      subst out
      apply (At.capture (refs.read trace a₄ h₄)).bind
      intro observed a₅ ⟨buffered,h₅⟩
      try simp only [pure_bind,join_when,join_unless]
      apply (At.capture (note observed a₅ h₅)).bind
      intro ⟨⟩ a₆ ⟨bufferLogged,h₆⟩
      try simp only [io_pure_bind,join_when,join_unless]
      have emptyLog : At (noteEmpty a.log rows.2) a₆ (fun _ t => live t) := by
        unfold noteEmpty
        split <;> first | exact refs.modify _ _ writes.fields a₆ h₆ | exact At.pure h₆
      apply (At.capture emptyLog).bind
      intro ⟨⟩ a₇ ⟨emptyLogged,h₇⟩
      apply (At.capture (gate a₇ h₇)).bind
      intro verdict a₈ ⟨ranGate,passed,h₈⟩
      subst verdict
      apply (At.capture (refs.allocOwned ([] : List Json) a₈ h₈)).bind
      intro recoveryTrace a₉ ⟨opened,owned,h₉⟩
      have recoveryAt : RecoveryAt a p check session c plan entry pool o.coins o.scripts rows recoveryTrace a₉ :=
        ⟨limits,trace,a₃,a₄,observed,a₅,a₆,a₇,a₈,bundleAt,ranBundle,buffered,bufferLogged,emptyLogged,ranGate,opened⟩
      have recovery := (lane pool recoveryTrace a₉ recoveryAt h₉).refuses prepared source selected refs recoveryTrace owned h₉
      have engine : selectedRecovery p pool c.job recoveryTrace = a.recovery p check session pool c recoveryTrace := by
        cases pool <;> rfl
      rw [engine] at recovery
      apply recovery.bind
      intro recovered a₁₀ ⟨refused,h₁₀⟩
      subst recovered
      io_ref refs at a₁₀ using h₁₀; intro _ a₁₁ h₁₁
      apply (refs.modify _ _ writes.fields a₁₁ h₁₁).bind
      intro _ a₁₂ h₁₂
      exact At.pure ⟨rfl,h₁₂⟩

/-- Both production collectors share the same source-order decision. In
    pooled mode we run the real pool report finalizer on the refusal path. -/
theorem OrdinaryCollectorStop.realize {live a p verify session c plan entry why rows}
    {o : CollectorOpening live a p (some verify) session c plan entry} (stop : OrdinaryCollectorStop o why)
    (refs : References live) (writes : SetupWrites refs a) (initial : live entry) :
    At ((a.backend p (some verify) session rows).collect c plan) entry
      (fun result t => result = .error why ∧ live t) := by
  have use : At (a.workerCollector p (some verify) session c plan) entry
      (fun result t => result = .error why ∧ live t) := by
    rw [a.workerCollector_eq]
    unfold Setup.collector
    cases workers : p.workers with
    | none => exact stop.body refs writes none (.serial workers) initial
    | some n =>
      have limits : At (readLimits p n) entry (fun _ t => live t) := by
        unfold readLimits NU8Acceptance.planLimits
        io_ref refs at entry using initial; intro _ u hu
        io_ref refs at u using hu; intro _ v hv
        exact At.pure hv
      apply (At.capture limits).bind
      intro cap u ⟨read,hu⟩
      apply (At.capture (o.pool n workers cap u read hu)).bind
      intro pool v ⟨opened,hv⟩
      have atPool : PoolAt p session c plan entry (some pool) v := .parallel workers read opened
      apply at_finally (stop.body refs writes (some pool) atPool hv)
      intro result w ⟨same,hw⟩
      apply (o.report pool v atPool w hw).bind
      intro _ z hz
      exact (refs.modify _ _ writes.fields z hz).weaken fun _ _ alive => ⟨same,alive⟩
  have base : At ((a.base p (some verify) session).collect c plan) entry
      (fun result t => result = .error why ∧ live t) := by
    unfold Setup.base
    split <;> exact use
  have early : Setup.earlyGate p (some verify) = true := by simp [Setup.earlyGate]
  simp only [Setup.backend,early,↓reduceIte,Setup.actionTree]
  split <;> exact base

end Zcash.Runtime.NU8AcceptanceSession
