module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8DriverWork
import all Zcash.Runtime.NU8DriverReplies
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Runtime.NU8ParallelRefinement
public import Zcash.Runtime.NU8ParallelScriptIO
public import Zcash.Runtime.NU8ParallelRecoveryIO

public section
namespace Zcash.Runtime.NU8ParallelIO
open Lean Zcash.Experimental.NU8 Acceptance NU8ParallelRefinement NU8CostIO
open NU8DriverReplies (Returns ret bindIO)

abbrev Result := Except Failure Answers
abbrev Scripts := Except NU8Transparent.CollectFailure NU8Transparent.Collected
abbrev Bundles := Except Failure (List MixedShielded.Evidence × List Json)
abbrev LocalAuthorization :=
  Zcash.Validation.Historical.SaplingGroth16.Keys × NU8RedJubjub.Observers × NU8LocalSapling.Trace

structure Context where
  providers : NU8Acceptance.Providers
  session : Nat
  log : NU8DriverWork.Log
  pool : Option NU8ParallelPool.Pool
  comparison : Option NU8RedJubjub.Observers := none
  authorization : Option LocalAuthorization := none

/-- Only the bundle engine changes with the authorization route; the
transparent and recovery engines depend solely on scheduling. -/
private def engines (u : Context) : NU8Acceptance.Engines :=
  let bundles := match u.authorization with
    | some (keys,observe,trace) => NU8LocalSapling.run u.session u.pool observe keys trace
    | none => NU8Acceptance.nativeBundles (match u.comparison with
        | some observe => NU8RedJubjub.run u.session u.pool observe
        | none => match u.pool with
          | none => NU8MixedShieldedWire.runWithTrace
          | some pool => NU8ParallelWire.shielded pool)
  match u.pool with
  | none => ⟨@NU8Transparent.collect,bundles,NU8Recovery.selected⟩
  | some pool => ⟨NU8ParallelVM.collect pool,bundles,NU8ParallelWire.recoverySelected pool⟩

def execute (u : Context) (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO Result :=
  NU8Acceptance.collectWith (engines u) u.providers u.session u.log c plan

theorem serial_execution (p session log c plan) :
    execute ⟨p,session,log,none,none,none⟩ c plan = NU8DriverWork.production p session log c plan := by
  simp only [execute,engines,NU8DriverWork.production,NU8Acceptance.ordinaryEngines]

def original (u : Context) (c : Economics.Candidate) := Json.mkObj [
  ("session",toJson u.session),("generation",toJson c.original.input.job),
  ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]

def scripts (u : Context) (c : Economics.Candidate) (cap : Nat) :=
  (engines u).scripts u.providers.scripts s!"{u.session}:{c.original.input.job}" (original u c) c.prepared cap

def bundles (u : Context) (p : MixedShielded.Plan) (k : NU8MixedShieldedWire.Limits) (log : IO.Ref (List Json)) :=
  (engines u).bundles k u.providers.shielded p log

theorem local_bundles {u : Context} {keys observe localTrace p k} {log : IO.Ref (List Json)}
    (selected : u.authorization = some (keys,observe,localTrace)) :
    bundles u p k log =
      NU8LocalSapling.run u.session u.pool observe keys localTrace k u.providers.shielded p log := by
  unfold bundles engines
  rw [selected]
  cases u.pool <;> rfl

def recover (u : Context) (c : Economics.Candidate) (log : IO.Ref (List Json)) :=
  (engines u).recovery u.providers.recoveryMode u.providers.shielded c.job log

def Emitted (x : IO α) (a : α) : Prop := ∃ before after, x before = .ok a after

def strip (r : Scripts) := r.map fun t => (t.answers,t.old)

def gate (u : Context) (c : Economics.Candidate) (a : Scripts) : Except Failure Unit := do
  let t ← a.mapError scriptError
  let _ ← (Transparent.checkLocal u.providers.scripts.legacy.script c.prepared
    u.providers.scripts.pq.identity t.answers t.old).mapError transparentError
  return ()

def shieldedVerdict (u : Context) (p : MixedShielded.Plan) (es : List MixedShielded.Evidence) :
    Except Failure Unit := (NU8Acceptance.shieldedCheck u.providers p es).result

/-- The selected replay retains the ordinary transport/error ordering; a
decoded shielded verdict can withhold access to the recovery continuation. -/
def orderedReplay (u : Context) (c : Economics.Candidate) (p : MixedShielded.Plan) (x : Observations) :
    Result :=
  let recovery := match x.bundles with
    | .error _ => x.recovery
    | .ok es => (shieldedVerdict u p es).bind fun _ => x.recovery
  replay u.providers.scripts.pq.identity c {x with recovery} u.providers.scripts.legacy.script

theorem native_shielded_verdict {u p es} (native : u.providers.recoveryMode.mode = .native) :
    shieldedVerdict u p es = .ok () := by
  simp [shieldedVerdict,NU8Acceptance.shieldedCheck,NU8Acceptance.pallasBeforeRecovery,
    NU8Acceptance.gateBeforeRecovery,native]

theorem ordered_native {u p c x} (native : u.providers.recoveryMode.mode = .native) :
    orderedReplay u c p x = replay u.providers.scripts.pq.identity c x u.providers.scripts.legacy.script := by
  cases x with
  | mk scripts bundles recovery =>
    cases bundles <;> simp [orderedReplay,native_shielded_verdict native,Except.bind]

theorem shielded_verdict_selected {u p es}
    (mode : u.providers.recoveryMode.mode ≠ .native) (jubjub : u.providers.localRedJubjub = false)
    (nativeSapling : u.providers.localSapling = none) :
    shieldedVerdict u p es =
      if u.providers.localSinsemilla || u.providers.redpallas.isSome then (RedPallas.inspect p es).result
      else (MixedShielded.finish p es).mapError mixedError := by
  simp [shieldedVerdict,NU8Acceptance.shieldedCheck,NU8Acceptance.pallasBeforeRecovery,
    NU8Acceptance.gateBeforeRecovery,bne,mode,jubjub,nativeSapling]
  split <;> rfl

private theorem shielded_return {u p es verdict}
    (h : Emitted (NU8Acceptance.checkBeforeRecovery u.providers u.log p es) verdict) :
    shieldedVerdict u p es = verdict := by
  obtain ⟨s,t,ran⟩ := h
  unfold NU8Acceptance.checkBeforeRecovery at ran
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,_,next⟩ := NU8ParallelWireIO.thenIO ran
    exact (EST.Out.ok.inj next).1
  · exact (EST.Out.ok.inj ran).1

/-- A trace consists only of actually reached IO calls. In particular a
shielded refusal has the reached shielded evidence and no recovery exchange. -/
inductive Captured (u : Context) (c : Economics.Candidate) (p : MixedShielded.Plan) :
    Nat → Option NU8MixedShieldedWire.Limits → Observations → Prop where
  | stopped {cap a e} (sa : Emitted (scripts u c cap) a) (stop : gate u c a = .error e) :
    Captured u c p cap none ⟨strip a,.error e,.error e⟩
  | refused {cap a k log e} (sa : Emitted (scripts u c cap) a) (next : gate u c a = .ok ())
      (sb : Emitted (bundles u p k log) (.error e)) :
    Captured u c p cap (some k) ⟨strip a,.error e,.error e⟩
  | shieldedRefused {cap a k log es rows e} (sa : Emitted (scripts u c cap) a)
      (next : gate u c a = .ok ()) (sb : Emitted (bundles u p k log) (.ok (es,rows)))
      (stop : shieldedVerdict u p es = .error e) :
    Captured u c p cap (some k) ⟨strip a,.ok es,.error e⟩
  | complete {cap a k log es rows trace r} (sa : Emitted (scripts u c cap) a) (next : gate u c a = .ok ())
      (sb : Emitted (bundles u p k log) (.ok (es,rows))) (checked : shieldedVerdict u p es = .ok ())
      (sr : Emitted (recover u c trace) r) :
    Captured u c p cap (some k) ⟨strip a,.ok es,r⟩

private theorem enter {x : IO α} {s : World} {f : α → IO β} {P : β → Prop}
    (next : ∀ a w, Emitted x a → Returns (f a) w P) : Returns (x >>= f) s P := by
  intro v t eq
  change EST.bind x f s = _ at eq
  cases h : x s with
  | error => simp [EST.bind,h] at eq
  | ok a w => exact next a w ⟨s,w,h⟩ v t (by simpa only [EST.bind,h] using eq)

private theorem pureIO {v : α} {s : World} {f : α → IO β} {P : β → Prop}
    (next : Returns (f v) s P) : Returns (pure v >>= f) s P := next

private def Explained (u : Context) (c : Economics.Candidate) (p : MixedShielded.Plan) (out : Result) :=
  ∃ cap k x, Captured u c p cap k x ∧ orderedReplay u c p x = out

private theorem stopped {u c p cap a e} (sa : Emitted (scripts u c cap) a) (stop : gate u c a = .error e) :
    Explained u c p (.error e) := by
  refine ⟨_,_,_,.stopped sa stop,?_⟩
  cases a with
  | error cause => cases stop; rfl
  | ok t =>
    simp only [gate,orderedReplay,replay,strip,Except.map,Except.mapError,bind,Except.bind] at stop ⊢
    split at stop <;> simp_all [pure,Except.pure]

private theorem refuse {u c p cap t k log e} (sa : Emitted (scripts u c cap) (.ok t))
    (next : gate u c (.ok t) = .ok ()) (sb : Emitted (bundles u p k log) (.error e)) :
    Explained u c p (.error e) := by
  refine ⟨_,_,_,.refused sa next sb,?_⟩
  simp only [gate,orderedReplay,replay,strip,Except.map,Except.mapError,bind,Except.bind] at next ⊢
  split at next <;> simp_all [pure,Except.pure]

private theorem blockedShielded {u c p cap t k log es rows e}
    (sa : Emitted (scripts u c cap) (.ok t)) (next : gate u c (.ok t) = .ok ())
    (sb : Emitted (bundles u p k log) (.ok (es,rows))) (stop : shieldedVerdict u p es = .error e) :
    Explained u c p (.error e) := by
  refine ⟨_,_,_,.shieldedRefused sa next sb stop,?_⟩
  simp only [gate,orderedReplay,replay,stop,strip,Except.map,Except.mapError,bind,Except.bind] at next ⊢
  split at next <;> simp_all [pure,Except.pure]

private theorem finish {u c p cap t k log es rows trace r} (sa : Emitted (scripts u c cap) (.ok t))
    (next : gate u c (.ok t) = .ok ()) (sb : Emitted (bundles u p k log) (.ok (es,rows)))
    (checked : shieldedVerdict u p es = .ok ()) (sr : Emitted (recover u c trace) r) :
    Explained u c p (r.map fun replies => ⟨t.answers,t.old,es,replies⟩) := by
  refine ⟨_,_,_,.complete sa next sb checked sr,?_⟩
  simp only [gate,orderedReplay,replay,checked,strip,Except.map,Except.mapError,bind,Except.bind] at next ⊢
  split at next <;> cases r <;> simp_all [pure,Except.pure]

private theorem factor (u : Context) (c : Economics.Candidate) (p : MixedShielded.Plan) (s : World)
    (coins : (TypedCoinReport.report s!"{u.session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal).isOk) : Returns (execute u c p) s (Explained u c p) := by
  unfold execute NU8Acceptance.collectWith NU8Acceptance.collectWithGate NU8Acceptance.withTransparent
  dsimp only
  rw [← TypedCoinReport.reportDocument_isOk] at coins
  cases h : TypedCoinReport.reportDocument s!"{u.session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal
  case error => rw [h] at coins; contradiction
  dsimp only
  refine bindIO ?_; intro _ _
  refine bindIO ?_; intro cap _
  refine enter (x := scripts u c cap) ?_; intro a _ sa
  cases a with
  | error e =>
    cases e
    case' oldResource => refine bindIO ?_; intro _ _
    all_goals exact ret (stopped sa rfl)
  | ok t =>
    dsimp only
    split
    case' isFalse => refine bindIO ?_; intro _ _
    all_goals
      refine pureIO ?_
      refine bindIO ?_; intro _ _
      split
      · rename_i ht
        apply ret
        apply stopped sa
        simp only [gate,Except.mapError,bind,Except.bind] at ht ⊢
        rw [ht]
      rename_i ht
      have next : gate u c (.ok t) = .ok () := by
        simp only [gate,Except.mapError,bind,Except.bind] at ht ⊢
        rw [ht]; rfl
      refine bindIO ?_; intro trace _
      refine bindIO ?_; intro limits _
      split
      case' isFalse => refine bindIO ?_; intro _ _
    all_goals
      refine enter (x := bundles u p limits trace) ?_; intro b _ sb
      refine bindIO ?_; intro rows _
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte]
      case' neg => refine bindIO ?_; intro _ _
    all_goals
      cases b with
      | error e => exact ret (refuse sa next sb)
      | ok pair =>
        obtain ⟨es,rs⟩ := pair
        refine pureIO ?_
        by_cases noRows : rs.isEmpty = true <;> simp only [noRows,↓reduceIte]
        case' pos => refine bindIO ?_; intro _ _
        all_goals
          refine enter (x := NU8Acceptance.checkBeforeRecovery u.providers u.log p es) ?_
          intro checked _ verdict
          have seen := shielded_return (u := u) verdict
          cases checked with
          | error e => exact ret (blockedShielded sa next sb seen)
          | ok accepted =>
            cases accepted
            refine bindIO (x := IO.mkRef ([] : List Json)) ?_; intro recLog _
            refine enter (x := recover u c recLog) ?_; intro r _ sr
            refine bindIO ?_; intro _ _
            refine bindIO ?_; intro _ _
            apply ret
            exact finish sa next sb seen sr

/-- Factor the *actual* selected collector at its actual world token. No
success of cryptography or availability of a later family is assumed. -/
theorem captured {u c p s out w}
    (coins : (TypedCoinReport.report s!"{u.session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal).isOk) (ran : execute u c p s = .ok out w) :
    ∃ cap k x, Captured u c p cap k x ∧ orderedReplay u c p x = out :=
  factor u c p s coins out w ran

/-- The factorization applies to a serial or pool-backed call. A conclusive
shielded refusal in the reached packet vector has no captured recovery. -/
theorem Captured.shielded_refusal {u c p cap k x es failure}
    (seen : Captured u c p cap k x) (packets : x.bundles = .ok es)
    (denied : shieldedVerdict u p es = .error failure) :
    x.recovery = .error failure := by
  cases seen with
  | stopped => cases packets
  | refused => cases packets
  | shieldedRefused _ _ _ stop =>
    cases packets
    cases Except.error.inj (stop.symm.trans denied)
    rfl
  | complete _ _ _ checked _ =>
    cases packets
    cases checked.symm.trans denied

theorem Captured.bundle_result {u c p cap k x}
    (seen : Captured u c p cap (some k) x) :
    ∃ log a, a.map Prod.fst = x.bundles ∧ Emitted (bundles u p k log) a := by
  cases seen with
  | refused _ _ actual => exact ⟨_,_,rfl,actual⟩
  | shieldedRefused _ _ actual _ => exact ⟨_,_,rfl,actual⟩
  | complete _ _ actual _ _ => exact ⟨_,_,rfl,actual⟩

/-- The issued waves include all joined speculative work, even when the
local collector fails and no recovery continuation is entered. -/
theorem Captured.local_issuance {u c p cap k x pool keys observe localTrace}
    (selected : u.authorization = some (keys,observe,localTrace))
    (route : u.pool = some pool) (handles : NU8ParallelPool.Handles)
    (positive : 0 < pool.plan.owner.limits.workers)
    (seen : Captured u c p cap (some k) x) :
    ∃ a : Bundles, a.map Prod.fst = x.bundles ∧
      NU8ParallelWireIO.LocalIssued pool u.session k u.providers.shielded p a := by
  obtain ⟨log,a,evidence,started⟩ := seen.bundle_result
  rw [local_bundles selected,route] at started
  obtain ⟨_,_,ran⟩ := started
  exact ⟨a,evidence,NU8ParallelWireIO.local_scheduled handles positive ran⟩

/-- Successful bundle evidence is the original result of the selected
collector, whether or not its successor reached recovery. -/
theorem Captured.bundle_entry {u c p cap quota x es}
    (seen : Captured u c p cap quota x) (packets : x.bundles = .ok es) :
    ∃ k log rows, quota = some k ∧ Emitted (bundles u p k log) (.ok (es,rows)) := by
  cases seen with
  | stopped => cases packets
  | refused => cases packets
  | shieldedRefused _ _ actual _ =>
    cases packets
    exact ⟨_,_,_,rfl,actual⟩
  | complete _ _ actual _ _ =>
    cases packets
    exact ⟨_,_,_,rfl,actual⟩

/-- A bundle-engine refusal (including a local Sapling rejection) is the
first shielded result and cannot be replaced by a recovery response. -/
theorem Captured.bundle_refusal {u c p cap k x e}
    (seen : Captured u c p cap (some k) x) (denied : x.bundles = .error e) :
    x.recovery = .error e ∧ ∃ log, Emitted (bundles u p k log) (.error e) := by
  cases seen with
  | refused _ _ actual =>
    cases denied
    exact ⟨rfl,_,actual⟩
  | shieldedRefused => cases denied
  | complete => cases denied

private theorem replay_evidence {u c p x a} (ok : orderedReplay u c p x = .ok a) :
    x.bundles = .ok a.shielded := by
  unfold orderedReplay replay at ok
  cases hs : x.scripts with
  | error e => simp only [hs,Except.mapError,bind,Except.bind] at ok; cases ok
  | ok scripts =>
    obtain ⟨scripts,old⟩ := scripts
    simp only [hs,Except.mapError,bind,Except.bind] at ok
    cases checked : Transparent.checkLocal u.providers.scripts.legacy.script c.prepared
        u.providers.scripts.pq.identity scripts old with
    | error e => simp only [checked] at ok; cases ok
    | ok accepted =>
      simp only [checked] at ok
      cases hb : x.bundles with
      | error e => simp only [hb] at ok; cases ok
      | ok es =>
        simp only [hb] at ok
        cases hv : shieldedVerdict u p es with
        | error e => simp only [hv] at ok; cases ok
        | ok yes =>
          simp only [hv] at ok
          cases hr : x.recovery with
          | error e => simp only [hr] at ok; cases ok
          | ok recovery => simp only [hr,pure,Except.pure] at ok; cases ok; rfl

/-- A successful recovery result is from the actual source-bound collector
call, and the selected shielded verdict was already successful. -/
theorem Captured.recovery_entry {u c p cap k x r}
    (seen : Captured u c p cap k x) (recovered : x.recovery = .ok r) :
    ∃ es ref, x.bundles = .ok es ∧ shieldedVerdict u p es = .ok () ∧
      Emitted (recover u c ref) (.ok r) := by
  cases seen with
  | stopped => cases recovered
  | refused => cases recovered
  | shieldedRefused => cases recovered
  | complete _ _ _ checked actual =>
    cases recovered
    exact ⟨_,_,rfl,checked,actual⟩

/-- Changing the unreached recovery result, including to a capability
failure, cannot mask an earlier reached shielded rejection. -/
theorem ordered_refusal {u c p es failure a later}
    (transparent : gate u c (.ok a) = .ok ())
    (denied : shieldedVerdict u p es = .error failure) :
    orderedReplay u c p ⟨strip (.ok a),.ok es,later⟩ = .error failure := by
  simp only [gate,orderedReplay,replay,denied,strip,Except.map,Except.mapError,bind,Except.bind] at transparent ⊢
  split at transparent <;> simp_all [pure,Except.pure]

structure Run (u : Context) (c : Economics.Candidate) (p : MixedShielded.Plan) where
  before : World
  after : World
  result : Result
  coins : (TypedCoinReport.report s!"{u.session}:{c.original.input.job}" c.prepared.request.parent
            c.prepared.proposal).isOk
  ran : execute u c p before = .ok result after

/-- Only the quotas read by the entered engines, not an outcome, are
synchronized with the plan. A transparent refusal reads no bundle quota. -/
def Run.configured (r : Run u c p) (cap : Nat) (k : NU8MixedShieldedWire.Limits) : Prop :=
  let observed := captured r.coins r.ran
  observed.choose = cap ∧ ∀ l, observed.choose_spec.choose = some l → l = k

open NU8ParallelPool

def limits (pool : Pool) : NU8MixedShieldedWire.Limits :=
  let k := pool.plan.owner.limits.shielded
  ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩

def ctx (pool : Pool) (v : NU8Acceptance.Providers) (scheduled : Bool) (log : NU8DriverWork.Log)
    (comparison : Option NU8RedJubjub.Observers := none)
    (authorization : Option LocalAuthorization := none) : Context :=
  ⟨v,pool.plan.owner.session,log,if scheduled then some pool else none,comparison,authorization⟩

def identity (pool : Pool) (c : Economics.Candidate) := s!"{pool.plan.owner.session}:{c.original.input.job}"

def realization (p : NU8Acceptance.Providers) : Parallel.Realization :=
  let pq := p.scripts.pq
  let mode := match pq.mode with
    | .native => Parallel.PQRealization.native
    | .localBonsai identity => .localBonsai identity
    | .local identity => .local identity
  ⟨p.scripts.legacy.path,pq.native,pq.lockFile,pq.build,mode,p.shielded,p.scripts.legacy.script.name⟩

def scheduledCall (v : NU8Acceptance.Providers) (session workers : Nat)
    (log : NU8DriverWork.Log) (c : Economics.Candidate) (p : MixedShielded.Plan)
    (comparison : Option NU8RedJubjub.Observers := none)
    (authorization : Option LocalAuthorization := none) :=
  NU8Acceptance.schedule v session workers log c p comparison authorization

private theorem after_cleanup {x : IO α} {cleanup : IO Unit} {s out t}
    (h : tryFinally x cleanup s = .ok out t) : ∃ w, x s = .ok out w ∧ cleanup w = .ok () t := by
  change EST.bind (tryFinally' x (fun _ => cleanup)) (EST.pure ∘ Prod.fst) s = _ at h
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at h
  cases hx : x s with
  | error e w => cases hc : cleanup w <;> simp only [hx,hc] at h <;> cases h
  | ok a w =>
    cases hc : cleanup w <;> simp only [hx,hc] at h <;> cases h
    exact ⟨w,rfl,hc⟩

private theorem created {plan pool s t} (h : create plan s = .ok pool t) :
    pool.plan = plan ∧ 0 < plan.owner.limits.workers ∧ plan.owner.limits.workers ≤ 8 := by
  unfold create at h
  split at h
  · rename_i ok
    obtain ⟨_,_,_,h⟩ := NU8ParallelWireIO.thenIO h
    obtain ⟨_,_,_,h⟩ := NU8ParallelWireIO.thenIO h
    obtain ⟨_,_,_,h⟩ := NU8ParallelWireIO.thenIO h
    cases h
    simp at ok
    exact ⟨rfl,ok⟩
  · cases h

/-- Eliminate the real scheduled wrapper, including its report finalizer,
not just a hypothetical invocation of the selected engines. -/
theorem schedule_execution {v session width log c p comparison authorization s out t}
    (coins : (TypedCoinReport.report s!"{session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal).isOk)
    (ran : scheduledCall v session width log c p comparison authorization s = .ok out t) :
    ∃ pool : Pool, pool.plan.owner.session = session ∧ pool.plan.owner.candidate = c ∧
      pool.plan.mixed = p ∧ pool.plan.owner.realization = realization v ∧
      pool.plan.owner.limits.workers = width ∧ 0 < width ∧ width ≤ 8 ∧
      ∃ r : Run (ctx pool v true log comparison authorization) c p, r.result = out := by
  unfold scheduledCall NU8Acceptance.schedule at ran
  obtain ⟨k,_,_,ran⟩ := NU8ParallelWireIO.thenIO ran
  obtain ⟨cap,_,_,ran⟩ := NU8ParallelWireIO.thenIO ran
  obtain ⟨pool,u,launched,ran⟩ := NU8ParallelWireIO.thenIO ran
  obtain ⟨plan,positive,bounded⟩ := created launched
  obtain ⟨w,body,_⟩ := after_cleanup ran
  have session_eq : pool.plan.owner.session = session := by rw [plan]; rfl
  refine ⟨pool,session_eq,by rw [plan]; rfl,by rw [plan]; rfl,by rw [plan]; rfl,by rw [plan]; rfl,
    positive,bounded,⟨u,w,out,?_,?_⟩,rfl⟩
  · simpa only [ctx,session_eq] using coins
  · unfold execute ctx engines
    simp only [session_eq,↓reduceIte]
    cases authorization with
    | none => cases comparison <;> exact body
    | some chosen =>
      obtain ⟨keys,observe,trace⟩ := chosen
      exact body

/-- A successful scheduled local collection installed the evidence from the
pool-backed local gate on this candidate's exact plan, with the selected
session, keys and observers. Neither a native Sapling verdict nor a
caller-supplied evidence list is involved in this readback. -/
theorem scheduled_local_evidence {v session width log c p keys observe localTrace s a t}
    (coins : (TypedCoinReport.report s!"{session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal).isOk)
    (ran : scheduledCall v session width log c p none (some (keys,observe,localTrace)) s = .ok (.ok a) t) :
    ∃ pool : Pool, pool.plan.owner.session = session ∧ pool.plan.owner.candidate = c ∧
      pool.plan.mixed = p ∧ pool.plan.owner.realization = realization v ∧
      pool.plan.owner.limits.workers = width ∧ 0 < width ∧ width ≤ 8 ∧
      ∃ k trace rows, Emitted (NU8LocalSapling.run session (some pool) observe keys localTrace
        k v.shielded p trace) (.ok (a.shielded,rows)) := by
  obtain ⟨pool,sessionEq,owner,plan,impl,workers,pos,bounded,run,same⟩ := schedule_execution coins ran
  obtain ⟨_,_,_,trace,out⟩ := captured run.coins run.ran
  obtain ⟨k,log,rows,_,actual⟩ := trace.bundle_entry (replay_evidence (out.trans same))
  rw [local_bundles rfl] at actual
  simp only [ctx,sessionEq,↓reduceIte] at actual
  exact ⟨pool,sessionEq,owner,plan,impl,workers,pos,bounded,k,log,rows,actual⟩

/-- The same successful scheduled result also fixes the native residual wave,
including its admitted quota, ordered slots, and completed joins. -/
theorem scheduled_local_issuance {v session width log c p keys observe localTrace s a t}
    (handles : Handles)
    (coins : (TypedCoinReport.report s!"{session}:{c.original.input.job}" c.prepared.request.parent
      c.prepared.proposal).isOk)
    (ran : scheduledCall v session width log c p none (some (keys,observe,localTrace)) s = .ok (.ok a) t) :
    ∃ pool : Pool, pool.plan.owner.session = session ∧ pool.plan.owner.candidate = c ∧
      pool.plan.mixed = p ∧ pool.plan.owner.realization = realization v ∧
      pool.plan.owner.limits.workers = width ∧ 0 < width ∧ width ≤ 8 ∧
      ∃ k rows, NU8ParallelWireIO.LocalIssued pool session k v.shielded p (.ok (a.shielded,rows)) := by
  obtain ⟨pool,sessionEq,owner,plan,impl,workers,pos,bounded,k,_,rows,_,_,actual⟩ :=
    scheduled_local_evidence coins ran
  exact ⟨pool,sessionEq,owner,plan,impl,workers,pos,bounded,k,rows,
    NU8ParallelWireIO.local_scheduled handles (workers.symm ▸ pos) actual⟩

/-- Per-input VM behavior, wire observations and availability of the owned
parallel spool. No receipt list, result store, logical cut, family equality,
or physical debit is supplied. -/
structure Environment (c : Economics.Candidate) (p : MixedShielded.Plan) where
  pool : Pool
  providers : NU8Acceptance.Providers
  owner : pool.plan.owner.candidate = c
  source : pool.plan.mixed = p
  realized : pool.plan.owner.realization = realization providers
  workers : 0 < pool.plan.owner.limits.workers ∧ pool.plan.owner.limits.workers ≤ 8
  handles : Handles
  inputs : NU8ParallelScriptIO.Inputs
  packet : Json → NU8MixedShieldedWire.Packet
  raw : NU8ParallelRecoveryIO.Raw
  serialJobs : ∀ log, NU8ParallelSerial.Fixed providers.scripts (identity pool c)
    (original (ctx pool providers false log) c) c.prepared inputs.leaves
  tasks : ∀ log, NU8ParallelScriptIO.Native providers.scripts (identity pool c)
    (original (ctx pool providers true log) c) c.prepared inputs
  transport : NU8ParallelWireIO.Transport (limits pool) providers.shielded packet
  spoolAvailable : ∀ trace, NU8ParallelWireIO.SpoolAvailable pool (limits pool) providers.shielded p trace
  oneShot : NU8ParallelRecoveryIO.Native providers.shielded c.job raw
  nativeRecovery : providers.recoveryMode = ⟨.native, none⟩

def Environment.build (e : Environment c p) := e.providers.scripts.pq.identity
abbrev Environment.script (e : Environment c p) := e.providers.scripts.legacy.script
def Environment.cap (e : Environment c p) := e.pool.plan.owner.limits.oldTranscriptBytes
def Environment.model (e : Environment c p) : Observations :=
  ⟨NU8ParallelSerial.interpret c.prepared e.build e.cap e.inputs.leaves,
    (NU8ParallelWireIO.interpret (limits e.pool) p e.packet).mapError NU8LocalSapling.wireFailure,
    NU8ParallelRecoveryIO.interpret c.job e.raw⟩

structure Execution (b : Backend Id) (other : Collect) (c : Economics.Candidate) (p : MixedShielded.Plan)
    extends Environment c p where
  beforeLog : NU8DriverWork.Log
  afterLog : NU8DriverWork.Log
  reference : Run (ctx pool providers false beforeLog) c p
  scheduled : Run (ctx pool providers true afterLog) c p
  referenceLimits : reference.configured toEnvironment.cap (limits pool)
  scheduledLimits : scheduled.configured toEnvironment.cap (limits pool)
  builds : providers.scripts.pq.identity = b.build ∧ pool.plan.owner.realization.build = b.build
  referenceAt : b.collect c p = reference.result
  scheduledAt : other c p = scheduled.result

structure Rows where
  scripts : NU8ParallelScriptIO.Physical
  bundles : List (Entry NU8ParallelWire.DiskPacket)
  recovery : List NU8ParallelRecoveryIO.Row

abbrev VMRows (e : Environment c p) (log : NU8DriverWork.Log) (x : NU8ParallelScriptIO.Physical) :=
  NU8ParallelScriptIO.Entered e.pool e.providers.scripts (identity e.pool c)
    (original (ctx e.pool e.providers true log) c) c.prepared e.cap e.inputs x

def cleared (build : Authorization.PQ.Build) (c : Economics.Candidate)
    (a : Except NU8Transparent.CollectFailure (Policy.Answers × OldScript.Transcript))
    (script : Zcash.Validation.Historical.ScriptLocal.Profile := {}) : Except Failure Unit := do
  let (answers,old) ← a.mapError scriptError
  let _ ← (Transparent.checkLocal script c.prepared build answers old).mapError transparentError
  return ()

structure Entered (e : Environment c p) (log : NU8DriverWork.Log) (rows : Rows) : Prop where
  vm : VMRows e log rows.scripts
  wire : if (cleared e.build c e.model.scripts e.script).isOk then
      NU8ParallelWireIO.Entered e.pool (limits e.pool) e.providers.shielded p e.packet rows.bundles
    else rows.bundles = []
  recovery : if (cleared e.build c e.model.scripts e.script).isOk && e.model.bundles.isOk then
      NU8ParallelRecoveryIO.Entered e.pool e.providers.shielded c.job e.raw rows.recovery
    else rows.recovery = []

private theorem script {e : Environment c p} {mode log a}
    (sa : Emitted (scripts (ctx e.pool e.providers mode log) c e.cap) a) :
    strip a = e.model.scripts ∧ (mode = true → ∃ xs, VMRows e log xs) := by
  obtain ⟨s,t,ran⟩ := sa
  cases mode with
  | false => exact ⟨NU8ParallelSerial.serial (e.serialJobs log) ran,by simp⟩
  | true =>
    obtain ⟨eq,rows⟩ := NU8ParallelScriptIO.collect e.handles e.workers.1 (e.tasks log) ran
    exact ⟨eq,fun _ => rows⟩

private theorem native_bundle_return {collect limits native p trace s a t}
    (ran : NU8Acceptance.nativeBundles collect limits native p trace s = .ok a t) :
    ∃ r w, collect limits native p trace s = .ok r w ∧
      a.map Prod.fst = (r.map Prod.fst).mapError NU8LocalSapling.wireFailure := by
  unfold NU8Acceptance.nativeBundles at ran
  obtain ⟨r,w,call,done⟩ := NU8ParallelWireIO.thenIO ran
  cases done
  exact ⟨r,_,call,by cases r <;> rfl⟩

private theorem bundle {e : Environment c p} {mode log trace a}
    (sb : Emitted (bundles (ctx e.pool e.providers mode log) p (limits e.pool) trace) a) :
    a.map Prod.fst = e.model.bundles ∧ (mode = true → ∃ rows,
      NU8ParallelWireIO.Entered e.pool (limits e.pool) e.providers.shielded p e.packet rows) := by
  obtain ⟨s,t,ran⟩ := sb
  cases mode with
  | false =>
    obtain ⟨_,_,call,eq⟩ := native_bundle_return ran
    exact ⟨eq.trans (congrArg (·.mapError NU8LocalSapling.wireFailure)
      (NU8ParallelWireIO.reference e.transport call)),Bool.noConfusion⟩
  | true =>
    obtain ⟨_,_,call,eq⟩ := native_bundle_return ran
    obtain ⟨interpreted,rows⟩ :=
      NU8ParallelWireIO.scheduled_available e.handles e.workers.1 e.transport (e.spoolAvailable trace) call
    exact ⟨eq.trans (congrArg (·.mapError NU8LocalSapling.wireFailure) interpreted),fun _ => rows⟩

private theorem default_recovery (exe : String) :
    NU8Recovery.selected ⟨.native, none⟩ exe = NU8Recovery.collect exe := by
  funext j log
  simp [NU8Recovery.selected]

private theorem single {e : Environment c p} {mode log trace r}
    (sr : Emitted (recover (ctx e.pool e.providers mode log) c trace) r) :
    r = e.model.recovery ∧ (mode = true → ∃ rows,
      NU8ParallelRecoveryIO.Entered e.pool e.providers.shielded c.job e.raw rows) := by
  obtain ⟨s,t,ran⟩ := sr
  unfold recover at ran
  cases mode with
  | false =>
    change NU8Recovery.selected e.providers.recoveryMode e.providers.shielded c.job trace s = _ at ran
    rw [e.nativeRecovery,default_recovery] at ran
    exact ⟨NU8ParallelRecoveryIO.reference e.oneShot ran,by simp⟩
  | true =>
    change NU8ParallelWire.recoverySelected e.pool e.providers.recoveryMode e.providers.shielded c.job trace s = _ at ran
    rw [e.nativeRecovery, NU8ParallelWire.recoverySelected, default_recovery] at ran
    obtain ⟨eq,rows⟩ := NU8ParallelRecoveryIO.scheduled e.oneShot e.handles e.workers.1 ran
    exact ⟨eq,fun _ => rows⟩

private theorem check_gate {e : Environment c p} {mode log a}
    (same : strip a = e.model.scripts) :
    cleared e.build c e.model.scripts e.script = gate (ctx e.pool e.providers mode log) c a := by
  rw [← same]
  cases a <;> rfl

private theorem blocked {x : Observations} {build c failure script}
    (stop : cleared build c x.scripts script = .error failure) : replay build c x script = .error failure := by
  unfold cleared at stop
  unfold replay
  cases h : x.scripts with
  | error e => rw [h] at stop; cases stop; rfl
  | ok pair =>
    obtain ⟨answers,old⟩ := pair
    simp only [h,bind,Except.bind,Except.mapError] at stop ⊢
    split at stop <;> simp_all [pure,Except.pure]

set_option maxHeartbeats 1000000 in
private theorem interpret_trace {e : Environment c p} {mode log cap l x}
    (trace : Captured (ctx e.pool e.providers mode log) c p cap l x)
    (readCap : cap = e.cap) (quota : ∀ k, l = some k → k = limits e.pool) :
    replay e.build c x e.script = replay e.build c e.model e.script ∧ (mode = true → ∃ rows, Entered e log rows) := by
  subst cap
  cases trace with
  | stopped sa stop =>
    obtain ⟨a,rows⟩ := script (e := e) sa
    have denied := (check_gate a).trans stop
    refine ⟨?_,fun on => ?_⟩
    · rw [blocked denied]
      apply blocked
      simp only [a]; exact denied
    · obtain ⟨xs,v⟩ := rows on
      exact ⟨⟨xs,[],[]⟩,v,by rw [denied]; rfl,by rw [denied]; rfl⟩
  | refused sa next sb =>
    obtain ⟨a,rows⟩ := script (e := e) sa
    have passed := (check_gate a).trans next
    cases quota _ rfl
    obtain ⟨w,issued⟩ := bundle (e := e) sb
    change Except.error _ = e.model.bundles at w
    refine ⟨?_,fun on => ?_⟩
    · simp only [replay,a,← w]; rfl
    · obtain ⟨xs,v⟩ := rows on
      obtain ⟨ys,b⟩ := issued on
      exact ⟨⟨xs,ys,[]⟩,v,by rw [passed]; exact b,by rw [passed,← w]; rfl⟩
  | shieldedRefused _ _ _ denied =>
    rw [native_shielded_verdict (congrArg NU8Recovery.Selection.mode e.nativeRecovery)] at denied
    contradiction
  | complete sa next sb _ sr =>
    obtain ⟨a,rows⟩ := script (e := e) sa
    have passed := (check_gate a).trans next
    cases quota _ rfl
    obtain ⟨w,issued⟩ := bundle (e := e) sb
    change Except.ok _ = e.model.bundles at w
    obtain ⟨o,finished⟩ := single (e := e) sr
    refine ⟨?_,fun on => ?_⟩
    · simp only [replay,a,← w,← o]
    · obtain ⟨xs,v⟩ := rows on
      obtain ⟨ys,b⟩ := issued on
      obtain ⟨zs,recov⟩ := finished on
      exact ⟨⟨xs,ys,zs⟩,v,by rw [passed]; exact b,by rw [passed,← w]; exact recov⟩

private theorem reconstruct {e : Environment c p} {mode log}
    (r : Run (ctx e.pool e.providers mode log) c p) (config : r.configured e.cap (limits e.pool)) :
    r.result = replay e.build c e.model e.script ∧ (mode = true → ∃ rows, Entered e log rows) := by
  obtain ⟨trace,eq⟩ := (captured r.coins r.ran).choose_spec.choose_spec.choose_spec
  rw [← eq, ordered_native (congrArg NU8Recovery.Selection.mode e.nativeRecovery)]
  exact interpret_trace (e := e) trace config.1 config.2

theorem reconstruction (r : Execution b other c p) :
    other c p = b.collect c p ∧ ∃ rows, Entered r.toEnvironment r.afterLog rows := by
  have ref := reconstruct (e := r.toEnvironment) r.reference r.referenceLimits
  have par := reconstruct (e := r.toEnvironment) r.scheduled r.scheduledLimits
  exact ⟨r.scheduledAt.trans (par.1.trans (ref.1.symm.trans r.referenceAt.symm)),par.2 rfl⟩

theorem run_view {b q other} (h : ∀ c w, AtDemand q b c w → Nonempty (Execution b other c w.plan)) :
    RunView b q other := by
  constructor
  intro c w atCut
  obtain ⟨r⟩ := h c w atCut
  exact (reconstruction r).1

theorem accepted {m q b other out}
    (calls : ∀ c w, AtDemand q b c w → Nonempty (Execution b other c w.plan))
    (prior : Fidelity m q.before) (truth : Faithful m q b)
    (ok : validateM (m := Id) {b with collect := other} q = .ok out) :
    Source m q out.after := accepted_source (run_view calls) prior truth ok

end Zcash.Runtime.NU8ParallelIO
