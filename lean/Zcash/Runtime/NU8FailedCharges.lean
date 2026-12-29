module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Runtime.NU8WorkerLedger
public import Zcash.Runtime.NU8BatchWireTrace

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch ShieldedState

private abbrev Output (α : Type) := EST.Out IO.Error IO.RealWorld α
private def exit (result : Output α) : World := match result with
  | .ok _ w | .error _ w => w

@[expose] def Passive (d : Deployment) (action : IO α) : Prop :=
  ∀ u, (d.lock.state u).Continues (d.lock.state (match action u with
    | .ok _ w | .error _ w => w))

def workerFull (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck d.providers (config.observe d.providers)

def workerResidual (d : Deployment) (config : Configuration) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (config.observe d.providers)

/-- The selected collector's actual wire call, before interpreting any of its
owner callbacks. Keeping both worlds accommodates subsequent worker failure. -/
structure FailedWireCall (d : Deployment) where
  plan : Parallel.Plan
  token : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  log : IO.Ref (List Json)
  config : Configuration
  start : World
  finish : World
  result : Except Failure (List (Batch.Reply plan))
  returned : NU8BatchWire.run d.handle token limits d.providers.shielded log
    (workerFull d config) (workerResidual d config) start = .ok result finish

/-- The gaps between reached wire calls consist of legal owner steps, not
assumed preservation of any command-local charge. -/
inductive WireTimeline (d : Deployment) : World → List (FailedWireCall d) → World → Prop where
  | passive : (d.lock.state u).Continues (d.lock.state v) → WireTimeline d u [] v
  | wire (c : FailedWireCall d) : WireTimeline d u calls c.start → (d.lock.state c.finish).Continues (d.lock.state v) →
      WireTimeline d u (calls ++ [c]) v

private theorem WireTimeline.after {d : Deployment} {calls : List (FailedWireCall d)} (a : WireTimeline d u calls v)
    (b : (d.lock.state v).Continues (d.lock.state w)) : WireTimeline d u calls w := by
  cases a with
  | passive past => exact .passive (past.trans b)
  | wire call past future => exact .wire call past (future.trans b)

private theorem WireTimeline.append {d : Deployment} {xs ys : List (FailedWireCall d)} (a : WireTimeline d u xs v)
    (b : WireTimeline d v ys w) : WireTimeline d u (xs ++ ys) w := by
  induction b with
  | passive more => simpa only [List.append_nil] using a.after more
  | wire call previous future ih => simpa only [List.append_assoc] using WireTimeline.wire call ih future

-- Use a data witness rather than choosing an arbitrary list compatible with
-- the endpoints: a reached `Tracks.wire` contributes exactly one call.
private def Tracks (d : Deployment) (action : IO α) : Type :=
  ∀ u, {calls : List (FailedWireCall d) // WireTimeline d u calls (exit (action u))}

private def Tracks.passive (h : Passive d x) : Tracks d x := fun u => ⟨[], .passive (h u)⟩

private def Tracks.pure {a : α} : Tracks d (pure a : IO α) :=
  fun _ => ⟨[], .passive .same⟩

private def Tracks.skip {a : α} {f : α → IO β} (tail : Tracks d (f a)) :
    Tracks d ((Pure.pure a : IO α) >>= f) := tail

private def Tracks.bindReached {x : IO α} {f : α → IO β} (first : Tracks d x)
    (rest : ∀ a u v, x u = .ok a v → {calls // WireTimeline d v calls (exit (f a v))}) :
    Tracks d (x >>= f) := by
  intro u
  obtain ⟨calls, first⟩ := first u
  change {calls // WireTimeline d u calls (exit (EST.bind x f u))}
  cases eq : x u with
  | error e v => exact ⟨calls, by simp only [EST.bind, eq, exit] at *; exact first⟩
  | ok a v =>
    obtain ⟨tail, last⟩ := rest a u v eq
    simp only [EST.bind, eq, exit] at first ⊢
    exact ⟨calls ++ tail, first.append last⟩

private def Tracks.bind {x : IO α} {f : α → IO β} (first : Tracks d x)
    (rest : ∀ a, Tracks d (f a)) : Tracks d (x >>= f) :=
  first.bindReached fun a _ v _ => rest a v

private def Tracks.catch {x : IO α} {f : IO.Error → IO α} (first : Tracks d x)
    (rest : ∀ e, Tracks d (f e)) : Tracks d (try x catch e => f e) := by
  intro u
  obtain ⟨calls, first⟩ := first u
  change {calls // WireTimeline d u calls (exit (EST.tryCatch x f u))}
  cases eq : x u with
  | ok a v => exact ⟨calls, by simp only [EST.tryCatch, eq, exit] at *; exact first⟩
  | error e v =>
    obtain ⟨tail,last⟩ := rest e v
    simp only [EST.tryCatch, eq, exit] at first ⊢
    exact ⟨calls ++ tail, first.append last⟩

set_option linter.auxLemma false in
private def Tracks.finally {x : IO α} {cleanup : IO β} (first : Tracks d x)
    (last : Tracks d cleanup) : Tracks d (tryFinally x cleanup) := by
  apply Tracks.bind (x := MonadFinally.tryFinally' x (fun _ => cleanup)) _ (fun _ => Tracks.pure)
  intro u
  obtain ⟨calls, first⟩ := first u
  simp only [MonadFinally.tryFinally', instMonadFinallyEIO._aux_1]
  cases eq : x u <;> simp only [eq, exit] at first ⊢
  all_goals
    rename_i value w
    obtain ⟨tail, done⟩ := last w
    cases hx : cleanup w <;> simp only [hx, exit] at done ⊢
    all_goals exact ⟨calls ++ tail, first.append done⟩

/-- Interpretation of a fresh worker-local lifetime cell: any installed
hooks refer to the same deployment. This is a reference/threading condition,
not a condition that a ticket is live or that a call modifies the owner. -/
def ThreadedLifetime (d : Deployment) : Prop :=
  ∀ (cell : IO.Ref (Option NU8Acceptance.BatchLifetime)) u v,
    (IO.mkRef none : IO _) u = .ok cell v →
    ∀ w t hooks, (cell.get : IO _) w = .ok (some hooks) t →
      ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan),
        hooks = ⟨NU8BatchOwner.claim d.handle token,NU8BatchOwner.retire d.handle token⟩

/-- Provider cleanup reached by the worker after a failed attempt. -/
def workerClose (d : Deployment) : IO Unit := NU8Acceptance.close d.providers

/-- Thread and mutex assumptions not supplied by an IO world token alone.
The passive calls are non-owning operations; only `LockModel` interprets
reservation, delivery, claim and retirement. The wire is assumed to return
an ordinary IO result, including typed provider/operational refusals. -/
structure FailureFrame (d : Deployment) : Prop where
  makeRef : ∀ {α} (x : α), Passive d (IO.mkRef x : IO (IO.Ref α))
  readRef : ∀ {α} (x : IO.Ref α), Passive d (x.get : IO α)
  setRef : ∀ {α} (x : IO.Ref α) a, Passive d (x.set a : IO Unit)
  modifyRef : ∀ {α} (x : IO.Ref α) f, Passive d (x.modify f : IO Unit)
  readMode : Passive d (NU8BatchOwner.mode d.handle)
  report : Passive d (NU8BatchOwner.report d.handle)
  ordinary : ∀ session log q, Passive d (ordinaryAttempt d.providers session log q)
  allocateSapling : Passive d d.providers.sapling.allocateJob
  allocateAction : Passive d d.providers.action.allocateJob
  close : Passive d (workerClose d)
  pool : ∀ plan, Passive d (NU8ParallelPool.create plan)
  poolReport : ∀ pool, Passive d (NU8ParallelPool.Pool.report pool)
  ordinaryScripts : ∀ id packet prepared bound,
    Passive d (NU8Transparent.collect d.providers.scripts id packet prepared bound)
  parallelScripts : ∀ pool id packet prepared bound,
    Passive d (NU8ParallelVM.collect pool d.providers.scripts id packet prepared bound)
  ordinaryRecovery : ∀ job trace,
    Passive d (NU8Recovery.selected d.providers.recoveryMode d.providers.shielded job trace)
  parallelRecovery : ∀ pool job trace,
    Passive d (NU8ParallelWire.recoverySelected pool d.providers.recoveryMode d.providers.shielded job trace)
  header : ∀ (config : Configuration) session q c,
    Passive d (Header.checkM (config.backend d.providers session d.handle).ordinary.header q c)
  milestone : ∀ (config : Configuration) session step, Passive d ((config.backend d.providers session d.handle).ordinary.milestone step)
  trees : ∀ (config : Configuration) session q c (w : Work),
    let b := (config.backend d.providers session d.handle).ordinary
    Passive d (Trees.run b.sapling b.action (saplingContext q b.treeJob c) (actionContext q b.treeJob c) w.effects.inputs)
  compare : ∀ (config : Configuration) session mmr, Passive d ((config.backend d.providers session d.handle).ordinary.compare mmr)
  beginReturns : ∀ p u, ∃ token v, NU8BatchOwner.begin d.handle p u = .ok token v
  claimReturns : ∀ {plan} (token : NU8BatchOwner.Token plan) u,
    ∃ claimed v, NU8BatchOwner.claim d.handle token u = .ok claimed v
  retireReturns : ∀ {plan} (token : NU8BatchOwner.Token plan) u,
    ∃ v, NU8BatchOwner.retire d.handle token u = .ok () v
  lifetime : ThreadedLifetime d
  wireReturns : ∀ {plan} (token : NU8BatchOwner.Token plan) limits log config u,
    ∃ answer v, NU8BatchWire.run d.handle token limits d.providers.shielded log (workerFull d config)
      (workerResidual d config) u = .ok answer v
  wireExchange : ∀ limits log packets,
    Passive d (NU8MixedShieldedWire.collectWithTrace limits d.providers.shielded packets log)
  full : ∀ config i job evidence, Passive d (workerFull d config i job evidence)
  residual : ∀ config i job evidence, Passive d (workerResidual d config i job evidence)

local macro "tracking_ref " frame:term : tactic =>
  `(tactic| first
    | exact Tracks.passive (FailureFrame.makeRef $frame _)
    | exact Tracks.passive (FailureFrame.readRef $frame _)
    | exact Tracks.passive (FailureFrame.setRef $frame _ _)
    | exact Tracks.passive (FailureFrame.modifyRef $frame _ _))

private def Tracks.begin (frame : FailureFrame d) (p : Parallel.Plan) : Tracks d (NU8BatchOwner.begin d.handle p) := by
  apply Tracks.passive
  intro u
  obtain ⟨_,_,ran⟩ := frame.beginReturns p u
  simpa only [ran, exit] using d.lock.begin_history ran

private noncomputable def Tracks.wire (frame : FailureFrame d) {plan}
    (token : NU8BatchOwner.Token plan) limits log config :
    Tracks d (NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config)) := by
  intro u
  cases ran : NU8BatchWire.run d.handle token limits d.providers.shielded log
      (workerFull d config) (workerResidual d config) u with
  | error =>
    exfalso
    obtain ⟨_,_,total⟩ := frame.wireReturns token limits log config u
    rw [ran] at total
    cases total
  | ok result v =>
    let call : FailedWireCall d := ⟨plan,token,limits,log,config,u,v,result,ran⟩
    exact ⟨[call], WireTimeline.wire call (.passive .same) .same⟩

private def Tracks.withTransparent {d : Deployment} {engines : NU8Acceptance.Engines} {logs : NU8Acceptance.Log}
    {next : NU8Transparent.Collected → IO (Except Failure α)} (frame : FailureFrame d)
    (scripts : ∀ id packet prepared bound,
      Passive d (engines.scripts d.providers.scripts id packet prepared bound))
    (tail : ∀ t, Tracks d (next t)) :
    Tracks d (NU8Acceptance.withTransparent engines d.providers session logs candidate next) := by
  unfold NU8Acceptance.withTransparent
  dsimp only
  split
  · apply Tracks.bind (by tracking_ref frame); intro _
    apply Tracks.bind (by tracking_ref frame); intro bound
    apply Tracks.bind (Tracks.passive (scripts _ _ _ bound)); intro answer
    cases answer with
    | error e => cases e <;>
        first | apply Tracks.bind (by tracking_ref frame); intro _; exact Tracks.pure | exact Tracks.pure
    | ok observed =>
      by_cases empty : observed.old.records.isEmpty = true <;> simp only [empty, ↓reduceIte]
      case' neg => apply Tracks.bind (by tracking_ref frame); intro _
      all_goals
        apply Tracks.skip
        apply Tracks.bind (by tracking_ref frame); intro _
        split
        · exact Tracks.pure
        · exact tail observed
  · exact Tracks.pure

private noncomputable def Tracks.collect {d : Deployment} (frame : FailureFrame d)
    (config : Configuration) (plan : Parallel.Plan) :
    Tracks d (NU8Acceptance.collectBatch d.providers d.handle config.log (config.observe d.providers)
      config.lifetime plan) := by
  unfold NU8Acceptance.collectBatch
  dsimp only
  split
  case' h_1 => apply Tracks.withTransparent frame frame.ordinaryScripts
  case' h_2 =>
    apply Tracks.bind (Tracks.passive (frame.pool plan)); intro pool
    apply Tracks.finally
    case last =>
      apply Tracks.bind (Tracks.passive (frame.poolReport pool)); intro _
      tracking_ref frame
    apply Tracks.withTransparent frame (frame.parallelScripts pool)
  all_goals
    intro t
    apply Tracks.bind (by tracking_ref frame); intro trace
    apply Tracks.bind (by tracking_ref frame); intro limits
    by_cases empty : plan.shielded.isEmpty = true <;> simp only [empty, ↓reduceIte]
    case' neg => apply Tracks.bind (by tracking_ref frame); intro _
    all_goals
      apply Tracks.bind (Tracks.begin frame plan); intro token
      apply Tracks.bind (by tracking_ref frame); intro _
      apply Tracks.bind (Tracks.wire frame token limits trace config); intro result
      apply Tracks.bind (by tracking_ref frame); intro rows
      cases result with
      | error e =>
        by_cases empty : rows.isEmpty = true <;> simp only [empty, ↓reduceIte]
        · exact Tracks.pure
        · apply Tracks.bind (by tracking_ref frame); intro _
          exact Tracks.pure
      | ok replies =>
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.skip
        apply Tracks.bind (by tracking_ref frame); intro recoveryTrace
        apply Tracks.bind (Tracks.passive (by first
          | exact frame.ordinaryRecovery _ recoveryTrace
          | exact frame.parallelRecovery _ _ recoveryTrace))
        intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        exact Tracks.pure

private theorem Configuration.collect_eq {p : NU8Acceptance.Providers} (c : Configuration) (session : Nat)
    (h : NU8BatchOwner.Handle) :
    (c.backend p session h).collect = NU8Acceptance.collectBatch p h c.log (c.observe p) c.lifetime :=
  rfl

private noncomputable def Tracks.validate (frame : FailureFrame d) (c : Configuration) (session : Nat) (q : Scope) :
    Tracks d (validateBatchM (c.backend d.providers session d.handle) q) := by
  unfold validateBatchM validateWithM
  split
  case' h_2 => exact Tracks.pure
  apply Tracks.bind (Tracks.passive (frame.milestone c session "admitted")); intro _
  split
  case' h_1 => exact Tracks.pure
  rename_i _ candidate _
  apply Tracks.bind (Tracks.passive (frame.milestone c session "prepared")); intro _
  apply Tracks.bind (Tracks.passive (frame.header c session q _)); intro header
  split
  case' h_1 => exact Tracks.pure
  rename_i _ work _
  apply Tracks.bind (Tracks.passive (frame.milestone c session "planned")); intro _
  apply Tracks.bind
  case first =>
    unfold readBatch
    dsimp only
    rw [Configuration.collect_eq]
    apply Tracks.bind (Tracks.collect frame c _); intro answer
    cases answer with
    | error => exact Tracks.pure
    | ok =>
      apply Tracks.bind (Tracks.passive (frame.milestone c session "collected")); intro _
      exact Tracks.pure
  intro checked
  cases checked with
  | error => exact Tracks.pure
  | ok pair =>
    obtain ⟨auth, assurance⟩ := pair
    apply Tracks.bind (Tracks.passive (frame.milestone c session "authorized")); intro _
    apply Tracks.bind (Tracks.passive (frame.trees c session q candidate work)); intro built
    cases built with
    | error => exact Tracks.pure
    | ok trees =>
      apply Tracks.bind (Tracks.passive (frame.milestone c session "built")); intro _
      split
      case' h_1 => exact Tracks.pure
      apply Tracks.bind (Tracks.passive (frame.milestone c session "constructed")); intro _
      apply Tracks.bind (Tracks.passive (frame.compare c session _)); intro answer
      split <;> exact Tracks.pure

private def Tracks.claim (frame : FailureFrame d) (token : NU8BatchOwner.Token plan) :
    Tracks d (NU8BatchOwner.claim d.handle token) := by
  apply Tracks.passive
  intro u
  obtain ⟨_,_,ran⟩ := frame.claimReturns token u
  simpa only [ran] using d.lock.claim_history ran

private def Tracks.retire (frame : FailureFrame d) (token : NU8BatchOwner.Token plan) :
    Tracks d (NU8BatchOwner.retire d.handle token) := by
  apply Tracks.passive
  intro u
  obtain ⟨_,ran⟩ := frame.retireReturns token u
  simpa only [ran] using d.lock.retire_history ran

private noncomputable def Tracks.batchRun (frame : FailureFrame d) (c : Configuration) (session : Nat) (q : Scope) :
    Tracks d (show IO (Except Failure (Ready q)) from try
      if d.providers.localPedersen then
        ProtocolPedersen.withProfile q (validateBatchM (c.backend d.providers session d.handle) q)
      else validateBatchM (c.backend d.providers session d.handle) q
      catch _ => Pure.pure (.error (.operational "native exchange"))) := by
  apply Tracks.catch _ (fun _ => Tracks.pure)
  split
  · unfold ProtocolPedersen.withProfile
    split
    · exact Tracks.validate frame c session q
    · split <;> exact Tracks.pure
  · exact Tracks.validate frame c session q

set_option maxHeartbeats 600000 in
private noncomputable def Tracks.attempt (frame : FailureFrame d) (session : Nat) (traces : IO.Ref (Array Json)) (q : Scope) :
    Tracks d (batchAttempt d.providers session traces d.handle q) := by
  unfold batchAttempt NU8Acceptance.attemptUsing
  dsimp only
  apply Tracks.bind (Tracks.passive frame.allocateSapling); intro job
  cases job with
  | error =>
    apply Tracks.bind (Tracks.passive frame.close); intro _
    exact Tracks.pure
  | ok job =>
    apply Tracks.bind (Tracks.passive frame.allocateAction); intro paired
    cases paired with
    | error =>
      apply Tracks.bind (Tracks.passive frame.close); intro _
      exact Tracks.pure
    | ok paired =>
      by_cases pairedOk : (job == paired) = true <;> simp only [pairedOk, ↓reduceIte]
      case' neg =>
        apply Tracks.bind (Tracks.passive frame.close); intro _
        exact Tracks.pure
      apply Tracks.bind (by tracking_ref frame); intro sapling
      apply Tracks.bind (by tracking_ref frame); intro action
      apply Tracks.bind (by tracking_ref frame); intro stages
      apply Tracks.bind (by tracking_ref frame); intro logs
      apply Tracks.bind (by tracking_ref frame); intro saplingSigs
      apply Tracks.bind (by tracking_ref frame); intro actionSigs
      apply Tracks.bind
      case first =>
        unfold NU8Acceptance.planLimits
        apply Tracks.bind (by tracking_ref frame); intro _
        apply Tracks.bind (by tracking_ref frame); intro _
        exact Tracks.pure
      intro limits
      apply Tracks.bindReached (by tracking_ref frame)
      intro lifetime freshAt freshDone fresh
      let c : Configuration := ⟨job,sapling,action,stages,logs,saplingSigs,actionSigs,limits,lifetime⟩
      refine Tracks.bind ?_ ?_ freshDone
      ·
        apply Tracks.finally
        case last =>
          apply Tracks.bindReached (by tracking_ref frame)
          intro read u v loaded
          cases read with
          | none => exact Tracks.pure (d := d) v
          | some hooks =>
            let hit := frame.lifetime lifetime freshAt freshDone fresh u v hooks loaded
            let token := hit.choose_spec.choose
            have same := hit.choose_spec.choose_spec
            rw [same]
            exact Tracks.retire frame token v
        apply Tracks.bind (Tracks.batchRun frame c session q)
        intro result
        cases result with
        | error => exact Tracks.pure
        | ok ready =>
          apply Tracks.bindReached (by tracking_ref frame)
          intro read u v loaded
          cases read with
          | none => exact Tracks.pure (d := d) v
          | some hooks =>
            let hit := frame.lifetime lifetime freshAt freshDone fresh u v hooks loaded
            let token := hit.choose_spec.choose
            have same := hit.choose_spec.choose_spec
            rw [same]
            apply Tracks.bind (Tracks.claim frame token) _ v
            intro result
            split <;> exact Tracks.pure
      · intro terminal
        cases terminal with
        | error => exact Tracks.pure
        | ok checked =>
          simp only [EarlyReturn.runK]
          apply Tracks.bind (Tracks.passive frame.report); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.skip
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          apply Tracks.bind (by tracking_ref frame); intro _
          cases checked with
          | error =>
            apply Tracks.bind (Tracks.passive frame.close); intro _
            apply Tracks.skip
            apply Tracks.bind (by tracking_ref frame); intro _
            exact Tracks.pure
          | ok =>
            apply Tracks.skip
            apply Tracks.bind (by tracking_ref frame); intro _
            exact Tracks.pure

private noncomputable def Tracks.selected (frame : FailureFrame d) (session : Nat) (logs : IO.Ref (Array Json))
    (q : Scope) : Tracks d (selectedAttempt d.providers session logs q) := by
  unfold selectedAttempt NU8Acceptance.attemptSelected
  simp only [d.selected]
  apply Tracks.bind (Tracks.passive frame.readMode)
  intro selected
  cases selected with
  | none => exact Tracks.passive (frame.ordinary session logs q)
  | some => exact Tracks.attempt frame session logs q

/-- Proof-only projection from the actual worker's IO equations. The
combinators record each reached wire call before following the continuation;
later failure or retirement does not remove it. -/
noncomputable def reachedWorkerWire (frame : FailureFrame d) (session : Nat) (logs : IO.Ref (Array Json))
    (q : Scope) (u : World) : List (FailedWireCall d) :=
  (Tracks.selected frame session logs q u).val

theorem worker_wire_timeline (frame : FailureFrame d) {logs : IO.Ref (Array Json)} {q : Scope}
    {result : Except Failure (Ready q)}
    (ran : selectedAttempt d.providers session logs q u = .ok result v) :
    WireTimeline d u (reachedWorkerWire frame session logs q u) v := by
  simpa only [reachedWorkerWire, ran, exit] using (Tracks.selected frame session logs q u).property

open NU8BatchOwner (Charge ReachedCharges)

private theorem Passive.at_return {d : Deployment} {x : IO α} (frame : Passive d x)
    (ran : x u = .ok result v) : (d.lock.state u).Continues (d.lock.state v) := by
  simpa only [ran] using frame u

/-- Concatenation of the exact debit trace of each reached owner call, in
wire order, including calls whose returned answers will not be used. -/
inductive OwnerCharges (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    List (NU8BatchWire.OwnerCall h live) → List Charge → Prop where
  | nil : OwnerCharges h live [] []
  | cons {c : NU8BatchWire.OwnerCall h live} (one : ReachedCharges h live c.group c.atWorld xs)
      (later : OwnerCharges h live calls ys) : OwnerCharges h live (c :: calls) (xs ++ ys)

private theorem OwnerCharges.append {h : NU8BatchOwner.Handle} {live : NU8BatchOwner.Token plan}
    {a b : List (NU8BatchWire.OwnerCall h live)} {xs ys : List Charge}
    (one : OwnerCharges h live a xs) (more : OwnerCharges h live b ys) :
    OwnerCharges h live (a ++ b) (xs ++ ys) := by
  induction one with
  | nil => exact more
  | cons reached _ ih => simpa only [List.cons_append, List.append_assoc] using OwnerCharges.cons reached ih

private theorem visit_charges {d : Deployment} (frame : FailureFrame d) {w : FailedWireCall d}
    {r : NU8BatchWire.Request w.plan} {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (Batch.Reply w.plan)}
    (visit : NU8BatchWire.Visit d.handle w.token (workerFull d w.config)
      (workerResidual d w.config) r packet u v result calls) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  cases visit with
  | fullDecode | residualDecode | residualCards | residualForeign =>
    exact ⟨[], .nil, .empty .same⟩
  | fullCheck _ _ asked =>
    exact ⟨[], .nil, .empty ((frame.full _ _ _ _).at_return asked)⟩
  | residualCheck _ _ _ _ asked | residualNegative _ _ _ _ asked _ =>
    exact ⟨[], .nil, .empty ((frame.residual _ _ _ _).at_return asked)⟩
  | owner called _ _ _ _ asked _ =>
    obtain ⟨cs, reached, charges, _⟩ := d.lock.run_charges called.returned
    exact ⟨cs, by simpa only [List.append_nil] using OwnerCharges.cons reached .nil,
      charges.frame ((frame.residual _ _ _ _).at_return asked) .same⟩

private theorem visits_charges {d : Deployment} (frame : FailureFrame d) {w : FailedWireCall d}
    {steps : List (NU8BatchWire.Request w.plan × Json)}
    {calls : List (NU8BatchWire.OwnerCall d.handle w.token)}
    {result : Except Failure (List (Batch.Reply w.plan))}
    (visits : NU8BatchWire.Visits d.handle w.token (workerFull d w.config)
      (workerResidual d w.config) steps u v result calls) :
    ∃ cs, OwnerCharges d.handle w.token calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction visits with
  | nil => exact ⟨[], .nil, .empty .same⟩
  | stop ended => exact visit_charges frame (w := w) ended
  | next step _ ih =>
    obtain ⟨xs, first, before⟩ := visit_charges frame (w := w) step
    obtain ⟨ys, rest, after⟩ := ih
    exact ⟨xs ++ ys, first.append rest, before.append after⟩

/-- Connect the exact wire return to all of its reached owner calls, not
merely the entries appearing in a successful wire reply. -/
def FailedWireCall.Charges {d : Deployment} (w : FailedWireCall d) (cs : List Charge) : Prop :=
  ∃ calls, NU8BatchWire.RunTrace d.handle w.token w.limits d.providers.shielded w.log
      (workerFull d w.config) (workerResidual d w.config) w.start w.finish w.result calls ∧
    OwnerCharges d.handle w.token calls cs

theorem FailedWireCall.charges {d : Deployment} (frame : FailureFrame d) (w : FailedWireCall d) :
    ∃ cs, w.Charges cs ∧ (d.lock.state w.start).Charges (d.lock.state w.finish) cs := by
  obtain ⟨calls, wire⟩ := NU8BatchWire.wire_returned w.returned
  suffices ∃ cs, OwnerCharges d.handle w.token calls cs ∧
      (d.lock.state w.start).Charges (d.lock.state w.finish) cs by
    obtain ⟨cs, actual, holds⟩ := this
    exact ⟨cs, ⟨calls, wire, actual⟩, holds⟩
  generalize he : w.start = u, hv : w.finish = v, hr : w.result = result at wire ⊢
  cases wire with
  | requests => exact ⟨[],.nil,.empty .same⟩
  | exchange _ exchanged =>
    exact ⟨[],.nil,.empty ((frame.wireExchange _ _ _).at_return exchanged)⟩
  | rows _ exchanged visits =>
    obtain ⟨cs, actual, paid⟩ := visits_charges frame (w := w) visits
    exact ⟨cs,actual,paid.frame ((frame.wireExchange _ _ _).at_return exchanged) .same⟩

/-- One command trace is the concatenation of the exact wire-call traces
along the observed worker timeline. -/
inductive CommandCharges (d : Deployment) : List (FailedWireCall d) → List Charge → Prop where
  | nil : CommandCharges d [] []
  | wire : CommandCharges d prior xs → c.Charges ys → CommandCharges d (prior ++ [c]) (xs ++ ys)

theorem WireTimeline.charges {d : Deployment} (frame : FailureFrame d) {calls : List (FailedWireCall d)}
    (timeline : WireTimeline d u calls v) :
    ∃ cs, CommandCharges d calls cs ∧ (d.lock.state u).Charges (d.lock.state v) cs := by
  induction timeline with
  | passive frame => exact ⟨[], .nil, .empty frame⟩
  | wire c _ after ih =>
    obtain ⟨xs, traces, before⟩ := ih
    obtain ⟨ys, trace, paid⟩ := c.charges frame
    exact ⟨xs ++ ys, .wire traces trace, before.append (paid.frame .same after)⟩

/-- A failed real selected worker contributes every reservation it issued to
the experiment, at its original index. This includes successful early
chunks/groups and the charged chunk of a late refusal or cancellation.
Neither a positive certificate nor an assumption about the retained
charges of the failed command is needed. -/
theorem Closed.worker_failure_charges {d : Deployment} {session : OwnedSession cap}
    {path : session.Coordinates} (closed : Closed d path) (frame : FailureFrame d)
    {logs : IO.Ref (Array Json)} {q : Scope} {failure : Failure}
    (ran : selectedAttempt d.providers workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame workerSession logs q u) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request := by
  obtain ⟨cs, trace, paid⟩ := (worker_wire_timeline frame ran).charges frame
  exact ⟨cs,trace,paid,fun c mem => closed.charged rest (paid.issued c mem).2⟩

end Zcash.Runtime.NU8BatchPublication
