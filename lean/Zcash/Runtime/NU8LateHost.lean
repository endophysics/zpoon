module

public import Zcash.Runtime.NU8LateWorker
public import Zcash.Runtime.NU8LateChargesWire
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8CapacityCheck

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8AttemptCapacity

abbrev selectedSaplingGate (a : Setup) (p : Providers) (session : Nat) (plan : MixedShielded.Plan) :
    Option NU8LocalSapling.Gate :=
  p.localSapling.map fun keys => NU8LocalSapling.check keys session plan a.localSapling

@[no_expose] def selectedActionGate (a : Setup) (verify : ActionCheck) (session : Nat) (plan : MixedShielded.Plan) :
    Option ((MixedShielded.Job → Bool) × NU8LocalSapling.Gate) :=
  some (LocalActionCheck.covers, NU8LocalAction.check verify session plan (NU8Acceptance.actionObserver a.log))

/-- The selected local Sapling gate uses the key pair of this provider and
    the request's original job. This is a leaf of the actual ordered join. -/
theorem saplingSlotRefuses {live a p verify session plan slot rest keys site why}
    (localSlot : slot.packet = none) (pool : slot.job.pool = .sapling)
    (authority : p.localSapling = some keys)
    (selected : LocalSaplingCheck.select slot.job = .ok (some site))
    (source : LocalSaplingCheck.Refuses keys site.wire why)
    (observe : ∀ f, Live live (a.localSapling.modify f)) :
    LocalStops live (selectedSaplingGate a p session plan) (selectedActionGate a verify session plan)
      (slot :: rest) (NU8LocalSapling.failure slot.job why) := by
  refine .here localSlot ?_ (saplingGateRefuses (session := session) (plan := plan) (i := slot.position) selected source observe)
  simp [pool, selectedSaplingGate, authority]

/-- A deterministic Action failure consumes the proof relation of the
    selected checker, not a received success/failure flag. -/
theorem actionSlotRefuses {live a p verify accepts session plan slot rest site prepared why}
    (localSlot : slot.packet = none) (pool : slot.job.pool ≠ .sapling)
    (selected : LocalActionCheck.select slot.job = .ok (some site))
    (opened : LocalActionCheck.prepare site = .ok prepared)
    (authority : LocalActionCheck.Decision verify accepts)
    (source : LocalActionCheck.Refuses accepts true prepared why)
    (refs : References live) (owned : refs.owns a.log.fields) :
    LocalStops live (selectedSaplingGate a p session plan) (selectedActionGate a verify session plan)
      (slot :: rest) (NU8LocalAction.failure slot.job why) := by
  have observed : ∀ row, Live live (NU8Acceptance.actionObserver a.log row) := by
    intro row
    exact refs.modify _ _ owned
  refine .here localSlot ?_ (actionGateRefuses (session := session) (plan := plan) (i := slot.position)
    selected opened authority source observed)
  simp [pool,selectedActionGate]

/-- Spool opening, scheduling marks and dispatch are operating conditions.
    They do not predict the eventual local check or authorize any row. -/
structure LocalJoinLane (live : World → Prop) (pool : NU8ParallelPool.Pool) (limits : NU8MixedShieldedWire.Limits)
    (binary : String) (slots : List NU8LocalSapling.Slot) (why : Failure) : Prop where
  spool : ∀ k : System.FilePath → IO LocalJoinOutput,
    (∀ dir, Service live (k dir) (.error why)) →
    Service live (NU8ParallelWire.withSpool (.error (NU8LocalSapling.wireFailure "limit")) k) (.error why)
  mark : ∀ stage, Service live (pool.mark stage) ()
  dispatch : ∀ dir s, live s → At (NU8ParallelWire.dispatch dir pool limits binary
    (slots.filterMap fun slot => slot.emit.map fun emit => (slot.job,emit))) s
    (fun r t => live t ∧ ∃ replies, r = .ok replies)

/-- The real bundle engine (for this setup, worker count and authorization
    choice) consumes the same local stop in either scheduling mode. -/
theorem ordinaryBundlesRefuse {live a p verify session plan pool limits trace slots why}
    (scheduled : NU8LocalSapling.schedule session plan limits (selectedSaplingGate a p session plan).isSome
      LocalActionCheck.covers = .ok slots)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet slots = true)
    (source : LocalStops live (selectedSaplingGate a p session plan) (selectedActionGate a verify session plan) slots why)
    (operating : ∀ workers, pool = some workers → LocalJoinLane live workers limits p.shielded slots why) :
    Service live (a.bundles p (some verify) session pool limits plan trace) (.error why) := by
  have schedule : NU8LocalSapling.schedule session plan limits (selectedSaplingGate a p session plan).isSome
      (((selectedActionGate a verify session plan).map Prod.fst).getD (fun _ => false)) = .ok slots := scheduled
  cases pool with
  | none => exact source.serial schedule admission
  | some workers =>
    have io := operating workers rfl
    exact source.pooled schedule admission io.spool io.mark io.dispatch

/-- Payout's positive collector prefix is itself bound to original
    capabilities and authorization evidence. The ordinary source answer
    is used only as a name for the common transparent/recovery evidence;
    batch authorization uses the actual ordered batch receipts. -/
theorem batchPayoutInputs {live config p h verify mode lock} {bp : Parallel.Plan} {r entry session}
    (refs : References live) (owns : config.Owns refs)
    (supplies : BatchDelivery live config p h (some verify) mode lock bp r entry)
    (modern : AuthorizationProgress.ModernInputs bp.owner.candidate.prepared p.scripts.pq.identity r.scripts)
    (resources : AuthorizationProgress.Resources bp.owner.candidate.prepared r.scripts)
    (old : AuthorizationProgress.OldSource Zcash.Primitives.Blake2b256.Model.hash prim bp.owner.candidate.prepared r.old)
    (recovery : Economics.LocalRecovery.collect bp.owner.candidate.job = .ok r.recovery)
    (funding : ∀ pool limits trace token t,
      BatchWireAt config p h (some verify) mode bp entry pool supplies.coins supplies.scripts limits trace token t →
      live t → BatchWireAdmission p (some verify) bp limits ∧ ∃ groups,
        batchGroups p (some verify) bp limits = .ok groups ∧ Funded h lock groups t)
    (alive : live entry) :
    At ((config.backend p session h (some verify) mode).collect bp) entry (fun out u => live u ∧ ∃ replies charged,
      out = .ok replies ∧ Transparent.check bp.owner.candidate.prepared p.scripts.pq.identity replies.scripts replies.old = .ok charged ∧
      Batch.finish bp replies.shielded = .ok () ∧ Economics.checkRecovery bp.owner.candidate.job replies.recovery = .ok ()) := by
  have transparent := AuthorizationProgress.transparent_complete modern resources old
  obtain ⟨same, ready, rows, _⟩ := Economics.LocalRecovery.collected recovery
  have recovered := Economics.checkRecovery_complete same ready rows
  refine (supplies.realize refs owns ⟨_,transparent⟩ funding alive).weaken ?_
  intro outcome u ⟨hl,observed,returned,parsed,_⟩
  rw [← parsed.scripts,← parsed.old] at transparent
  rw [← parsed.recovery] at recovered
  exact ⟨hl,observed,_,returned,transparent,parsed.finish,recovered⟩

/-- The selected local-authorization observer used by the batch wire. -/
@[no_expose] def batchActionObserver (config : BatchSetup) : NU8LocalAction.Observer :=
  NU8Acceptance.actionObserver config.log

/-- The selected residual/full check callbacks do not authorize any bundle
    in the rejected local visit. They remain part of the preceding mixed
    wire prefix and can have performed real work. -/
@[no_expose] def batchLateFull (config : BatchSetup) (p : Providers) (verify : ActionCheck) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchFullCheck p (config.toSetup.observers p (some verify))

@[no_expose] def batchLateResidual (config : BatchSetup) (p : Providers) (verify : ActionCheck) : NU8BatchWire.ExtraCheck :=
  NU8Acceptance.batchResidualCheck (config.toSetup.observers p (some verify))

/-- Lower a failed local visit, for example `funded_fallback_visit`, through
    the reached original wire prefix to the real batch collector. The
    original owner calls (including a failed funded fallback) remain in the
    returned trace and are not replayed to derive the collector refusal. -/
theorem batchCollectorOfLocalVisit {live config p h verify mode} {bp : Parallel.Plan}
    {entry pool coins scripts limits trace} {token : NU8BatchOwner.Token bp} {start}
    {u z why target reqs observed charged}
    (coinsBound : TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins)
    (transparent : scriptDecision p bp.owner.candidate scripts = .ok charged)
    (wireAt : BatchWireAt config p h (some verify) mode bp entry pool coins scripts limits trace token start)
    (built : NU8BatchWire.localRequestsFor bp limits (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed).isSome =
      .ok reqs)
    (admission : NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true)
    (before : NU8BatchWire.BeforeLocal h token limits p.shielded trace (batchLateFull config p verify)
      (batchLateResidual config p verify) (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      verify (batchActionObserver config) target reqs 0 #[] #[] start u)
    (localSlot : target.packet = none)
    (failed : NU8LocalBatch.selectedVisit h token verify (batchActionObserver config)
      (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) target u = .ok (.error why) z)
    (recorded : NU8BatchWire.LocalRowTrace h token verify (batchActionObserver config)
      (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) target u z (.error why) observed)
    (alive : live z)
    (report : ∀ pool t, BatchPoolAt p bp entry (some pool) t → Live live pool.report) :
    BatchCollectorRefusal live config p h verify mode bp entry why := by
  obtain ⟨returned, _⟩ := before.run_refuses built admission localSlot failed recorded
  have ran : batchWire config p h (some verify) token limits trace start = .ok (.error why) z := by
    simpa only [batchWire, batchLateFull, batchLateResidual, selectedSaplingGate, batchActionObserver] using returned
  exact ⟨⟨pool,coins,scripts,limits,trace,token,start,charged,coinsBound,transparent,wireAt,
    .error why,z,ran,rfl,alive⟩,report⟩

end Zcash.Runtime.NU8AcceptanceSession
