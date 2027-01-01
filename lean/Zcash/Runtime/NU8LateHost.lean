module

public import Zcash.Runtime.NU8LateWorker
public import Zcash.Runtime.NU8LateChargesStrictSource
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8CapacityCheck
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LateBatch

import all Zcash.Experimental.NU8.Acceptance.ProtocolEquihashProofs

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8AttemptCapacity NU8SourceSupply
open Parallel.SpendBatch (Mode)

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
    (recorded : NU8BatchWire.LocalRowTrace h token verify (batchActionObserver config)
      (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) target u z (.error why) observed)
    (alive : live z)
    (report : ∀ pool t, BatchPoolAt p bp entry (some pool) t → Live live pool.report) :
    BatchCollectorRefusal live config p h verify mode bp entry why := by
  exact ⟨⟨pool,coins,scripts,limits,trace,token,start,charged,reqs,target,u,z,observed,
    coinsBound,transparent,wireAt,built,admission,before,localSlot,recorded,alive⟩,report⟩

/-- Positive header delivery is computed from the scoped Equihash fact and
    writable observer cell; the provider result is not an operating premise. -/
theorem LateHeader.exchange {live p check session q c header} {a : Setup} {refs : References live}
    (source : LateHeader q c header) (profile : LocalProfile p check) (fields : refs.owns a.log.fields) :
    Service live (NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.log.fields
      (Header.request q c.prepared.block)) (.result (Header.request q c.prepared.block) true) := by
  let r := Header.request q c.prepared.block
  have room : ∃ p, Zcash.Primitives.Equihash.Profile.select r.n r.k = some p ∧
      p.count ≤ (none : Option Nat).getD p.count := by
    obtain ⟨p,_,_,hp,_,_⟩ := source.equihash
    exact ⟨p,hp,Nat.le_refl _⟩
  have evaluated := (ProtocolEquihash.evaluate_iff r none).mpr ⟨source.equihash,room⟩
  simp only [profile.header_eq, NU8Acceptance.headerExchange, ProtocolEquihash.exchange, NU8Acceptance.observeEquihash]
  intro s alive
  apply (refs.modify _ _ fields s alive).bind
  intro _ t still
  exact At.pure ⟨by
    change (ProtocolEquihash.evaluate r).reply r = .result r true
    simp [ProtocolEquihash.Evaluation.reply,evaluated],still⟩

/-- Reach a specific local request in the actual mixed wire, after the
    selected batch token and lifetime hooks have been installed. No field
    says whether the reached request succeeds. -/
structure BatchLocalWindow (live : World → Prop) (config : BatchSetup) (p : Providers)
    (h : NU8BatchOwner.Handle) (verify : ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (entry : World) (token : NU8BatchOwner.Token bp) (target : NU8BatchWire.Request bp) (u : World) : Prop where
  reached : ∃ pool coins scripts limits trace start charged reqs,
    TypedCoinReport.reportDocument (collectorId bp.owner.session bp.owner.candidate)
      bp.owner.candidate.prepared.request.parent bp.owner.candidate.prepared.proposal = .ok coins ∧
    scriptDecision p bp.owner.candidate scripts = .ok charged ∧
    BatchWireAt config p h (some verify) mode bp entry pool coins scripts limits trace token start ∧
    NU8BatchWire.localRequestsFor bp limits (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed).isSome =
      .ok reqs ∧ NU8ParallelWire.admit limits.requestBytes 0 (reqs.filterMap (·.packet)) = true ∧
    NU8BatchWire.BeforeLocal h token limits p.shielded trace (batchLateFull config p verify)
      (batchLateResidual config p verify) (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      verify (batchActionObserver config) target reqs 0 #[] #[] start u
  localSlot : target.packet = none
  original : bp.shielded[target.position]? = some target.job
  alive : live u
  report : ∀ pool t, BatchPoolAt p bp entry (some pool) t → Live live pool.report

theorem BatchLocalWindow.collectRefused {live config p h verify mode bp entry token target u z why observed}
    (window : BatchLocalWindow live config p h verify mode bp entry token target u)
    (recorded : NU8BatchWire.LocalRowTrace h token verify (batchActionObserver config)
      (selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) target u z (.error why) observed)
    (alive : live z) :
    BatchCollectorRefusal live config p h verify mode bp entry why := by
  obtain ⟨_,_,_,_,_,_,_,_,coins,transparent,wireAt,built,admission,before⟩ := window.reached
  exact batchCollectorOfLocalVisit coins transparent wireAt built admission before window.localSlot recorded
    alive window.report

theorem BatchLocalWindow.sapling {live config p h verify mode bp entry token target u site cause} {auth : LateAuthority}
    (window : BatchLocalWindow live config p h verify mode bp entry token target u)
    (authority : auth.Selected p verify)
    (covered : LocalActionCheck.covers target.job = false)
    (chosen : LocalSaplingCheck.select target.job = .ok (some site))
    (invalid : LocalSaplingCheck.Refuses auth.keys site.wire cause)
    (logged : ∀ f, Live live (config.toSetup.localSapling.modify f)) :
    BatchCollectorRefusal live config p h verify mode bp entry (NU8LocalSapling.failure target.job cause) := by
  obtain ⟨_,z,checked,rfl,alive⟩ :=
    saplingGateRefuses (session := bp.owner.session) (plan := bp.mixed) (i := target.position)
      (trace := config.toSetup.localSapling)
      chosen invalid logged u window.alive
  exact window.collectRefused (.sapling covered (by simp [selectedSaplingGate,authority.keys]) checked) alive

theorem BatchLocalWindow.individual {live config p h verify mode bp entry token target u site prepared cause} {auth : LateAuthority}
    (window : BatchLocalWindow live config p h verify mode bp entry token target u)
    (authority : auth.Selected p verify)
    (covered : LocalActionCheck.covers target.job = true) (slot : target.group = none)
    (chosen : LocalActionCheck.select target.job = .ok (some site))
    (opened : LocalActionCheck.prepare site = .ok prepared)
    (invalid : LocalActionCheck.Refuses auth.accepts true prepared cause)
    (refs : References live) (own : config.Owns refs) :
    BatchCollectorRefusal live config p h verify mode bp entry (NU8LocalAction.failure target.job cause) := by
  have observed : ∀ row, Live live (batchActionObserver config row) := fun row => refs.modify _ _ own.1
  have decision : LocalActionCheck.Decision verify auth.accepts := authority.action ▸ auth.decision
  obtain ⟨_,z,checked,rfl,alive⟩ :=
    actionGateRefuses (session := bp.owner.session) (plan := bp.mixed) (i := target.position)
      chosen opened decision invalid observed u window.alive
  exact window.collectRefused (.individual covered slot checked) alive

/-- Proof and Binding remain independent checks after a successful strict
    audit or positive conditional owner call. This uses only the actual
    successful owner prefix, and cannot authorize individual spends. -/
theorem BatchLocalWindow.residual {live config p h verify mode bp entry token target site prepared cause} {auth : LateAuthority}
    {call : NU8BatchWire.CheckedOwnerCall h token} {spends : NU8BatchOwner.CheckedSpends call.group}
    (window : BatchLocalWindow live config p h verify mode bp entry token target call.atWorld)
    (authority : auth.Selected p verify)
    (covered : LocalActionCheck.covers target.job = true) (slot : target.group = some call.group)
    (owner : call.result = .ok spends) (still : live call.afterWorld)
    (chosen : LocalActionCheck.select target.job = .ok (some site))
    (opened : LocalActionCheck.prepare site = .ok prepared)
    (invalid : LocalActionCheck.Refuses auth.accepts false prepared cause)
    (refs : References live) (own : config.Owns refs) :
    BatchCollectorRefusal live config p h verify mode bp entry (NU8LocalAction.failure target.job cause) := by
  have decision : LocalActionCheck.Decision verify auth.accepts := authority.action ▸ auth.decision
  have refuses := LocalActionCheck.Refuses.residual
    (who := LocalActionCheck.owner bp.owner.session bp.mixed.prepared target.position) chosen opened decision invalid
  have checked : Service live (NU8LocalAction.checkResidual verify bp.owner.session bp.mixed
      (batchActionObserver config) target.position target.job) (.error (NU8LocalAction.failure target.job cause)) := by
    simp only [NU8LocalAction.checkResidual,refuses,NU8LocalAction.reject]
    intro s alive
    exact (refs.modify _ _ own.1 s alive).bind fun _ _ ht => At.pure ⟨rfl,ht⟩
  obtain ⟨_,z,returned,rfl,alive⟩ := checked call.afterWorld still
  exact window.collectRefused (.owned call covered slot (owner.symm ▸ .rejected returned)) alive

/-- An eligible group's logical owner at the selected request, before any
    reservation for this group. Accounting uses the actual lock state here,
    not a copy of the owner's opening budget. -/
structure BatchGroupWindow (live : World → Prop) (config : BatchSetup) (p : Providers)
    (h : NU8BatchOwner.Handle) (verify : ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (entry : World) (token : NU8BatchOwner.Token bp) (target : NU8BatchWire.Request bp) (u : World)
    (lock : NU8BatchOwner.LockModel h) (g : Parallel.SpendBatch.Group bp) : Prop where
  window : BatchLocalWindow live config p h verify mode bp entry token target u
  group : target.group = some g
  covered : LocalActionCheck.covers target.job = true
  idle : NU8BatchOwner.Idle lock token mode u
  session : bp.owner.session = h.session
  operations : Nonempty (NU8BatchOwner.LocalOperations live lock token)
  diagnostic : ∃ log, Nonempty (NU8LocalBatch.Diagnostics live lock (batchActionObserver config) log)

/-- Derive the strict audit refusal from the exact per-site signing calls
    and independent original proof/Binding prefix. No negative owner or
    worker answer is supplied to this adapter. -/
theorem BatchGroupWindow.strictSpend {live config p h verify entry u lock site}
    {bp : Parallel.Plan} {token : NU8BatchOwner.Token bp} {target : NU8BatchWire.Request bp}
    {g : Parallel.SpendBatch.Group bp}
    {auth : LateAuthority} {prepared : LocalActionCheck.Prepared (.v7 g.modern)}
    (turn : BatchGroupWindow live config p h verify .strict bp entry token target u lock g)
    (authority : auth.Selected p verify)
    (position : target.position = g.position) (job : target.job = .modern g.modern)
    (selected : LocalActionCheck.select (.modern g.modern) = .ok (some (.v7 g.modern)))
    (opened : LocalActionCheck.prepare (.v7 g.modern) = .ok prepared)
    (proof : LocalActionCheck.AcceptedProof auth.accepts prepared.input)
    (binding : prepared.wire.Bound prepared.bindingPoint)
    (calls : prepared.wire.spendCalls = g.members.map Parallel.SpendBatch.Member.call)
    (invalid : LocalActionCheck.Unspent 0 prepared.wire.actions site)
    (admitted : g.WorkerAdmitted)
    (room : (lock.state u).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) :
    BatchCollectorRefusal live config p h verify .strict bp entry (.rejected (.actionSpend g.occurrence .ironwood site)) := by
  obtain ⟨_,⟨io⟩⟩ := turn.diagnostic
  obtain ⟨owner⟩ := turn.operations
  have decision : LocalActionCheck.Decision verify auth.accepts := authority.action ▸ auth.decision
  let source := NU8LocalBatch.StrictResidualSlot.ofSemantic decision prepared selected opened proof binding calls admitted
  have negative : NU8LocalBatch.FirstInvalid g.members site :=
    NU8LocalBatch.FirstInvalid.of_unspent invalid calls.symm
  obtain ⟨result,_,_,alive,_,returned,_,_,_,_,_,_,_,_,trace,_,_⟩ :=
    NU8LocalBatch.strict_negative_visit
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) io owner turn.group position job
      turn.covered source turn.idle turn.window.alive turn.session room quota negative
  subst result
  exact turn.window.collectRefused trace alive

/-- Here the negative aggregate forces the owner through ordered individual
    fallback. The selected rejected occurrence is returned by that live
    traversal, and all its actual work stays in the owner trace. -/
theorem BatchGroupWindow.fundedFallback {live config p h verify bp entry token target u lock g}
    (turn : BatchGroupWindow live config p h verify .conditional bp entry token target u lock g)
    (room : (lock.state u).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (negative : ∃ members ∈ h.groupChunks g, NU8BatchOwner.ForcesFallback members) :
    ∃ i, BatchCollectorRefusal live config p h verify .conditional bp entry
      (.rejected (.actionSpend g.occurrence .ironwood i)) := by
  obtain ⟨_,⟨io⟩⟩ := turn.diagnostic
  obtain ⟨owner⟩ := turn.operations
  obtain ⟨result,_,_,alive,_,_,site,_,returned,_,_,_,trace,_⟩ :=
    NU8LocalBatch.funded_fallback_visit
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed)
      io owner turn.group turn.covered turn.idle turn.window.alive turn.session room quota admitted negative
  subst result
  exact ⟨site,turn.window.collectRefused trace alive⟩

theorem BatchGroupWindow.quota {live config p h verify mode bp entry token target u lock g}
    (turn : BatchGroupWindow live config p h verify mode bp entry token target u lock g)
    (admitted : g.WorkerAdmitted) (quota : mode = .strict → g.members.length ≤ h.groupQuota)
    (short : NU8BatchOwner.LifetimeShort h g mode (lock.state u).owner.issued.size) :
    BatchCollectorRefusal live config p h verify mode bp entry
      (NU8BatchOwner.lifetimeRefusal h g mode (lock.state u).owner.issued.size) := by
  obtain ⟨_,⟨io⟩⟩ := turn.diagnostic
  obtain ⟨owner⟩ := turn.operations
  obtain ⟨out,_,_,alive,_,returned,_,_,_,_,_,recorded,_,_⟩ :=
    NU8LocalBatch.lifetime_quota_visit
      (sapling := selectedSaplingGate config.toSetup p bp.owner.session bp.mixed) io owner turn.group turn.covered
      turn.idle turn.window.alive turn.session admitted quota short
  subst out
  exact turn.window.collectRefused recorded alive

/-- A lifetime refusal is supplied by the actual reached owner state.
    `reported` fixes its typed quota code and issued count before the host
    is used at the validation boundary. -/
structure BatchQuotaRefusal (live : World → Prop) (config : BatchSetup) (p : Providers)
    (h : NU8BatchOwner.Handle) (verify : ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (entry : World) (why : Failure) : Prop where
  reached : ∃ token target u lock g,
    BatchGroupWindow live config p h verify mode bp entry token target u lock g ∧
    g.WorkerAdmitted ∧ (mode = .strict → g.members.length ≤ h.groupQuota) ∧
    NU8BatchOwner.LifetimeShort h g mode (lock.state u).owner.issued.size ∧
    why = NU8BatchOwner.lifetimeRefusal h g mode (lock.state u).owner.issued.size

/-- The selected batch attempt must reach a quota-short group on this
    worker's own plan. A generic late stage with the same error code is not
    a witness to lifetime exhaustion. -/
structure OwnerQuotaWorkerServices (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) (why : Failure) : Prop where
  profile : Profile p q
  close : Live live (closeRefused p)
  mode : ∃ h mode job, BatchSelection p h mode live s ∧
    (∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry → Nonempty (RoundSetup p live entry job)) ∧
    (∀ (config : BatchSetup) step,
      Service live ((config.backend p session h (some check) mode).ordinary.milestone step) ()) ∧
    (∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) u, config.Reached p live q entry job u → Live live (retireLate config)) ∧
    Live live (NU8BatchOwner.reportDocument h) ∧
    (∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) initial, config.Reached p live q entry job initial →
        ∃ c w, ∃ refs : References live, LatePlan q c w ∧ config.Owns refs ∧
          ∀ t, CollectReached (config.backend p session h (some check) mode).ordinary q initial c w.header t → live t →
            BatchQuotaRefusal live config p h check mode
              (Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c w.plan) t why)

theorem owner_quota_worker {p check q session live s why traces record}
    (profile : LocalProfile p check) (effects : Effects p live)
    (services : OwnerQuotaWorkerServices p check q session live s why) (output : RecordOutput live traces record)
    (initial : live s) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) := by
  obtain ⟨h,mode,job,selected,rounds,milestone,retire,report,supplies⟩ := services.mode
  have ops : LateBatchMode p check q session live s h mode job why := by
    refine ⟨selected,rounds,?_,milestone,retire,report⟩
    intro entry entered config initial reached
    obtain ⟨c,w,refs,prior,owned,supply⟩ := supplies entry entered config initial reached
    have exchange := prior.header.exchange (a := config.toSetup) (session := session) profile owned.1
    have delivered := LateHeader.service (b := (config.backend p session h (some check) mode).ordinary)
      prior.header.headerReady prior.header.headerComplete
      (by simpa [BatchSetup.backend,Setup.base,Setup.actionTree,profile.pedersen,profile.sinsemilla] using exchange)
    refine .wire prior delivered rfl ?_
    intro t collectAt alive
    obtain ⟨_,_,_,_,_,current,admitted,signatureRoom,short,sourceCause⟩ := (supply t collectAt alive).reached
    exact ⟨refs,owned,sourceCause.symm ▸ current.quota admitted signatureRoom short⟩
  exact late_worker profile effects ⟨services.profile,.inr ⟨h,mode,job,ops⟩,services.close⟩ output initial

end Zcash.Runtime.NU8AcceptanceSession
