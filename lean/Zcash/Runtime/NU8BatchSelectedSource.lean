module

public import Zcash.Runtime.NU8WorkerCapacity
public import Zcash.Runtime.NU8SelectedEvidence
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8RouteCapacity

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection
open Lean Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.Historical NU8AttemptCapacity

/-- The selected wire's exact funded inventory, at the world after the
original token is installed. There is no fresh credit on retry. -/
abbrev ReachedBatchCapacity (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h)
    (check : Action) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (s : World) (job : Nat) (host : Vector) :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    ∀ c, Demanded q x c →
    let b := config.backend p session h check mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ u, live u → CollectReached b.ordinary q start c x.header u →
    ∀ (d : BatchDelivery live config p h check mode lock bp r u) pool limits trace token v,
    BatchWireAt config p h check mode bp u pool d.coins d.scripts limits trace token v → live v →
    Transport.MixedItems bp.mixed (Transport.residualJobs p.localSapling.isSome check.isSome bp.shielded)
        (min NU8MixedShieldedWire.productionLimits.itemBound limits.itemBound) ∧
      Transport.MixedOwners bp.mixed ∧
      (lock.state v).owner.issued.size ≤ h.cap ∧
      Covers (BatchSchedule.available h lock v)
        (BatchSchedule.reservation h (BatchSchedule.groups bp check.isSome p.localSapling.isSome)) ∧
      ∃ reserved : Vector, Covers host reserved ∧
        Covers reserved (Transport.batchMixedExtent bp p.localSapling.isSome check.isSome []).vector ∧
        (limits.requestBytes = 0 ∨ reserved .requestBytes ≤ limits.requestBytes) ∧
        (limits.outputBytes = 0 ∨ reserved .replyBytes ≤ limits.outputBytes) ∧
        ∀ observed t, batchWire config p h check token limits trace v = .ok (.ok observed) t →
          Covers reserved (Transport.batchMixedExtent bp p.localSapling.isSome check.isSome observed).vector

theorem ReachedBatchCapacity.weaken {live p h mode lock check session q x plan r s job host larger}
    (capacity : ReachedBatchCapacity live p h mode lock check session q x plan r s job host)
    (cover : Covers larger host) :
    ReachedBatchCapacity live p h mode lock check session q x plan r s job larger := by
  intro entry read config start configAt c demand _ _ u hu collect d pool limits trace token v wire hv
  obtain ⟨items,owner,issued,credit,reserved,partition,rest⟩ :=
    capacity entry read config start configAt c demand u hu collect d pool limits trace token v wire hv
  exact ⟨items,owner,issued,credit,reserved,cover.trans partition,rest⟩

theorem ReachedBatchCapacity.funded {live p h mode lock check session q x plan r s job host}
    (capacity : ReachedBatchCapacity live p h mode lock check session q x plan r s job host) :
    BatchFunding live p h mode lock check session q x plan r s job := by
  intro entry read config start configAt c demand _ _ u hu collect d pool limits trace token v wire hv
  obtain ⟨items,owner,issued,room,_,_,covered,request,reply,_⟩ :=
    capacity entry read config start configAt c demand u hu collect d pool limits trace token v wire hv
  obtain ⟨slots,selected,admitted⟩ :=
    Transport.batchAdequate items owner (Transport.MixedQuotas.of_host covered request reply)
  obtain ⟨requests,built,admit⟩ := Transport.batchProducer_admits selected admitted
  refine ⟨?_,_,BatchSchedule.source_funded (rows := requests) ?_ issued room⟩
  · exact ⟨requests,built,admit⟩
  · cases check <;>
      simpa only [BatchSchedule.ordinaryRequests,BatchSchedule.localRequests,Option.isSome_none,
        Option.isSome_some,Bool.false_eq_true,↓reduceIte] using built

/-- A no-send local Action batch still needs funded groups on its live owner.
The item bound and request/reply byte settings are unrestricted because no
slot enters the native encoder. This applies to strict and conditional
group execution without assuming a successful batch result. -/
theorem funded_local_batch_no_send {p : NU8Acceptance.Providers} {check bp limits h lock s}
    (selected : ∀ job ∈ bp.shielded, Transport.localSlot p.localSapling.isSome true job = true)
    (issued : (lock.state s).owner.issued.size ≤ h.cap)
    (room : Covers (BatchSchedule.available h lock s)
      (BatchSchedule.reservation h (BatchSchedule.groups bp true p.localSapling.isSome))) :
    NU8AttemptCapacity.batchGroups p (some check) bp limits =
      .ok (BatchSchedule.groups bp true p.localSapling.isSome) ∧
    NU8AttemptCapacity.Funded h lock (BatchSchedule.groups bp true p.localSapling.isSome) s ∧
    (Transport.batchMixedExtent bp p.localSapling.isSome true []).replies.bytes = 0 := by
  obtain ⟨requests,built,_,_,_,reply,_⟩ := Transport.batch_no_send (limits := limits) (rows := []) selected
  obtain ⟨groups,funded⟩ := BatchSchedule.source_funded (p := p) (check := some check)
    (rows := requests) (by exact built) issued room
  exact ⟨groups,funded,congrArg Extent.bytes reply⟩

/-- The capacity and availability laws for the enabled branch of a recorded
modern edge. Both rounds start after the actual mode read. -/
structure ModernBatchEdge (live : World → Prop) (atWorld : World) (m : Meaning) (s : State)
    (g : Nat) (raw : Zcash.Chain.Historical.Branch.Input) (i : SourceHistory.Input)
    (x : Prescription) (p : NU8Acceptance.Providers) (old : BranchProbe.Providers)
    (action : Action) (attempts : Report.Attempts)
    (memo : Option (IO.Ref ProtocolSinsemilla.Memo)) (budget session job : Nat) (host : Vector)
    (plan : MixedShielded.Plan) (r : Answers)
    (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h) : Prop where
  run : ∀ u, ModernStart atWorld u → live u → BatchSelection p h mode live u ∧
    (∀ entry, NU8BatchOwner.mode h u = .ok (some mode) entry → Nonempty (RoundSetup p live entry job))
  cover : Covers host (workerBaseNeed m s g raw i p action session job plan r)
  spool : ModernSpool live attempts (modernPreparation old p action memo budget session (scope s g raw)) atWorld host
  primitives : CoveredWorker host p action m (scope s g raw) i.block session job plan r →
    ∀ u, ModernStart atWorld u → BatchPrimitives live p h mode action session m (scope s g raw) x u job
  collectors : CoveredWorker host p action m (scope s g raw) i.block session job plan r →
    ∀ u, ModernStart atWorld u → BatchCollectors live p h mode lock action session (scope s g raw) x plan r u job
  capacity : ∀ u, ModernStart atWorld u →
    ReachedBatchCapacity live p h mode lock action session (scope s g raw) x plan r u job host
  lifecycle : ∀ u, ModernStart atWorld u →
    BatchLifecycle live p h mode lock action session (scope s g raw) x plan u job
  confirm : ∀ supervisor, p.sapling.supervision = some supervisor →
    ModernConfirmation live p action session (scope s g raw) atWorld supervisor

/-- A funded enabled batch reaches the real recorded validator, including
its one-shot live claim and retirement, with the original prescribed
source successor and conditional observations in the same owner's ledger. -/
theorem reached_batch_source_at {m s g raw i trees mmr plan r live p action session old attempts memo budget
    atWorld job host h mode lock}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (source : Admitted m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r)
    (room : g < budget) (ready : ModernReady p)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p action)
    (profile : Profile p (scope s g raw)) (effects : Effects p live)
    (edge : ModernBatchEdge live atWorld m s g raw i (i.fill trees mmr) p old action attempts memo budget session job
      host plan r h mode lock)
    (initial : live atWorld) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
      atWorld (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after ∧
          (mode = .strict → out.assurance.entries = []) ∧
          ∃ retiredAt, ∀ e ∈ out.assurance.entries, (lock.state retiredAt).HasEntry e) := by
  have covered := worker_covered domain source.obligations.schedule.prepared edge.cover
  have successor := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  apply reached_modern room _ edge.spool
  refine prepared_modern (old := old) (action := action) (memo := memo) (session := session)
    (q := scope s g raw) (post := fun result =>
      ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after ∧
        (mode = .strict → out.assurance.entries = []) ∧
          ∃ retiredAt, ∀ e ∈ out.assurance.entries, (lock.state retiredAt).HasEntry e)
    room ready effects.refs edge.confirm ?_ ?_ initial
  · intro result ⟨_,accepted,_⟩
    rw [accepted]
    rfl
  · intro traces extras u entered hu emit
    obtain ⟨selected,rounds⟩ := edge.run u entered hu
    have ran := batch_authorized_complete (traces := traces) noConflict actionMode profile effects selected
      (fun entry read => Classical.choice (rounds entry read)) source domain.faithful domain.initialS domain.initialM
      valid.time (edge.primitives covered u entered) lock (edge.capacity u entered).funded
      (edge.collectors covered u entered) (edge.lifecycle u entered) emit
    refine ran.weaken fun _ _ ⟨alive,prescribed⟩ => ?_
    unfold PrescribedOut at prescribed
    obtain ⟨out,result,after,strict,owned⟩ := prescribed
    exact ⟨alive,out,result,after,after.symm ▸ successor,strict,owned⟩

/-- Derive the selected local witness from its primitive source judgments
before using the enabled recorded path. A conditional row is still
provided by the actual batched wire, not by the local evidence conversion. -/
theorem reached_local_batch_source_at {m s g raw i trees mmr plan r live p action session old attempts memo budget
    atWorld job host h mode lock}
    (domain : SupportedSource m s g raw i)
    (valid : SourceAllowed m s g raw i p.scripts.pq.identity)
    (source : Admitted m (scope s g raw) (i.fill trees mmr) plan p.scripts.pq.identity r)
    (localSource : NU8SelectedEvidence.Realization m p.localSapling action plan)
    (room : g < budget) (ready : ModernReady p)
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (actionMode : ActionMode p action)
    (profile : Profile p (scope s g raw)) (effects : Effects p live)
    (edge : ∀ selected, NU8SelectedEvidence.Selected m p.localSapling action session (scope s g raw)
      (i.fill trees mmr) plan p.scripts.pq.identity r selected →
      ModernBatchEdge live atWorld m s g raw i (i.fill trees mmr) p old action attempts memo budget session job
        host plan selected h mode lock)
    (initial : live atWorld) :
    At ((recordedValidators old p action attempts id (fun _ => none) memo budget).modern session (scope s g raw))
      atWorld (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after s ∧ Source m (scope s g raw) out.after ∧
          (mode = .strict → out.assurance.entries = []) ∧
          ∃ retiredAt, ∀ e ∈ out.assurance.entries, (lock.state retiredAt).HasEntry e) := by
  obtain ⟨selected,witness⟩ := localSource.admitted session source
  exact reached_batch_source_at domain valid witness.admitted room ready noConflict actionMode
    profile effects (edge selected witness) initial

end Zcash.Runtime.NU8Capacity.Selection
