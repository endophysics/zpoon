module

public import Zcash.Runtime.NU8SourceOperatingCollectors
public import Zcash.Runtime.NU8SourceOperating
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8AttemptCapacityBatchSource
import all Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.NU8WorkerSupply
import all Zcash.Runtime.NU8SelectedMixedCapacity
import all Zcash.Runtime.NU8SourceOperatingBatch
import all Zcash.Runtime.NU8LocalBatchSupply
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8RouteCapacity

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open Resources.RouteCapacity Zcash.Runtime.NU8Capacity.Selection

/-- Under the actual local profile the individual shielded tariff contains
typed source records and no native requests, replies or parallel spill. -/
theorem individualShieldedNeed {p check session plan r} (profile : NU8SourceSupply.LocalProfile p check) :
    workerShieldedNeed p (some check) session plan r =
      (⟨Extent.ofSizes [],Extent.ofSizes [],Extent.ofSizes (r.shielded.map Transport.evidenceRecordBytes)⟩ :
        ProviderExtent).vector := by
  apply worker_shielded_no_send (sapling := true) (action := true)
  · simp [Transport.mixedMode,profile.keys_eq]
  · intro j _
    simpa [profile.keys_eq] using profile.localSlot j

/-- The per-invocation tariff has no provider-wire component for local
header, Script, PQ, recovery or tree turns. The original source and actual
parent still determine the validation work and staged workspace. -/
theorem localExchangeNeed {p check session plan r} (profile : NU8SourceSupply.LocalProfile p check) :
    workerExchangeExtent p (some check) session plan r = .zero := by
  simp [workerExchangeExtent,profile.wholeLocal]

/-- The selected individual branch at its actual worker entrance. The two
rounds bind one ABI-limited job id; sink ownership is about that allocation,
not about an arbitrary log or an arbitrary prepared candidate. -/
structure IndividualHost {live : World → Prop} (refs : References live)
    (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker) (m : Meaning) (q : Scope)
    (x : Prescription) (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) (s : World) : Prop where
  entered : Individual p live s
  rounds : Nonempty (WorkerRounds p live s job)
  sinks : ∀ entry, Individual.Entered p s entry → ∀ a u, SetupReach p live q entry job a u → PrimitiveSinks refs a
  collector : ∀ entry, Individual.Entered p s entry → ∀ a u, SetupReach p live q entry job a u →
    ∀ obs t, ObservationAt p (some check) u obs t → ∀ c, Demanded q x c →
    ∀ v, CollectReached (a.backend p (some check) session obs) q t c x.header v →
    ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
      c.prepared.proposal = .ok coins → Nonempty (OrdinaryHost refs a p check session c plan r v coins)

/-- Assembles the worker's actual individual operating turn. None of its
sources supply successful header, tree, Script or shielded producer calls. -/
theorem IndividualHost.mode {m q x plan original r p check session job start live deterministic} {refs : References live}
    (io : IndividualHost refs p check m q x session job plan r start)
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r) :
    WorkerMode deterministic refs p check m q x.block x start session job plan r
      (workerShieldedNeed p (some check) session plan r) :=
  .individual io.entered io.rounds (fun _ _ => ⟨workerPrimitives profile concrete selected.admitted.toPreparedSource io.sinks,
    workerInputs profile concrete selected io.collector⟩)

/-- This enabled lane receives the real mode read, round allocations and live
claim/retirement effects. Fixed strict and conditional instances both use
this contract, without supplying an issued proof or aggregate certificate. -/
structure BatchHostAt {live : World → Prop} (refs : References live)
    (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker) (h : NU8BatchOwner.Handle)
    (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h) (m : Meaning) (q : Scope)
    (x : Prescription) (session job : Nat) (plan : MixedShielded.Plan) (r : Answers) (s : World) : Prop where
  selected : BatchSelection p h mode live s
  rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → Nonempty (RoundSetup p live t job)
  sinks : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry → ∀ cfg u,
    BatchSetup.Reached cfg p live q entry job u → PrimitiveSinks refs cfg.toSetup
  collector : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ cfg setup, BatchSetup.Reached cfg p live q entry job setup → ∀ c, Demanded q x c →
    let b := cfg.backend p session h (some check) mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) cfg.limits c plan
    ∀ u, live u → CollectReached b.ordinary q setup c x.header u →
    ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
      c.prepared.proposal = .ok coins → Nonempty (BatchHost refs cfg p h check mode lock bp r u coins)
  lifetime : BatchLifecycle live p h mode lock (some check) session q x plan s job

/-- Only logical record storage remains for a fully local shielded batch.
The current owner's ticket/member reserve is computed from the scheduler's
actual groups, while record storage follows the typed rows that are retained. -/
def batchRecordReserve (host : Vector) : Vector
  | .recordBytes => host .recordBytes
  | .recordEntries => host .recordEntries
  | _ => 0

/-- Pre-execution reserve for local typed rows and, only in conditional mode,
the prospective owner journal. No successful reply is needed to price it.
The source plan supplies the row count, including an unentered suffix. -/
def localBatchNeed (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode) (issued : Nat)
    (bp : Parallel.Plan) (sapling : Bool) (source : List MixedShielded.Evidence) : Vector
  | .recordBytes => (source.map Transport.evidenceRecordBytes).sum +
      h.scheduleRecordNeed mode issued (BatchSchedule.groups bp true sapling)
  | .recordEntries => bp.shielded.length
  | _ => 0

/-- At the actual installed token, physical record storage must cover the
selected source schedule. Distinct from bytes, ticket credit and member
quota come from the same authoritative owner that will run the batch. -/
def LocalBatchRoom (live : World → Prop) (p : NU8Acceptance.Providers)
    (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h)
    (check : LocalActionCheck.Checker) (session : Nat) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (s : World) (job : Nat) (host : Vector) : Prop :=
  ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
    ∀ c, Demanded q x c →
    let b := config.backend p session h (some check) mode
    let bp := Parallel.Plan.ofPrepared session (Setup.realization p) config.limits c plan
    ∀ u, live u → CollectReached b.ordinary q start c x.header u →
    ∀ coins, TypedCoinReport.reportDocument (collectorId session c) c.prepared.request.parent
      c.prepared.proposal = .ok coins →
    ∀ pool scripts limits trace token v,
    BatchWireAt config p h (some check) mode bp u pool coins scripts limits trace token v → live v →
    Covers (BatchSchedule.available h lock v)
      (BatchSchedule.reservation h (BatchSchedule.groups bp true p.localSapling.isSome)) ∧
    Covers host (localBatchNeed h mode (lock.state v).owner.issued.size bp p.localSapling.isSome r.shielded)

theorem LocalBatchRoom.capacity {live p h mode lock check session q x plan r s job host m original}
    {refs : References live}
    (io : LocalBatchRoom live p h mode lock check session q x plan r s job host)
    (worker : BatchHostAt refs p check h mode lock m q x session job plan r s)
    (profile : NU8SourceSupply.LocalProfile p check)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) plan) :
    ReachedBatchCapacity live p h mode lock (some check) session q x plan r s job host := by
  intro entry read config start configAt c demand b bp u alive collect d pool limits trace token v wire here
  obtain ⟨credit,storage⟩ :=
    io entry read config start configAt c demand u alive collect d.coins d.coinReport pool d.scripts limits trace token v wire here
  have issued := (lock.state v).owner.bounded
  have localOnly : ∀ j ∈ bp.shielded, Transport.localSlot p.localSapling.isSome true j = true :=
    fun j _ => profile.localSlot j
  have noNative : Transport.residualJobs p.localSapling.isSome true bp.shielded = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    simp [localOnly j mem]
  have extent (rows : List (Batch.Reply bp)) :
      Covers (batchRecordReserve host)
        (Transport.batchMixedExtent bp p.localSapling.isSome true rows).vector ↔
      (rows.map Transport.batchRecordBytes).sum ≤ host .recordBytes ∧ rows.length ≤ host .recordEntries := by
    obtain ⟨_,_,_,_,req,reply,bytes,count⟩ := Transport.batch_no_send (limits := limits) (rows := rows) localOnly
    constructor
    · intro covers
      exact ⟨bytes ▸ covers .recordBytes,count ▸ covers .recordEntries⟩
    · rintro ⟨b,n⟩ axis
      cases axis <;> simp [ProviderExtent.vector, batchRecordReserve, req, reply, bytes, count, Extent.ofSizes, b,n]
  refine ⟨?_,?_,issued,credit,batchRecordReserve host,?_,(extent []).mpr (by simp),?_,?_,?_⟩
  · rw [show (some check : Action).isSome = true from rfl, noNative]
    simp [Transport.MixedItems]
  · exact Transport.mixedOwners_of_source selected.admitted session (Setup.realization p) config.limits
  · intro axis; cases axis <;> simp [batchRecordReserve]
  · exact .inr (Nat.zero_le _)
  · exact .inr (Nat.zero_le _)
  · intro observed t ran
    have funded := BatchSchedule.funded issued credit
    obtain ⟨requests,schedule,omits,admit,_,_,_,_⟩ := Transport.batch_no_send
      (limits := limits) (rows := ([] : List (Batch.Reply bp))) localOnly
    simp only [↓reduceIte] at schedule
    have groups := BatchSchedule.local_groups
      (show BatchSchedule.localRequests bp limits p.localSapling.isSome = .ok requests from schedule)
    have packets : ∀ request ∈ requests, NU8BatchWire.Request.packet request = none := by
      intro request mem
      have emit := List.mem_map_of_mem (f := NU8BatchWire.Request.emit) mem
      rw [omits] at emit
      simp only [NU8BatchWire.Request.packet, (List.eq_of_mem_replicate emit),Option.map_none]
    have sourceRows : NU8LocalBatch.RecordSchedule p.localSapling check bp 0 bp.shielded r.shielded := by
      apply NU8LocalBatch.RecordSchedule.ofSlots
        (ActionLocalSelection.check_length (selected.actionGate check rfl))
      intro i j e atJob atRow
      simp only [Nat.zero_add]
      by_cases cover : LocalActionCheck.covers j = true
      · obtain ⟨a,rfl,exactRun⟩ := selected.actionAt rfl atJob atRow cover
        exact .action cover exactRun
      · have pool : j.pool = .sapling := by
          simpa [LocalActionCheck.covers] using Bool.eq_false_of_not_eq_true cover
        have sapling := selected.saplingSource i j e atJob atRow
        cases e with
        | localSapling a =>
          obtain ⟨keys,picked,exactRun⟩ := sapling
          exact .sapling pool picked exactRun
        | mk | localAction | conditionalAction =>
          exact (sapling (by simp [profile.keys_eq]) pool).elim
    obtain ⟨collector⟩ := worker.collector entry read config start configAt c demand u alive collect d.coins d.coinReport
    obtain ⟨effects⟩ := collector.wire pool limits trace token v d.scripts wire here
    have checked := (effects.supply (p := p) (limits := limits) (trace := trace) profile
      (show NU8SelectedEvidence.Realization m p.localSapling (some check) bp.mixed from realization)).run_records
        (residual := NU8Acceptance.batchResidualCheck (config.toSetup.observers p (some check)))
        (native := p.shielded) (full := NU8Acceptance.batchFullCheck p (config.toSetup.observers p (some check)))
        here schedule admit (by rw [groups]; exact funded.1) (by rw [groups]; exact funded.2)
    obtain ⟨answer,w,actual,_,rows,eq,source,_,priced⟩ := checked
    rw [eq] at actual
    have identical : batchWire config p h (some check) token limits trace v = .ok (.ok rows) w := actual
    rw [ran] at identical
    cases Except.ok.inj (EST.Out.ok.inj identical).1
    have bound := priced packets r.shielded sourceRows
    rw [groups] at bound
    exact (extent observed).mpr ⟨bound.trans (storage .recordBytes),
      (batchRows_length source.checks).symm.trans_le (storage .recordEntries)⟩

/-- Pure specialization of the two batch modes. The quota belongs to the
same lock whose selected handle will run the batch. -/
theorem BatchHostAt.mode {m q x plan original r p check session job start live deterministic mode h lock extra}
    {refs : References live} (io : BatchHostAt refs p check h mode lock m q x session job plan r start)
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) plan)
    (assessment : deterministic → mode = .strict)
    (capacity : LocalBatchRoom live p h mode lock check session q x plan r start job extra) :
    WorkerMode deterministic refs p check m q x.block x start session job plan r extra :=
  .batch lock assessment io.selected io.rounds (fun _ _ =>
    ⟨batchPrimitives profile concrete selected.admitted.toPreparedSource io.sinks,
      batchWorkerInputs profile concrete selected.admitted realization io.collector⟩)
    (capacity.capacity io profile selected realization) io.lifetime

/-- Selector version of the ordinary specialization. Effects are requested
only after the selector's own observation references have been created. -/
theorem individualServices {m q x plan original r p check session job s live deterministic} {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (reached : ∀ u, ModernStart s u → IndividualHost refs p check m q x session job plan r u) :
    SelectedServices deterministic refs p (some check) m q x.block x s session job plan r
      (workerShieldedNeed p (some check) session plan r) :=
  .individual (fun u start _ => ⟨(reached u start).entered,(reached u start).rounds⟩) (fun _ _ u start =>
    let io := reached u start
    ⟨workerPrimitives profile concrete selected.admitted.toPreparedSource io.sinks,
      workerInputs profile concrete selected io.collector⟩)

/-- Selector version of the batch specialization; owner and capacity are
carried through the actual world returned by the selector's setup. -/
theorem batchServices {m q x plan original r p check session job s live deterministic h mode lock extra}
    {refs : References live}
    (profile : NU8SourceSupply.LocalProfile p check) (concrete : ConcreteMeanings m)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (realization : NU8SelectedEvidence.Realization m p.localSapling (some check) plan)
    (assessment : deterministic → mode = .strict)
    (reached : ∀ u, ModernStart s u → BatchHostAt refs p check h mode lock m q x session job plan r u)
    (capacity : ∀ u, ModernStart s u → LocalBatchRoom live p h mode lock check session q x plan r u job extra) :
    SelectedServices deterministic refs p (some check) m q x.block x s session job plan r extra :=
  .batch lock assessment (fun u start _ => ⟨(reached u start).selected,(reached u start).rounds⟩)
    (fun _ _ u start =>
      let io := reached u start
      ⟨batchPrimitives profile concrete selected.admitted.toPreparedSource io.sinks,
        batchWorkerInputs profile concrete selected.admitted realization io.collector⟩)
    (fun u start => (capacity u start).capacity (reached u start) profile selected realization)
    (fun u start => (reached u start).lifetime)

end Zcash.Runtime.NU8SourceOperating
