module

public import Zcash.Runtime.NU8SourceOperatingCollectors
public import Zcash.Runtime.NU8SourceOperating
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8AttemptCapacityBatchSource
import all Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.NU8SelectedMixedCapacity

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

/-- At the actual installed token, check room against the already-issued
owner and against the source-selected groups. The row law is only a capacity
bound; it neither asserts a returned row nor supplies a verification bit. -/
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
    ∀ (d : BatchDelivery live config p h (some check) mode lock bp r u) pool limits trace token v,
    BatchWireAt config p h (some check) mode bp u pool d.coins d.scripts limits trace token v → live v →
    (lock.state v).owner.issued.size ≤ h.cap ∧
    Covers (BatchSchedule.available h lock v)
      (BatchSchedule.reservation h (BatchSchedule.groups bp true p.localSapling.isSome)) ∧
    bp.shielded.length ≤ host .recordEntries ∧
    ∀ observed t, batchWire config p h (some check) token limits trace v = .ok (.ok observed) t →
      (observed.map Transport.batchRecordBytes).sum ≤ host .recordBytes

theorem LocalBatchRoom.capacity {live p h mode lock check session q x plan r s job host m}
    (io : LocalBatchRoom live p h mode lock check session q x plan r s job host)
    (profile : NU8SourceSupply.LocalProfile p check)
    (admitted : Admitted m q x plan p.scripts.pq.identity r) :
    ReachedBatchCapacity live p h mode lock (some check) session q x plan r s job host := by
  intro entry read config start configAt c demand b bp u alive collect d pool limits trace token v wire here
  obtain ⟨issued,credit,entries,storage⟩ :=
    io entry read config start configAt c demand u alive collect d pool limits trace token v wire here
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
  · exact Transport.mixedOwners_of_source admitted session (Setup.realization p) config.limits
  · intro axis; cases axis <;> simp [batchRecordReserve]
  · exact .inr (Nat.zero_le _)
  · exact .inr (Nat.zero_le _)
  · intro observed t ran
    have ⟨groups,funded,_⟩ := funded_local_batch_no_send (p := p) (check := check) (limits := limits)
      localOnly issued credit
    obtain ⟨requests,schedule,_,admit,_,_,_,_⟩ := Transport.batch_no_send
      (limits := limits) (rows := ([] : List (Batch.Reply bp))) localOnly
    have encoded : BatchWireAdmission p (some check) bp limits := ⟨requests,schedule,admit⟩
    obtain ⟨answer,w,actual,_,rows,eq,source⟩ := d.wire pool limits trace token v wire encoded _ groups funded here
    rw [eq,ran] at actual
    have same := Except.ok.inj (EST.Out.ok.inj actual).1
    subst rows
    exact (extent observed).mpr ⟨storage observed t ran,(batchRows_length source.checks).symm.trans_le entries⟩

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
    (capacity.capacity profile selected.admitted) io.lifetime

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
    (fun u start => (capacity u start).capacity profile selected.admitted)
    (fun u start => (reached u start).lifetime)

end Zcash.Runtime.NU8SourceOperating
