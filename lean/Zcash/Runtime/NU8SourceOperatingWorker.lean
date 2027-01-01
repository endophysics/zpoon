module

public import Zcash.Runtime.NU8SourceSupply
import all Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8AttemptCapacity

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity.Selection (ReachedBatchCapacity)

/-- The selected mode supplies services starting at the actual worker entrance.
Batch admission uses the installed owner and per-group room at each wire turn;
it does not ask for, or reset, a lifetime budget. -/
inductive WorkerMode (deterministic : Prop) {live : World → Prop} (refs : References live)
    (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker) (m : Meaning) (q : Scope)
    (block : Block.Result) (x : Prescription) (s : World) (session job : Nat) (plan : MixedShielded.Plan)
    (r : Answers) : Vector → Prop where
  | individual (enabled : Individual p live s) (rounds : Nonempty (WorkerRounds p live s job))
      (inputs : ∀ host, CoveredIndividual host p (some check) m q block session job plan r →
        WorkerPrimitives live p (some check) m q x session job s ∧
          WorkerInputs m refs p (some check) q x session job plan r s) :
      WorkerMode deterministic refs p check m q block x s session job plan r
        (workerShieldedNeed p (some check) session plan r)
  | batch {h mode extra} (lock : NU8BatchOwner.LockModel h)
      (audit : deterministic → mode = .strict)
      (selected : BatchSelection p h mode live s)
      (rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → Nonempty (RoundSetup p live t job))
      (inputs : ∀ host, CoveredWorker host p (some check) m q block session job plan r →
        BatchPrimitives live p h mode (some check) session m q x s job ∧
          BatchWorkerInputs m refs p h mode lock (some check) session q x plan r s job)
      (capacity : ReachedBatchCapacity live p h mode lock (some check) session q x plan r s job extra)
      (lifetime : BatchLifecycle live p h mode lock (some check) session q x plan s job) :
      WorkerMode deterministic refs p check m q block x s session job plan r extra

/-- If the selected worker performed an enabled batch, each conditional entry
has an interpretation in that very owner's retired state. The individual arm
instead proves the entry list empty. -/
inductive OwnerUse (p : NU8Acceptance.Providers) (out : Ready q) : Prop where
  | none (entries : out.assurance.entries = []) : OwnerUse p out
  | batch (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode) (lock : NU8BatchOwner.LockModel h)
      (handle : p.batch = some h)
      (owns : ∃ t, ∀ e ∈ out.assurance.entries, (lock.state t).HasEntry e) : OwnerUse p out

/-- Actual selected worker, after its observation cells are created. The
parent, original bytes and selected invocation determine both the installed
successor and the capacity demand. -/
theorem WorkerMode.complete {m parent generation raw i trees mmr plan original r p check session live
    job world host traces record deterministic extra}
    (profile : NU8SourceSupply.LocalProfile p check)
    (domain : SupportedSource m parent generation raw i)
    (valid : SourceAllowed m parent generation raw i p.scripts.pq.identity)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session (scope parent generation raw)
      (i.fill trees mmr) plan p.scripts.pq.identity original r)
    (sessionWidth : session < 2 ^ 64) (pedersenProfile : Profile p (scope parent generation raw))
    (effects : Effects p live)
    (service : WorkerMode deterministic effects.refs p check m (scope parent generation raw) i.block
      (i.fill trees mmr) world session job plan r extra)
    (cover : Covers host (serial (workerBaseNeed m parent generation raw i p (some check) session job plan r) extra))
    (output : RecordOutput live traces record) (initial : live world) :
    At (selectedWorker p (some check) session traces record (scope parent generation raw)) world
      (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after parent ∧
        Source m (scope parent generation raw) out.after ∧
        (deterministic → out.assurance.entries = []) ∧ OwnerUse p out) := by
  have source := selected.admitted
  have successor := (source.successor domain.faithful domain.initialS domain.initialM valid.time).2
  cases service with
  | individual enabled rounds inputs =>
    have covered := worker_individual_covered domain source.obligations.schedule.prepared cover
    obtain ⟨primitives,operating⟩ := inputs host covered
    have delivered := WorkerInputs.delivered selected sessionWidth domain.generationABI operating
    have ran := individual_complete profile.noConflict profile.actionMode pedersenProfile effects enabled
      (Classical.choice rounds) source domain.faithful domain.initialS domain.initialM valid.time primitives
      (fun entry allowed a u reached obs t observed c hit v opened =>
        Classical.choice (delivered entry allowed a u reached obs t observed c hit v opened)) output initial
    exact ran.weaken fun _ _ ⟨alive,out,result,after,empty⟩ =>
      ⟨alive,out,result,after,after.symm ▸ successor,fun _ => empty,.none empty⟩
  | @batch h mode extra lock audit enabled rounds inputs capacity lifetime =>
    have covered := worker_covered domain source.obligations.schedule.prepared (cover.trans (left _ _))
    obtain ⟨primitives,operating⟩ := inputs host covered
    have delivered := BatchWorkerInputs.delivered source sessionWidth domain.generationABI operating
    have ran := batch_authorized_complete profile.noConflict profile.actionMode pedersenProfile effects enabled
      (fun t read => Classical.choice (rounds t read)) source domain.faithful domain.initialS domain.initialM
      valid.time primitives lock capacity.funded delivered lifetime output
    refine ran.weaken fun _ _ ⟨alive,out,result,after,strict,owned⟩ => ?_
    exact ⟨alive,out,result,after,after.symm ▸ successor,fun yes => strict (audit yes),
      .batch h mode lock enabled.handle owned⟩

end Zcash.Runtime.NU8SourceOperating
