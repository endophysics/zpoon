module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalBatchSlots
import all Zcash.Runtime.NU8CapacityCheck
import all Zcash.Runtime.NU8LocalBatchOwnerSupply
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8LocalBatchSupply
public import Zcash.Runtime.NU8LocalBatchSupply

public section
namespace Zcash.Runtime.NU8LocalBatch
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8BatchWire
open Parallel.SpendBatch NU8BatchOwner NU8MixedShieldedWire

/-- The selected source-to-row result does not transport safety from other
attempts or erase the conditional assurance. Only its actual retained
observations can discharge this logical projection. -/
theorem counterfactual {bp check mode rows} (source : BatchShieldedSource check mode bp rows)
    (safe : ¬ TranscriptBad (rows.flatMap Batch.Reply.observations)) :
    MixedShielded.Covered bp.shielded (rows.map Batch.Reply.counterfactual) :=
  Batch.scan_sound (fun k j found => by simpa only [Nat.zero_add] using found) source.checks.scan safe

private abbrev singleRequest {bp : Parallel.Plan} (g : Batch.Group bp) : Request bp :=
  ⟨.modern g.modern,0,none,some g⟩

private theorem single_build {bp : Parallel.Plan} {g : Batch.Group bp} {keys : Bool} {limits : Limits}
    (jobs : bp.shielded = [.modern g.modern]) (selected : select bp 0 = some g) (eligible : Batch.eligible g = true) :
    bp.shielded.zipIdx.mapM (requestLocalAction bp limits keys) = .ok [singleRequest g] := by
  have covered : LocalActionCheck.covers (.modern g.modern) = true := by
    simp [LocalActionCheck.covers,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
  simp [jobs,requestLocalAction,covered,selected,eligible,singleRequest,List.zipIdx_cons,List.mapM_cons,
    pure,Except.pure,bind,Except.bind]

private theorem single_admit (g : Batch.Group bp) (limits : Limits) :
    NU8ParallelWire.admitFrom limits.requestBytes Request.packet [singleRequest g] = true := by
  rw [NU8ParallelWire.admitFrom_eq]
  change NU8ParallelWire.admit limits.requestBytes 0 [] = true
  rfl

/-- An eligible source group is not an empty reservation witness. -/
theorem auditAttempts_pos (h : Handle) (g : Batch.Group bp) (nonempty : 0 < g.members.length) :
    0 < h.auditAttempts g := by
  by_contra no
  have empty : g.chunks h.config.width = [] := List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_not_pos no)
  have exactMembers : (g.chunks h.config.width).flatten = g.members := partition_exact h.config.width g.members
  rw [← exactMembers,empty] at nonempty
  cases nonempty

/-- A fully local schedule supplies no child process. The native service
has no reachable call and the exact sum of emitted reply bounds is zero. -/
def NativeSlots.omitted {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h}
    {bp limits native trace full keys}
    (localOnly : ∀ (i : Nat) j, bp.shielded[i]? = some j → LocalActionCheck.covers j = true ∨ keys.isSome = true) :
    NativeSlots live lock bp keys limits native trace full where
  bound := fun _ => 0
  funded := by
    intro _ _
    simp [NU8Framing.permits]
  receive := by
    intro i j r q _ _ _ here built sent _ _
    obtain ⟨_,_,action,sapling⟩ := request_shape here built
    have omitted : r.packet = none := by
      rcases localOnly i j here with covered | keysAt
      · exact (action covered).1
      · cases covered : LocalActionCheck.covers j with
        | true => exact (action covered).1
        | false => exact (sapling covered).2.1 keysAt
    rw [omitted] at sent
    cases sent

/-- Nonempty, eligible locally owned Action dispatch. The actual wire,
with no native sends, returns the positive certificate of its funded owner.
Logical replay still needs the bad-event exclusion on those observations. -/
theorem funded_single_positive {live : NU8Capacity.World → Prop} {h : Handle} {bp : Parallel.Plan}
    {token : Token bp} {lock : LockModel h} {g : Batch.Group bp} {check observe sapling log limits native trace full residual s}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (jobs : bp.shielded = [.modern g.modern]) (selected : select bp 0 = some g) (eligible : Batch.eligible g = true)
    (source : GroupSlot check g) (opened : Idle lock token .conditional s) (hs : live s)
    (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) :
    At (runLocalAction h token limits native trace full residual sapling check observe) s (fun result z =>
      live z ∧ (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ cert, let row := Batch.Reply.localAggregate g (source.action.input.residual (actionOwner bp g.position)) cert
        result = .ok [row] ∧ PositiveUse lock token row z ∧
        (∀ e ∈ cert.entries, (lock.state z).HasEntry e) ∧
        (¬ TranscriptBad cert.observations → MixedShielded.Covered bp.shielded [row.counterfactual])) := by
  have pos := selected_position selected
  have covered : LocalActionCheck.covers (.modern g.modern) = true := by
    simp [LocalActionCheck.covers,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
  simp only [runLocalAction,single_build jobs selected eligible,single_admit g limits,↓reduceIte,
    incremental,show (singleRequest g).packet = none from rfl]
  apply (group_visit (r := singleRequest g) io owner source rfl pos.symm rfl covered eligible opened hs
    session room quota).bind
  intro result z ⟨hz,_,_,charged,row,eq,slot,used,positive⟩
  obtain ⟨cert,rfl⟩ := positive rfl
  rw [eq]
  refine At.pure ⟨hz,charged,cert,rfl,used,?_,?_⟩
  · intro entry seen
    obtain ⟨u,v,ran,rest⟩ := used
    exact rest.hasEntry ((lock.runChecked_entries ran).2 entry seen)
  · intro safe
    have slots : BatchSlotRows .conditional bp 0 bp.shielded
        [.localAggregate g (source.action.input.residual (actionOwner bp g.position)) cert] := by
      rw [jobs]
      exact .cons slot .nil
    exact counterfactual (slots.source (check := check)) (by simpa [Batch.Reply.observations] using safe)

/-- An eligible singleton with a known offending proof still enters the
funded owner first. No successful residual, wire result or skipped debit
is a premise of this refusing execution. -/
theorem funded_single_invalid_proof {live : NU8Capacity.World → Prop} {h : Handle} {bp : Parallel.Plan}
    {token : Token bp} {lock : LockModel h} {g : Batch.Group bp} {check observe sapling log limits native trace full residual s}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (jobs : bp.shielded = [.modern g.modern]) (selected : select bp 0 = some g) (eligible : Batch.eligible g = true)
    {prepared : LocalActionCheck.Prepared (.v7 g.modern)}
    (source : LocalActionCheck.select (.modern g.modern) = .ok (some (.v7 g.modern)))
    (decoded : LocalActionCheck.prepare (.v7 g.modern) = .ok prepared) (invalid : check prepared.input = .invalid)
    (opened : Idle lock token .conditional s) (hs : live s) (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (spends : g.members.all Member.individual = true) :
    At (runLocalAction h token limits native trace full residual sapling check observe) s (fun result z =>
      live z ∧ result = .error (NU8LocalAction.failure (.modern g.modern) .invalidProof) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ (call : CheckedOwnerCall h token) (charges : List Charge),
        LocalRunTrace h token limits native trace full residual sapling check observe s z result [.inr call] ∧
        call.atWorld = s ∧ ReachedCharges h token g s charges ∧ (lock.state s).Charges (lock.state z) charges ∧
        (∃ cert, call.result = .ok (.inr cert)) ∧
        NU8LocalAction.checkResidual check bp.owner.session bp.mixed observe 0 (.modern g.modern) call.afterWorld =
          .ok (.error (NU8LocalAction.failure (.modern g.modern) .invalidProof)) z) := by
  have covered : LocalActionCheck.covers (.modern g.modern) = true := by
    simp [LocalActionCheck.covers,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
  have bad := invalid_modern_residual (owner := actionOwner bp 0) source decoded invalid
  have built := single_build (keys := sapling.isSome) (limits := limits) jobs selected eligible
  have admit := single_admit g limits
  simp only [runLocalAction,built,admit,↓reduceIte,incremental,show (singleRequest g).packet = none from rfl]
  apply (group_residual_refused (r := singleRequest g) io owner rfl covered bad opened hs
    session room quota admitted spends).bind
  intro out z ⟨hz,eq,spent,call,charges,_,atCall,visited,reached,charged,positive,rejected⟩
  rw [eq] at visited ⊢
  have admittedWire : NU8ParallelWire.admit limits.requestBytes 0 ([singleRequest g].filterMap Request.packet) = true := by
    rwa [NU8ParallelWire.admitFrom_eq] at admit
  exact At.pure ⟨hz,rfl,spent,call,charges,
    .visited built admittedWire (.stopLocal rfl visited),atCall,reached,charged,positive,rejected⟩

end Zcash.Runtime.NU8LocalBatch
