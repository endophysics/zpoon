module

public import Zcash.Runtime.NU8LateChecks
public import Zcash.Runtime.NU8RecoverySupply
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8ParallelDispatch
import all Zcash.Runtime.NU8RecoverySupply
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance Economics NU8Capacity NU8AttemptCapacity
open NU8RecoverySupply (PoolIO recoveryWorker recoveryDriver)

abbrev noteFailure (i : Nat) (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop) : Failure :=
  (LocalRecovery.Refusal.note i stop).failure

private theorem failedWorker {q c i stop live} {p : NU8Acceptance.Providers}
    (prepared : PreparedFrom Digest.sha q c) (source : LateRecovery.Refuses c.job i stop)
    (selected : p.recoveryMode.mode = .lean) (refs : References live) {s} (hs : live s) :
    At (recoveryWorker p c.job) s (fun row t => row.value.1 = .error (noteFailure i stop) ∧ live t) := by
  unfold recoveryWorker NU8ParallelWire.recoverUsing
  apply (refs.allocOwned ([] : List Json) s hs).bind
  intro trace u ⟨owned,hu⟩
  apply (recoveryGateRefuses selected prepared source (fun f => refs.modify trace f owned) u hu).bind
  intro recovered v ⟨refused,hv⟩
  subst recovered
  apply (refs.read trace v hv).bind
  intro _ _ alive
  exact At.pure ⟨rfl,alive⟩

private theorem failedTask {q c i stop live} {p : NU8Acceptance.Providers}
    (prepared : PreparedFrom Digest.sha q c) (source : LateRecovery.Refuses c.job i stop)
    (selected : p.recoveryMode.mode = .lean) (refs : References live)
    {s t result} (hs : live s) (ran : (recoveryWorker p c.job).toBaseIO s = ⟨result,t⟩) :
    ∃ row, result = .ok row ∧ row.value.1 = .error (noteFailure i stop) := by
  obtain ⟨row,u,h,answer,_⟩ := failedWorker prepared source selected refs hs
  simp only [EIO.toBaseIO,h,ST.Out.mk.injEq] at ran
  exact ⟨row,ran.1.symm,answer⟩

/-- The actual singleton worker task may return a consensus refusal as its
    value. Successful task dispatch/join is not successful note recovery. -/
private theorem failedPool {q c i stop live} {p : NU8Acceptance.Providers} {pool}
    (prepared : PreparedFrom Digest.sha q c) (source : LateRecovery.Refuses c.job i stop)
    (selected : p.recoveryMode.mode = .lean) (refs : References live) (io : PoolIO live p pool c.job)
    (positive : 0 < pool.plan.owner.limits.workers) {s} (hs : live s) :
    At (NU8ParallelPool.run pool "recovery" [c.job] (fun _ => (0,0))
      (NU8ParallelWire.recoverUsing (NU8Recovery.selected p.recoveryMode p.shielded)))
      s (fun result t => ∃ rows, result = .ok [(.error (noteFailure i stop),rows)] ∧ live t) := by
  unfold NU8ParallelPool.run
  cases workers : pool.plan.owner.limits.workers with
  | zero => simp [workers] at positive
  | succ extra =>
    let d := recoveryDriver p pool
    change At (do
      let cut ← (NU8ParallelDispatch.run d extra 0 [c.job] {} : BaseIO _)
      pure (NU8ParallelPool.finish cut)) s _
    cases sent : d.launch 0 c.job s with
    | mk h u =>
      have hu := io.launched sent hs
      cases got : d.wait h u with
      | mk receipt t =>
        obtain ⟨ht,before,after,hw,ran⟩ := io.joined sent got hu
        obtain ⟨row,answer,result⟩ := failedTask prepared source selected refs hw ran
        cases seen : d.observe h receipt false t with
        | mk observed v =>
          cases observed
          have hv := io.observed sent seen ht
          have cut : NU8ParallelDispatch.run d extra 0 [c.job] {} s = ⟨d.push {} receipt,v⟩ := by
            rw [NU8ParallelDispatch.run.eq_def]
            have openCut : d.closed {} = false := rfl
            simp only [openCut,Bool.false_eq_true,↓reduceIte]
            have issue : NU8ParallelDispatch.issue d 0 (extra + 1) [c.job] s =
                ⟨⟨[⟨0,c.job,h⟩],[],1,by simp,by simp⟩,u⟩ := by
              cases extra <;> simp only [NU8ParallelDispatch.issue] <;>
                rw [NU8ParallelDispatch.bind_eq _ _ sent] <;> rfl
            rw [NU8ParallelDispatch.bind_eq _ _ issue]
            have drained : NU8ParallelDispatch.drain d {} [⟨0,c.job,h⟩] u = ⟨d.push {} receipt,v⟩ := by
              simp only [NU8ParallelDispatch.drain]
              rw [NU8ParallelDispatch.bind_eq _ _ got,openCut,NU8ParallelDispatch.bind_eq _ _ seen]
              rfl
            rw [NU8ParallelDispatch.bind_eq _ _ drained,NU8ParallelDispatch.run.eq_def]
            rfl
          refine ⟨.ok [(.error (noteFailure i stop),row.value.2)],v,?_,_,rfl,hv⟩
          have value : row.value = (.error (noteFailure i stop),row.value.2) := Prod.ext result rfl
          apply bind_run (NU8RecoverySupply.lifted cut)
          change EST.Out.ok (NU8ParallelPool.finish
            (NU8ParallelPool.push (16 * 1024 * 1024) {} receipt.reply)) v = _
          rw [answer]
          change EST.Out.ok (Except.ok [row.value]) v = _
          rw [value]

/-- Return the same refusal and the actual worker's diagnostic rows to the
    original trace cell. `PoolIO` describes task identity and advancement
    alone; it never promises the payload returned by the pool. -/
theorem pooledRecoveryRefuses {q c i stop live} {p : NU8Acceptance.Providers} {pool}
    (prepared : PreparedFrom Digest.sha q c) (source : LateRecovery.Refuses c.job i stop)
    (selected : p.recoveryMode.mode = .lean) (refs : References live)
    (trace : IO.Ref (List Json)) (owned : refs.owns trace) (io : PoolIO live p pool c.job)
    (positive : 0 < pool.plan.owner.limits.workers) {s} (hs : live s) :
    At (NU8ParallelWire.recoverySelected pool p.recoveryMode p.shielded c.job trace)
      s (fun out t => out = .error (noteFailure i stop) ∧ live t) := by
  unfold NU8ParallelWire.recoverySelected NU8ParallelWire.recoveryUsing
  apply (io.mark s hs).bind
  intro _ u hu
  have extracted := LocalRecoverySource.extracted prepared.policy
  have ready : c.job.ready = true := by rw [prepared.job]; exact extracted.selected.ready
  have someAction := source.rows.nonempty
  simp only [ready,someAction,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  apply (failedPool prepared source selected refs io positive hu).bind
  intro results v ⟨rows,done,hv⟩
  subst results
  apply (refs.write trace rows owned v hv).bind
  intro _ _ alive
  exact At.pure ⟨rfl,alive⟩

/-- Both serial and pooled recovery consume the same original prepared job.
    Only the buffered route needs the real task and join supplies. -/
inductive RecoveryLane (live : World → Prop) (p : NU8Acceptance.Providers) (job : RecoveryJob) :
    Option NU8ParallelPool.Pool → Prop where
  | serial : RecoveryLane live p job none
  | pooled {pool} : PoolIO live p pool job → 0 < pool.plan.owner.limits.workers →
      RecoveryLane live p job (some pool)

def selectedRecovery (p : NU8Acceptance.Providers) (pool : Option NU8ParallelPool.Pool) :
    NU8ParallelWire.RecoveryCollector :=
  match pool with
  | none => NU8Recovery.selected p.recoveryMode p.shielded
  | some workers => NU8ParallelWire.recoverySelected workers p.recoveryMode p.shielded

theorem RecoveryLane.refuses {q c i stop live} {p : NU8Acceptance.Providers} {pool}
    (lane : RecoveryLane live p c.job pool) (prepared : PreparedFrom Digest.sha q c)
    (source : LateRecovery.Refuses c.job i stop) (selected : p.recoveryMode.mode = .lean)
    (refs : References live) (trace : IO.Ref (List Json)) (owned : refs.owns trace) {s} (hs : live s) :
    At (selectedRecovery p pool c.job trace) s (fun out t => out = .error (noteFailure i stop) ∧ live t) := by
  cases lane with
  | serial => exact recoveryGateRefuses selected prepared source (fun f => refs.modify trace f owned) s hs
  | pooled io positive => exact pooledRecoveryRefuses prepared source selected refs trace owned io positive hs

end Zcash.Runtime.NU8AcceptanceSession
