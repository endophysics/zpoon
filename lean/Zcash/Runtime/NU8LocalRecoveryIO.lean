module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8ParallelRecoveryIO
import all Zcash.Runtime.NU8ParallelRecoveryIO
public import Zcash.Runtime.NU8ParallelIO
import all Zcash.Runtime.NU8ParallelIO
public import Zcash.Runtime.NU8RedJubjubAttempt

@[expose] public section

namespace Zcash.Runtime.NU8LocalRecoveryIO
open Lean Zcash.Experimental.NU8 Acceptance Economics NU8ParallelPool
open NU8ParallelWireIO (thenIO)

/-- The selected serial exchange executes only a Lean calculation and the
one observer write. It never requires the recovery worker to be available. -/
theorem serial {mode binary j log out} (chosen : mode.mode = .lean)
    (ran : Returned (NU8Recovery.selected mode binary j log) out) : out = LocalRecovery.collect j := by
  obtain ⟨s,t,ran⟩ := ran
  have actual : NU8Recovery.selected mode binary j log = (do
      log.modify (NU8Recovery.localRow j (LocalRecovery.run j) :: ·)
      return LocalRecovery.collect j) := by
    simp [NU8Recovery.selected,chosen,LocalRecovery.collect]
  rw [actual] at ran
  obtain ⟨_,_,_,ran⟩ := thenIO ran
  exact (EST.Out.ok.inj ran).1.symm

theorem serial_progress {mode binary j log} (chosen : mode.mode = .lean)
    (observer : Returned (log.modify (NU8Recovery.localRow j (LocalRecovery.run j) :: ·)) ()) :
    Returned (NU8Recovery.selected mode binary j log) (LocalRecovery.collect j) := by
  obtain ⟨s,t,ran⟩ := observer
  refine ⟨s,t,?_⟩
  have actual : NU8Recovery.selected mode binary j log = (do
      log.modify (NU8Recovery.localRow j (LocalRecovery.run j) :: ·)
      return LocalRecovery.collect j) := by
    simp [NU8Recovery.selected,chosen,LocalRecovery.collect]
  rw [actual]
  let flush : IO Unit := log.modify (NU8Recovery.localRow j (LocalRecovery.run j) :: ·)
  change flush s = .ok () t at ran
  change EST.bind flush (fun _ => EST.pure (LocalRecovery.collect j)) s = _
  simp only [EST.bind,ran,EST.pure]

private theorem worker {collect : NU8ParallelWire.RecoveryCollector} {j row}
    (ran : Emitted (NU8ParallelWire.recoverUsing collect) j (.ok row)) :
    ∃ log, Returned (collect j log) row.value.1 := by
  obtain ⟨s,t,run⟩ := emitted_world ran
  change NU8ParallelRecoveryIO.workerUsing collect j s = .ok row t at run
  exact (NU8ParallelRecoveryIO.worker_collected run).1

/-- Once a singleton was joined (including a conclusive local negative),
its reducer returns the actually executed collector, not a second result.
Handle association is a runtime premise; launch success is not asserted. -/
theorem scheduled {pool collect j log out}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : Returned (NU8ParallelWire.recoveryUsing pool collect j log) out) :
    out = .error (.operational "parallel recovery") ∨ ∃ ref, Returned (collect j ref) out := by
  obtain ⟨s,t,ran⟩ := ran
  unfold NU8ParallelWire.recoveryUsing at ran
  obtain ⟨_,u,_,ran⟩ := thenIO ran
  cases skip : (!j.ready || j.actions.isEmpty) with
  | true =>
    simp only [skip,↓reduceIte] at ran
    exact .inr ⟨log,_,_,ran⟩
  | false =>
    simp only [skip,Bool.false_eq_true,↓reduceIte] at ran
    obtain ⟨outcome,_,loop,ran⟩ := thenIO ran
    obtain ⟨rows,done⟩ := run_produces handles positive loop
    cases rows with
    | nil => rcases done.drained with h|h <;> contradiction
    | cons hd tail =>
      have empty : tail = [] := by simpa using done.size
      subst tail
      cases hd with
      | error e =>
        have eq : outcome = .error "parallel worker" := done.result
        subst outcome
        exact .inl (EST.Out.ok.inj ran).1.symm
      | ok row =>
        obtain ⟨job,exactJob,task⟩ := done.slot 0 (.ok row) rfl
        cases exactJob
        have eq : outcome = .ok [row.value] := done.result
        subst outcome
        obtain ⟨_,_,_,ran⟩ := thenIO ran
        cases ran
        exact .inr (worker task)

theorem parallel {pool mode binary j log out} (chosen : mode.mode = .lean)
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : Returned (NU8ParallelWire.recoverySelected pool mode binary j log) out) :
    out = .error (.operational "parallel recovery") ∨ out = LocalRecovery.collect j := by
  rcases scheduled handles positive ran with failure | ⟨_,produced⟩
  · exact .inl failure
  · exact .inr (serial chosen produced)

/-- Successful captured recovery is from the local producer, on the actual
serial call or joined pool slot, after the selected shielded verdict. -/
theorem standalone_recovery {u : NU8ParallelIO.Context} {c p cap k x r}
    (mode : u.providers.recoveryMode.mode = .lean) (handles : Handles)
    (workers : ∀ pool, u.pool = some pool → 0 < pool.plan.owner.limits.workers)
    (seen : NU8ParallelIO.Captured u c p cap k x) (ok : x.recovery = .ok r) :
    LocalRecovery.collect c.job = .ok r := by
  obtain ⟨_,ref,_,_,s,t,actual⟩ := seen.recovery_entry ok
  cases route : u.pool with
  | none =>
    simp only [NU8ParallelIO.recover,route,NU8ParallelIO.engines] at actual
    exact (serial mode ⟨s,t,actual⟩).symm
  | some pool =>
    simp only [NU8ParallelIO.recover,route,NU8ParallelIO.engines] at actual
    rcases parallel mode handles (workers pool route) ⟨s,t,actual⟩ with bad | good
    · cases bad
    · exact good.symm

/-- When both facilities are local, successful captured recovery belongs
to the same candidate and follows a returned local Sapling collector. -/
theorem local_sapling_recovery {u : NU8ParallelIO.Context} {c p cap k x r keys observe localTrace}
    (authorization : u.authorization = some (keys,observe,localTrace))
    (mode : u.providers.recoveryMode.mode = .lean) (handles : Handles)
    (workers : ∀ pool, u.pool = some pool → 0 < pool.plan.owner.limits.workers)
    (seen : NU8ParallelIO.Captured u c p cap k x) (ok : x.recovery = .ok r) :
    LocalRecovery.collect c.job = .ok r ∧
      ∃ es limits trace rows, x.bundles = .ok es ∧ k = some limits ∧
        NU8ParallelIO.Emitted (NU8LocalSapling.run u.session u.pool observe keys localTrace limits
          u.providers.shielded p trace) (.ok (es,rows)) := by
  obtain ⟨es,_,bundles,_,_⟩ := seen.recovery_entry ok
  obtain ⟨limits,trace,rows,quota,reached⟩ := seen.bundle_entry bundles
  rw [NU8ParallelIO.local_bundles authorization] at reached
  exact ⟨standalone_recovery mode handles workers seen ok,es,limits,trace,rows,bundles,quota,reached⟩

/-- In particular, a comparison success necessarily carries the local bytes
and exactly the same bound native reply. No availability follows from this. -/
theorem compare_agreement {j r report out} (ok : NU8Recovery.compare j r report = .ok out) :
    r.replies j = .ok out ∧ report = .valid out := by
  cases report with
  | valid native =>
    by_cases stale : native.job.generation ≠ j.generation
    · simp [NU8Recovery.compare,stale] at ok
    by_cases owner : native.job ≠ j
    · simp [NU8Recovery.compare,stale,owner] at ok
    cases actual : r.replies j with
    | error e => simp [NU8Recovery.compare,stale,owner,actual] at ok
    | ok produced =>
      by_cases agrees : produced = native
      · simp [NU8Recovery.compare,stale,owner,actual,agrees] at ok
        exact ⟨congrArg Except.ok (agrees.trans ok),congrArg NU8Recovery.NativeReport.valid ok⟩
      · simp [NU8Recovery.compare,stale,owner,actual,agrees] at ok
  | invalid owner index =>
    by_cases stale : owner.generation ≠ j.generation
    · simp [NU8Recovery.compare,stale] at ok
    by_cases same : owner ≠ j
    · simp [NU8Recovery.compare,stale,same] at ok
    simp only [NU8Recovery.compare,stale,same,↓reduceIte] at ok
    split at ok <;> try contradiction
    split at ok <;> contradiction

theorem compare_stale {j r report} (stale : (match report with
      | NU8Recovery.NativeReport.valid t => t.job.generation
      | .invalid job _ => job.generation) ≠ j.generation) :
    NU8Recovery.compare j r report = .error (.stale "recovery comparison") := by
  cases report <;> simp [NU8Recovery.compare,stale] at *

theorem compare_keeps_local {j r out} (ok : r.replies j = .ok out) (same : out.job = j) :
    NU8Recovery.compare j r (.valid out) = .ok out := by
  cases stopped : r.refused with
  | some e => simp [LocalRecovery.Run.replies,stopped] at ok
  | none => simp [NU8Recovery.compare,same,ok,stopped]

theorem compare_cannot_rescue {j r report out} {failure : Failure}
    (refused : r.replies j = .error failure) : NU8Recovery.compare j r report ≠ .ok out := by
  intro selected
  have impossible := (compare_agreement selected).1
  rw [refused] at impossible
  contradiction

theorem configured {p session q out} {a : NU8RedJubjub.Admitted q out}
    (mode : p.recoveryMode.mode = .lean) (handles : Handles)
    (executed : NU8RedJubjub.Modes p session a) : LocalRecovery.collect a.candidate.job = .ok a.answers.recovery := by
  obtain ⟨_,_,arrival⟩ := executed.collector.2
  have reached := NU8RedJubjub.configured_recovery arrival
  cases selection : p.workers with
  | none =>
    simp only [selection] at reached
    obtain ⟨_,s,t,ran⟩ := reached a.answers rfl
    exact (serial mode ⟨s,t,ran⟩).symm
  | some width =>
    simp only [selection] at reached
    obtain ⟨_,_,positive,reached⟩ := reached
    obtain ⟨_,s,t,ran⟩ := reached a.answers rfl
    rcases parallel mode handles positive ⟨s,t,ran⟩ with bad | good
    · cases bad
    · exact good.symm

end Zcash.Runtime.NU8LocalRecoveryIO
