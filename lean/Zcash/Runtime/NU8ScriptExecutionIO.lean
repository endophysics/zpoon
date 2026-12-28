module

import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8ScriptDrive
import all Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Experimental.NU8.Authorization.LegacyReplayProofs

public section

namespace Zcash.Runtime.NU8ScriptExecutionIO

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization Zcash.Experimental.NU8.Acceptance
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open NU8ScriptDrive NU8LegacyWork

/-- A trace supplies the actual reply at each suspension, not a purported
truthful list. This includes the returned part of a trace interrupted by IO. -/
private theorem trace_events {call : Nat → VM.Event → IO VM.Event} {good : VM.Event → Prop}
    (attempt : ∀ c, good (.attempt c))
    (hash : ∀ n site a bytes s u v i output t,
      call n (.hash site a bytes .empty) s = .ok (.hash u v i output) t → good (.hash u v i output))
    (verify : ∀ n trial s v digest b t,
      call n (.verify trial .empty false) s = .ok (.verify v digest b) t → good (.verify v digest b))
    {plan prior s result es} (trace : Trace call plan prior s result es) : ∀ e ∈ es, good e := by
  induction trace with
  | done | hashError | verifyError | hashMalformed | verifyMalformed => simp
  | attempt _ ih => exact List.forall_mem_cons.mpr ⟨attempt _, ih⟩
  | hash reply _ ih => exact List.forall_mem_cons.mpr ⟨hash _ _ _ _ _ _ _ _ _ _ reply, ih⟩
  | verify reply _ ih => exact List.forall_mem_cons.mpr ⟨verify _ _ _ _ _ _ _ reply, ih⟩

private def From (used actual : Nat → VM.Event → IO VM.Event) : Prop :=
  ∀ n request s reply t, used n request s = .ok reply t → ∃ w, actual n request w = .ok reply t

private theorem From.shape {used actual} (source : From used actual)
    (shape : NU8ScriptDrive.Associated actual) : NU8ScriptDrive.Associated used := by
  constructor
  · intro n s a bytes world answer nextWorld reply
    obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
    exact shape.1 _ _ _ _ _ _ _ ran
  · intro n trial world answer nextWorld reply
    obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
    exact shape.2 _ _ _ _ _ ran

private theorem direct (call) : From call call := fun _ _ s _ _ ran => ⟨s,ran⟩

private theorem tracked {call} (observed : IO.Ref Nat) : From (NU8ParallelVM.tracked observed call) call :=
  fun _ _ _ _ _ ran => NU8ParallelVM.tracked_reply ran

private def V7Event (backend : ScriptBackend.Backend) (j : Legacy.Job) (e : VM.Event) : Prop :=
  Legacy.scriptEventCheck backend.script e = true ∧
  match e with | .verify _ d _ => d = j.message.val | _ => True

private theorem legacy_events {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job j call plan prior s result es} (source : From call (legacyCall backend id job j))
    (entered : Trace call plan prior s result es) :
    ∀ e ∈ es, V7Event backend j e := by
  refine trace_events (good := V7Event backend j) ?_ ?_ ?_ entered
  · intro; exact ⟨rfl,trivial⟩
  · intro n site a bytes s u v i output t reply
    obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
    exact ⟨(legacy_hash assoc ran).choose_spec.2.2, trivial⟩
  · intro n trial s v digest b t reply
    obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
    obtain ⟨_, same, good⟩ := legacy_verify assoc ran
    cases same
    exact ⟨good,rfl⟩

private theorem legacy_replay_from {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job j events verdict s t call} (source : From call (legacyCall backend id job j))
    (ran : ScriptTrace.drive call (Legacy.program j) #[] s = .ok (events,verdict) t) :
    Legacy.Execution ⟨j,events⟩ verdict ∧ events.all (Legacy.scriptEventCheck backend.script) = true := by
  obtain ⟨_, entered⟩ := trace call (Legacy.program j) #[] s
  rw [ran] at entered
  have good := legacy_events assoc source entered
  cases entered.outcome (source.shape (legacy_associated backend assoc id job j)) with
  | finished path =>
    simp only [List.nil_append] at *
    exact ⟨⟨(VM.execute_iff ..).mp path, fun _ _ _ hit => (good _ hit).2⟩,
      List.all_eq_true.mpr (fun e h => (good e h).1)⟩

private theorem old_replay_from {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {identity job j events verdict s t call} (source : From call (oldCall backend identity job j))
    (ran : ScriptTrace.drive call (OldScript.program j) #[] s = .ok (events,verdict) t) :
    VM.replay (OldScript.program j) events = .ok verdict ∧
      events.all (Legacy.scriptEventCheck backend.script) = true := by
  obtain ⟨es,entered⟩ := trace call (OldScript.program j) #[] s
  rw [ran] at entered
  have good : ∀ e ∈ es, Legacy.scriptEventCheck backend.script e = true := by
    refine trace_events (good := fun e => Legacy.scriptEventCheck backend.script e = true) ?_ ?_ ?_ entered
    · intro; rfl
    · intro n site a bytes s u v i output t reply
      obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
      exact (old_hash assoc ran).choose_spec.2.2
    · intro n trial s v digest b t reply
      obtain ⟨_,ran⟩ := source _ _ _ _ _ reply
      obtain ⟨_, _, _, _, _, checked⟩ := old_verify assoc ran
      exact checked
  cases entered.outcome (source.shape (old_associated backend assoc identity job j)) with
  | finished path =>
    simp only [List.nil_append] at *
    exact ⟨(VM.replay_iff ..).mpr path,List.all_eq_true.mpr good⟩

/-- Either terminal VM verdict has exact V7 execution and the selected
readback. `false` is passed to the continuation, not a provider fallback. -/
theorem legacy_replay {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job j events verdict s t}
    (ran : ScriptTrace.drive (legacyCall backend id job j) (Legacy.program j) #[] s = .ok (events,verdict) t) :
    Legacy.Execution ⟨j,events⟩ verdict ∧ events.all (Legacy.scriptEventCheck backend.script) = true :=
  legacy_replay_from assoc (direct _) ran

/-- Older inputs use the real per-trial message computations in `old_verify`.
Their transaction/version/resolved-vector readback remains `OldScript.finish`. -/
theorem old_replay {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {identity job j events verdict s t}
    (ran : ScriptTrace.drive (oldCall backend identity job j) (OldScript.program j) #[] s = .ok (events,verdict) t) :
    VM.replay (OldScript.program j) events = .ok verdict ∧
      events.all (Legacy.scriptEventCheck backend.script) = true :=
  old_replay_from assoc (direct _) ran

/-- The parallel counter records the ordinal; it cannot change the pending
request, computed answer, or continuation of an individual input. -/
theorem parallel_legacy_replay {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job j observed events verdict s t}
    (ran : NU8ParallelVM.driveLegacy backend id job j observed s = .ok (events,verdict) t) :
    Legacy.Execution ⟨j,events⟩ verdict ∧ events.all (Legacy.scriptEventCheck backend.script) = true :=
  legacy_replay_from (id := id) (job := job) assoc (tracked observed)
    (by simpa only [NU8ParallelVM.driveLegacy,legacyCall] using ran)

theorem parallel_old_replay {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {identity job j observed events verdict s t}
    (ran : NU8ParallelVM.driveOld backend identity job j observed s = .ok (events,verdict) t) :
    VM.replay (OldScript.program j) events = .ok verdict ∧
      events.all (Legacy.scriptEventCheck backend.script) = true :=
  old_replay_from (identity := identity) (job := job) assoc (tracked observed)
    (by simpa only [NU8ParallelVM.driveOld,oldCall] using ran)

end Zcash.Runtime.NU8ScriptExecutionIO
