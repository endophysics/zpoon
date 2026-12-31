module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8ParallelDispatch
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.NU8ParallelResults
import all Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelVisits
public import Zcash.Runtime.NU8CapacityIO

@[expose] public section
namespace Zcash.Runtime.NU8ParallelScriptOwnership

open Zcash.Experimental.NU8 Acceptance Authorization
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open NU8Capacity (World At Service)
open NU8ParallelVM NU8ParallelPool NU8ParallelResults

/-- The dedicated scheduler passes back what the issued callback actually
returned from its worker world. This law applies to a matching launch and
wait; it says nothing about the result (which can even be an exception). -/
def Starts (pool : Pool) (family : String) (site : J → Nat × Nat)
    (work : J → IO (Entry β)) (cap : Nat) (ready : J → World → Prop) : Prop :=
  NU8ParallelDispatch.Authentic (driver pool family site work cap)
    (fun j r => ∃ s t, ready j s ∧ (work j).toBaseIO s = ⟨r.reply,t⟩)

/-- The actual ordered reduction of joined callbacks. The callback equation
is proved at an issued job and its worker world; no undemanded job, task
wholly lost to the scheduler, or predetermined successful sample is assumed. -/
theorem run_source {pool family site work cap ready out s t} {jobs : List J}
    {expected : List (Entry β)} (starts : Starts pool family site work cap ready)
    (width : 0 < pool.plan.owner.limits.workers) (size : expected.length = jobs.length)
    (task : ∀ (i : Nat) j e, jobs[i]? = some j → expected[i]? = some e →
      ∀ before, ready j before → ∃ after, (work j).toBaseIO before = ⟨.ok e,after⟩)
    (ran : NU8ParallelPool.run pool family jobs site work cap s = .ok out t) :
    out = .ok (serial cap 0 expected) := by
  obtain ⟨waves,final,execution,result⟩ := run_records width ran
  have summary := execution.summarize starts
  obtain ⟨pending,inventory,drained⟩ := summary.source
  let n := waves.flatten.length
  have bound : n ≤ expected.length := by
    rw [size,inventory,List.length_append,List.length_map]
    exact Nat.le_add_right ..
  have prefixSize : (expected.take n).length = n := by simp [Nat.min_eq_left bound]
  have replies : waves.flatten.map (fun e => e.reply.reply) = (expected.take n).map Except.ok := by
    apply List.ext_getElem
    · simp only [List.length_map,prefixSize,n]
    intro i hi _
    have iw : i < n := by simpa only [List.length_map] using hi
    have ie := Nat.lt_of_lt_of_le iw bound
    let e := waves.flatten[i]
    have source : jobs[i]? = some e.job := by
      rw [inventory,List.getElem?_append_left (by simpa only [List.length_map] using iw),
        List.getElem?_map,List.getElem?_eq_getElem iw]
      rfl
    obtain ⟨before,after,ready,worked⟩ := summary.authentic e (List.getElem_mem iw)
    obtain ⟨done,taken⟩ := task i e.job expected[i] source (List.getElem?_eq_getElem ie) before ready
    rw [taken] at worked
    have equal : e.reply.reply = .ok expected[i] := (congrArg ST.Out.val worked).symm
    simpa only [List.getElem_map,List.getElem_take] using equal
  have fold : final = ((expected.take n).map Except.ok).foldl (push cap) {} := by
    rw [← replies,List.foldl_map]
    exact summary.fold
  have cut : final = (expected.map Except.ok).foldl (push cap) {} := by
    rcases drained with empty | closed
    · have eq : expected.length = n := by
        simp only [size,inventory,empty,List.append_nil,List.length_map,n]
      rwa [← eq,List.take_length] at fold
    · have split := congrArg (List.map (Except.ok (ε := IO.Error))) (List.take_append_drop n expected)
      rw [List.map_append] at split
      rw [← split,List.foldl_append,← fold]
      exact (retired _ _ closed _).symm
  rw [result,cut,no_raise]
  exact congrArg Except.ok (fold_serial cap {} rfl expected)

/-- These effects own the newly allocated meter and backend for this task.
The invariant can track the backend's lazy session and fault slot, and only
this backend is available to primitive replies and retirement. -/
structure LocalTask (path : String) (profile : Zcash.Validation.Historical.ScriptLocal.Profile)
    (ready : World → Prop) where
  owned : ScriptBackend.Backend → IO.Ref Nat → World → Prop
  allocate : ∀ s, ready s → ∃ b o u, NU8ParallelVisits.Starts path profile s b o u ∧ owned b o u
  meter : ∀ b o n, Service (owned b o) (o.set n) ()
  cleanup : ∀ b o s, owned b o s → At b.stop s (fun _ _ => True)

def LocalTask.Opened {path profile ready} (_ : LocalTask path profile ready)
    (b : ScriptBackend.Backend) (o : IO.Ref Nat) : Prop :=
  ∃ s w, ready s ∧ NU8ParallelVisits.Starts path profile s b o w

private theorem LocalTask.scriptTask {path profile ready} (owner : LocalTask path profile ready)
    {fallback drive render events verdict s}
    (run : ∀ b o, owner.Opened b o → Service (owner.owned b o) (drive b o) (events,verdict)) (hs : ready s) :
    At (NU8ParallelVM.scriptTask (α := α) (ε := ε) path fallback profile drive render) s
      (fun x _ => x = render events events.length verdict) := by
  obtain ⟨b,o,u,opened,owned⟩ := owner.allocate s hs
  obtain ⟨_,w,done,rfl,active⟩ := run b o ⟨s,u,hs,opened⟩ u owned
  obtain ⟨v,mk,created⟩ := opened
  obtain ⟨_,x,counted,rfl,active⟩ := owner.meter b o events.length w active
  obtain ⟨_,t,closed,_⟩ := owner.cleanup b o x active
  refine ⟨_,t,?_,rfl⟩
  unfold NU8ParallelVM.scriptTask
  simp only [bind,pure,tryCatch,tryFinally,MonadFinally.tryFinally',tryCatchThe,MonadExceptOf.tryCatch,
    Functor.map,instMonadEIO._aux_13,instMonadEIO._aux_5,instMonadEIO._aux_1,instMonadFinallyEIO._aux_1,
    instMonadExceptOfEIO._aux_3,ExceptT.run,ExceptT.pure,ExceptT.mk,EarlyReturnT.return,
    EarlyReturn.runK,throw,throwThe,MonadExceptOf.throw,instMonadExceptOfExceptT,
    mk,created,done,counted,closed,EST.bind,EST.tryCatch,
    EST.pure,Function.comp_apply]

/-- Tracking performs only the task-local meter update before the same
primitive turn. Local attempts still make no call and need no update. -/
theorem LocalTask.mark_then {path profile ready} (owner : LocalTask path profile ready)
    {b o n} {answer : IO α} {reply}
    (turn : Service (owner.owned b o) answer reply) :
    Service (owner.owned b o) (o.set n >>= fun _ => answer) reply :=
  Service.bind (owner.meter b o n) turn

def positive (observe : α → Lean.Json) (row : α) : Outcome α ε :=
  .ok ⟨row,observe row,(NU8Compact.render (observe row)).utf8ByteSize,rfl,none⟩

theorem legacy_sample {path profile ready} (owner : LocalTask path profile ready)
    {id job input events s}
    (run : ∀ b o, owner.Opened b o → Service (owner.owned b o) (driveLegacy b id job input o) (events,.ok ()))
    (hs : ready s) :
    At (legacySample path id job input profile) s (fun x _ => x =
      (positive (fun r => V7LegacyProbe.render r (.ok ())) ⟨input,events⟩,events.length)) :=
  owner.scriptTask run hs

theorem old_sample {path profile ready} (owner : LocalTask path profile ready)
    {id job input events s}
    (run : ∀ b o, owner.Opened b o → Service (owner.owned b o) (driveOld b id job input o) (events,.ok ()))
    (hs : ready s) :
    At (oldSample path id job input profile) s (fun x _ => x =
      (positive (fun r => NU8OldScript.observation r.events) ⟨input.occurrence,input.input,events⟩,events.length)) :=
  owner.scriptTask run hs

theorem pq_sample {live backend id session input opened count calls s}
    (parsed : PQ.VM.parse input.script input.commitment = .ok opened)
    (run : Service live (drivePQ backend id session input opened) (.ok (calls,.ok count))) (hs : live s) :
    At (pqSample backend id session input) s (fun x _ => x =
      (positive (fun r => V7PQ.render r none) ⟨input,some opened.body.data,calls⟩,calls.length)) := by
  obtain ⟨_,u,done,rfl,_⟩ := run s hs
  refine ⟨_,u,?_,rfl⟩
  unfold pqSample
  rw [parsed]
  change EST.bind (EST.tryCatch (EST.bind (drivePQ backend id session input opened) _) _) _ s = _
  simp only [EST.tryCatch,EST.bind,done]
  rfl

theorem invoke_sample {work : IO (Sample α ε)} {s sample}
    (h : At work s (fun x _ => x = sample)) :
    ∃ t, (invoke work).toBaseIO s = ⟨.ok (entry sample),t⟩ := by
  obtain ⟨x,t,ran,rfl⟩ := h
  have lifted : (liftM work.toBaseIO : IO (Except IO.Error (Sample α ε))) s = .ok (.ok x) t := by
    change (match work.toBaseIO s with | ⟨a,u⟩ => EST.Out.ok a u) = _
    simp only [EIO.toBaseIO,ran]
  refine ⟨t,?_⟩
  change EIO.toBaseIO (EST.bind (liftM work.toBaseIO : IO (Except IO.Error (Sample α ε))) (fun r =>
    EST.pure (entry (NU8ParallelVM.normalize r)))) s = _
  simp only [EIO.toBaseIO,EST.bind,lifted,NU8ParallelVM.normalize,EST.pure]

end Zcash.Runtime.NU8ParallelScriptOwnership