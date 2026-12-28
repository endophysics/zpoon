module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelVisits
public import Zcash.Runtime.NU8ParallelSerial

@[expose] public section
namespace Zcash.Runtime.NU8ParallelScriptIO
open Lean Zcash.Experimental.NU8 Authorization Acceptance Resources
open Zcash.Pools.Transparent.Script NU8ParallelVM NU8ParallelPool NU8ParallelResults NU8ParallelVisits
open NU8Transparent (CollectFailure Collected)

structure Inputs where
  legacy : Legacy.Job → Sample Legacy.Record VM.Failure
  pq : PQ.Job → Sample PQ.Record PQ.VM.Failure
  old : OldScript.Job → Sample OldScript.Record VM.Failure

def Inputs.leaves (a : Inputs) : NU8ParallelSerial.Leaves :=
  ⟨fun j => (a.legacy j).1,fun j => (a.pq j).1,fun j => (a.old j).1⟩

/-- Fixed input outcomes (local or residual provider), including interruptions.
The task does not select slot, debit, stop marker or subsequent work. -/
def Individual (task : J → IO (Sample α ε)) (a : J → Sample α ε) :=
  ∀ j s r t, (task j).toBaseIO s = ⟨r,t⟩ → normalize r = a j

abbrev session (b : NU8PolicyProviders.Backends) (p : Policy.Prepared) : PQ.Session :=
  ⟨Legacy.binding p.flight.context.profile p.request,b.pq.identity⟩

structure Native (b : NU8PolicyProviders.Backends) (id : String) (original : Json)
    (p : Policy.Prepared) (a : Inputs) : Prop where
  legacy : Individual (fun j => legacySample b.legacy.path id p.request.parameters.job j b.legacy.script) a.legacy
  pq : Individual (pqSample b.pq id (session b p)) a.pq
  old : Individual (fun j => oldSample b.legacy.path original p.request.parameters.job j b.legacy.script) a.old
  legacyMeter : AtWorker (fun j => legacyTask b.legacy.path id p.request.parameters.job j b.legacy.script)
    (LegacyMeter b.legacy.path id p.request.parameters.job b.legacy.script)
  oldMeter : AtWorker (fun j => oldTask b.legacy.path original p.request.parameters.job j b.legacy.script)
    (OldMeter b.legacy.path original p.request.parameters.job b.legacy.script)

private theorem task_auth {task : J → IO (Sample α ε)} {a} (h : Individual task a) :
    Authentic (fun j => invoke (task j)) (fun j => entry (a j)) := by
  intro j s r t ran
  cases e : (task j).toBaseIO s with
  | mk value u =>
    change (match (task j).toBaseIO s with
      | ⟨v,w⟩ => ST.Out.mk (Except.ok (ε := IO.Error) (entry (normalize v))) w) = _ at ran
    rw [e] at ran
    cases ran
    rw [h _ _ _ _ e]

abbrev Rows (α ε : Type) := List (Entry (Outcome α ε))

structure Physical where
  legacy : Rows Legacy.Record VM.Failure := []
  pq : Rows PQ.Record PQ.VM.Failure := []
  old : Rows OldScript.Record VM.Failure := []

def visited (pool : Pool) (name : String) (jobs : List J) (task : J → IO (Sample α ε))
    (cap : Nat) (a : J → Sample α ε) (rows : Rows α ε) :=
  ∃ result, NU8ParallelResults.Completed pool name jobs (fun j => invoke (task j)) cap
    (fun j => entry (a j)) result rows

abbrev legacyResult (p : Policy.Prepared) (a : Inputs) := legacyPrefix ((Legacy.jobs p.proposal).map a.leaves.legacy)
abbrev pqResult (p : Policy.Prepared) (a : Inputs) := pqPrefix ((PQ.jobs p.proposal).map a.leaves.pq)

/-- Absence is indexed by the real control dependency. No fictitious
visits for later families after an earlier refusal. -/
structure Entered (pool : Pool) (b : NU8PolicyProviders.Backends) (id : String) (original : Json)
    (p : Policy.Prepared) (cap : Nat) (a : Inputs) (x : Physical) : Prop where
  legacy : visited pool "legacy" (Legacy.jobs p.proposal)
    (fun j => legacySample b.legacy.path id p.request.parameters.job j b.legacy.script)
    V7LegacyProbe.maxBytes a.legacy x.legacy
  pq : if (legacyResult p a).isOk then visited pool "pq" (PQ.jobs p.proposal)
        (pqSample b.pq id (session b p)) V7PQ.maxBytes a.pq x.pq else x.pq = []
  old : if (legacyResult p a).isOk && (pqResult p a).isOk && (OldScript.plan p).isOk then
        visited pool "old" (Collector.oldJobs p)
          (fun j => oldSample b.legacy.path original p.request.parameters.job j b.legacy.script) cap a.old x.old
      else x.old = []

private theorem reduction {task : J → IO (Sample α ε)} {a : J → Sample α ε}
    {pool name jobs site cap fold out s t} (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (native : Individual task a)
    (reduce : ∀ rows : List (Entry (Outcome α ε)), (∀ e ∈ rows, Marked e) →
       fold (serial cap 0 rows) = fold (rows.map (·.value)))
    (ran : (family (β := γ) pool name cap jobs site (fun j => invoke (task j)) fold).run s = .ok out t) :
    out = fold (jobs.map (fun j => (a j).1)) ∧ ∃ rows, visited pool name jobs task cap a rows := by
  change EST.bind (NU8ParallelPool.run pool name jobs site (fun j => invoke (task j)) cap) _ s = _ at ran
  cases loop : NU8ParallelPool.run pool name jobs site (fun j => invoke (task j)) cap s with
  | error => simp [EST.bind,loop] at ran
  | ok r w =>
    obtain ⟨rows,done⟩ := from_dispatch handles positive loop (task_auth native)
    refine ⟨?_,rows,r,done⟩
    have marks : ∀ e ∈ jobs.map (fun j => entry (a j)), Marked e := by
      intro e mem
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      exact entry_marked _
    simp only [EST.bind,loop,done.serial_prefix] at ran
    change EST.Out.ok (fold _) w = EST.Out.ok out t at ran
    cases ran
    rw [reduce _ marks]
    simp only [List.map_map,Function.comp_def,entry_value]

private theorem thenIO {x : ExceptT CollectFailure IO α} {next : α → ExceptT CollectFailure IO β}
    {s out t} (ran : (x >>= next).run s = .ok out t) :
    ∃ r w, x.run s = .ok r w ∧ (match r with
    | .error e => out = .error e
    | .ok value => (next value).run w = .ok out t) := by
  change EST.bind x.run _ s = _ at ran
  cases h : x.run s with
  | error => simp [EST.bind,h] at ran
  | ok r w =>
    refine ⟨r,w,rfl,?_⟩
    simp only [EST.bind,h] at ran
    cases r with
    | ok => exact ran
    | error => cases ran; rfl

set_option maxHeartbeats 1500000 in
theorem collect {pool : Pool} {b id original p a cap s out t}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (native : Native b id original p a)
    (ran : NU8ParallelVM.collect pool b id original p cap s = .ok out t) :
    (out.map fun x => (x.answers,x.old)) = NU8ParallelSerial.interpret p b.pq.identity cap a.leaves ∧
      ∃ x, Entered pool b id original p cap a x := by
  unfold NU8ParallelVM.collect at ran
  dsimp only at ran
  obtain ⟨l,w,hl,ran⟩ := thenIO ran
  obtain ⟨le,ls,lv⟩ := reduction handles positive native.legacy (fun rows marks => by
    unfold legacyPrefix; rw [vm_prefix _ _ _ _ marks]) hl
  change l = legacyResult p a at le
  unfold NU8ParallelSerial.interpret
  cases l with
  | error e =>
    change out = .error e at ran
    subst out
    refine ⟨?_,⟨ls,[],[]⟩,lv,?_,?_⟩ <;> simp only [legacyResult] at le <;>
      simp [legacyResult,← le,Except.map,Except.isOk,Except.toBool,bind,Except.bind]
  | ok l =>
    dsimp only at ran
    obtain ⟨q,v,hq,ran⟩ := thenIO ran
    obtain ⟨qe,qs,qv⟩ := reduction handles positive native.pq (fun rows marks => by
      unfold pqPrefix; rw [vm_prefix _ _ _ _ marks]) hq
    change q = pqResult p a at qe
    cases q with
    | error e =>
      change out = .error e at ran
      subst out
      refine ⟨?_,⟨ls,qs,[]⟩,lv,?_,?_⟩
      · unfold legacyResult at le; unfold pqResult at qe
        rw [← le,← qe]; rfl
      · simp only [← le]; exact qv
      · simp [← le,← qe,Except.isOk,Except.toBool]
    | ok q =>
      dsimp only at ran
      cases plan : OldScript.plan p with
      | error e =>
        simp only [plan] at ran
        cases ran
        refine ⟨?_,⟨ls,qs,[]⟩,lv,?_,?_⟩
        · unfold legacyResult at le; unfold pqResult at qe
          rw [← le,← qe]; rfl
        · simp only [← le]; exact qv
        · simp [← le,← qe,plan,Except.isOk,Except.toBool]
      | ok jobs =>
        simp only [plan] at ran
        obtain ⟨_,_,give,ran⟩ := thenIO ran
        cases give
        dsimp only at ran
        obtain ⟨o,u,ho,ran⟩ := thenIO ran
        obtain ⟨oe,os,ov⟩ := reduction handles positive native.old (fun rows marks => by
          unfold oldPrefix; rw [vm_prefix _ _ _ _ marks]) ho
        refine ⟨?_,⟨ls,qs,os⟩,lv,?_,?_⟩
        · unfold legacyResult at le; unfold pqResult at qe
          rw [← le,← qe]
          simp only [bind,Except.bind,Except.mapError]
          change o = oldPrefix (Legacy.binding p.flight.context.profile p.request) cap (jobs.map a.leaves.old) at oe
          cases o <;> cases ran <;> rw [← oe] <;> rfl
        · simp only [← le]; exact qv
        · simp only [← le,← qe,plan,Collector.oldJobs]; exact ov

end Zcash.Runtime.NU8ParallelScriptIO
