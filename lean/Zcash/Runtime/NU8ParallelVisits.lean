module

import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8LegacyWork
import all Zcash.Runtime.V7PQDriver
import all Init.System.IO
import all Init.System.ST
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8ParallelResults
public import Zcash.Runtime.NU8PQDrive

-- Keep resource proofs in the visits layer, outside the executable import graph.
public section
namespace Zcash.Runtime.NU8ParallelVM

open Zcash.Experimental.NU8 Acceptance Authorization
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical

private theorem tracked_associated (observed : IO.Ref Nat) {answer}
    (assoc : NU8ScriptDrive.Associated answer) : NU8ScriptDrive.Associated (tracked observed answer) := by
  constructor
  · intro n s a input world reply after ran
    obtain ⟨entered, read⟩ := tracked_reply ran
    exact assoc.1 n s a input entered reply after read
  · intro n trial world reply after ran
    obtain ⟨entered, read⟩ := tracked_reply ran
    exact assoc.2 n trial entered reply after read

private theorem script_continuation {answer program world events verdict after}
    (assoc : NU8ScriptDrive.Associated answer)
    (ran : ScriptTrace.drive answer program #[] world = .ok (events, verdict) after) :
    VM.Runs program events verdict := by
  obtain ⟨_, trace⟩ := NU8ScriptDrive.trace answer program #[] world
  rw [ran] at trace
  have outcome := trace.outcome assoc
  cases outcome with
  | finished run => simpa only [Array.toList_empty, List.nil_append] using run

/-- The maintained IO driver follows each actual reply, also on the
completed path of a negative legacy VM. Association is a provider premise,
not a premise that the driver picked any given continuation. -/
theorem legacyContinuation {backend id job input observed world events verdict after}
    (assoc : NU8LegacyWork.Associated backend)
    (ran : driveLegacy backend id job input observed world = .ok (events, verdict) after) :
    VM.Runs (Legacy.program input) events verdict :=
  script_continuation (tracked_associated observed (NU8LegacyWork.legacy_associated backend assoc id job input)) ran

theorem oldContinuation {backend identity job input observed world events verdict after}
    (assoc : NU8LegacyWork.Associated backend)
    (ran : driveOld backend identity job input observed world = .ok (events, verdict) after) :
    VM.Runs (OldScript.program input) events verdict :=
  script_continuation (tracked_associated observed (NU8LegacyWork.old_associated backend assoc identity job input)) ran

/-- A completed PQ run is the receipt-indexed path of the actual job
program. In particular a nonempty invalid signature selects the real
negative continuation, not a preselected verification inventory. -/
theorem pqContinuation {backend id session input opened world calls verdict after}
    (ran : drivePQ backend id session input opened world = .ok (.ok (calls, verdict)) after) :
    PQ.VM.Runs (PQ.program input opened) (calls.map PQ.Receipt.event) verdict := by
  obtain ⟨events, stop, trace⟩ := NU8PQDrive.driveRun_exists backend id
    (PQ.header session input opened.body.data) (PQ.program input opened) #[] world
  have ⟨path, receipts, _⟩ := NU8PQDrive.driveRun_success trace ran
  simpa [receipts, V7PQ.receipt, Function.comp_def] using path

end Zcash.Runtime.NU8ParallelVM
end

@[expose] public section
namespace Zcash.Runtime.NU8ParallelVisits
open Zcash.Experimental.NU8 Acceptance Authorization Resources
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open NU8ParallelPool NU8ParallelVM NU8ParallelResults

/-- The accounting boundary is a single entered driver invocation. An
unavailable worker before the first event, or a wholly lost transcript,
has no observable calls, not a proof of zero work. Charge its reservation. -/
inductive Charge {J E : Type} (visit : J → List E → Bool → Collector.Cost → Prop)
    (limit : J → Collector.Cost) (j : J) (e : Entry (Outcome α ε)) : Collector.Cost → Prop where
  | issued (path : visit j events waiting cost) (visible : e.operations ≤ cost .events) :
      Charge visit limit j e cost
  | censored (err : e.value.isOk = false) (lost : e.operations = 0) :
      Charge visit limit j e (limit j)

/-- One step per physical join, not per retained result. In particular a
suspended input does not force the rest of the final wave to disappear. -/
inductive Issued {J E : Type} (visit : J → List E → Bool → Collector.Cost → Prop)
    (limit : J → Collector.Cost) : List J → List (Entry (Outcome α ε)) → Collector.Cost → Prop where
  | stop : Issued visit limit jobs [] Collector.zero
  | next (head : Charge visit limit j r cost) (tail : Issued visit limit jobs rows other) :
      Issued visit limit (j :: jobs) (r :: rows) (Collector.add cost other)

theorem Issued.bound {J E α ε : Type} {visit : J → List E → Bool → Collector.Cost → Prop}
    {limit : J → Collector.Cost} {jobs rows cost}
    (seen : Issued (α := α) (ε := ε) visit limit jobs rows cost)
    (each : ∀ {j es waiting c}, visit j es waiting c → Collector.Below c (limit j)) :
    (measure rows).calls ≤ cost .events ∧ Collector.Below cost (Collector.total limit jobs) := by
  induction seen with
  | stop => exact ⟨Nat.le_refl _,fun _ => Nat.zero_le _⟩
  | next head _ ih =>
    simp only [NU8ParallelResults.measure,List.map_cons,List.sum_cons,Collector.add] at ih ⊢
    cases head with
    | issued path visible => exact ⟨Nat.add_le_add visible ih.1,Collector.plus (each path) ih.2⟩
    | censored _ lost => exact ⟨Nat.add_le_add (by rw [lost]; exact Nat.zero_le _) ih.1,
        Collector.plus (fun _ => Nat.le_refl _) ih.2⟩

private theorem enumerate {J E α ε : Type} {visit : J → List E → Bool → Collector.Cost → Prop}
    {limit : J → Collector.Cost} {jobs : List J} {rows : List (Entry (Outcome α ε))}
    (slot : ∀ (i : Nat) r, rows[i]? = some r → ∃ j, jobs[i]? = some j ∧ ∃ c, Charge visit limit j r c) :
    ∃ c, Issued visit limit jobs rows c := by
  induction rows generalizing jobs with
  | nil => exact ⟨_,.stop⟩
  | cons r rs ih =>
    obtain ⟨j,hj,c,charge⟩ := slot 0 r rfl
    cases jobs with
    | nil => cases hj
    | cons x xs =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
      subst x
      obtain ⟨tail,issued⟩ := ih (jobs := xs) (fun i y hy => slot (i+1) y hy)
      exact ⟨_,.next charge issued⟩

/-- Runtime observation at an individual application of the callback. -/
def AtWorker (work : J → IO (Entry β)) (P : J → NU8ParallelDispatch.World → Entry β → Prop) :=
  ∀ j s e t, (work j).toBaseIO s = ⟨.ok e,t⟩ → P j s e

theorem issue {J E α ε : Type} {visit : J → List E → Bool → Collector.Cost → Prop}
    {limit : J → Collector.Cost} {jobs : List J} {rows : List (Entry (Outcome α ε))}
    {pool name work cap leaf out}
    (actual : NU8ParallelResults.Completed pool name jobs work cap leaf out rows)
    (law : AtWorker work fun j _ r => ∃ c, Charge visit limit j r c) :
    ∃ c, Issued visit limit jobs rows c := by
  apply enumerate
  intro i r hr
  obtain ⟨j,hj,_,s,t,ran⟩ := actual.physical.2.2 i r hr
  exact ⟨j,hj,law j s r t ran⟩

/-- Authentic per-task observations: the exact world at entry to the
maintained callback, associated replies, and a faithful counter of the
returned prefix (the last request can remain outstanding). No allowance,
visit, wave inventory or reducer is supplied. -/
def Starts (path : String) (script : Zcash.Validation.Historical.ScriptLocal.Profile)
    (s : NU8ParallelDispatch.World) (backend : ScriptBackend.Backend)
    (counter : IO.Ref Nat) (w : NU8ParallelDispatch.World) :=
  ∃ u, (IO.mkRef 0 : IO (IO.Ref Nat)) s = .ok counter u ∧
    ScriptBackend.Backend.create path script u = .ok backend w

def Counter (call : Nat → VM.Event → IO VM.Event) (plan : VM.Plan Unit) (w : NU8ParallelDispatch.World)
    (count : Nat) : Prop :=
  NU8ScriptDrive.Associated call ∧
  match ScriptTrace.drive call plan #[] w with
  | .ok (events,_) _ => count = events.length
  | .error e u => ∀ es, NU8ScriptDrive.Trace call plan #[] w (.error e u) es → count ≤ es.length

private theorem Counter.visible {call plan w n es} (meter : Counter call plan w n)
    (run : NU8ScriptDrive.Trace call plan #[] w (ScriptTrace.drive call plan #[] w) es) :
    n ≤ es.length := by
  obtain ⟨assoc,read⟩ := meter
  generalize ScriptTrace.drive call plan #[] w = out at read run
  cases out with
  | error => exact read es run
  | ok pair t =>
    obtain ⟨events,v⟩ := pair
    cases run.outcome assoc
    exact Nat.le_of_eq read

def Lost (r : Entry (Outcome α ε)) := r.value.isOk = false ∧ r.operations = 0

@[no_expose] def LegacyMeter (path id : String) (job : Nat)
    (script : Zcash.Validation.Historical.ScriptLocal.Profile) (j : Legacy.Job) (s : NU8ParallelDispatch.World)
    (r : Entry (Outcome Legacy.Record VM.Failure)) := Lost r ∨
  ∃ b o w, Starts path script s b o w ∧ Counter (tracked o (V7LegacyProbe.answer b id job j))
    (Legacy.program j) w r.operations

@[no_expose] def OldMeter (path : String) (id : Lean.Json) (job : Nat)
    (script : Zcash.Validation.Historical.ScriptLocal.Profile) (j : OldScript.Job) (s : NU8ParallelDispatch.World)
    (r : Entry (Outcome OldScript.Record VM.Failure)) := Lost r ∨
  ∃ b o w, Starts path script s b o w ∧ Counter (tracked o (NU8OldScript.answer b id job j))
    (OldScript.program j) w r.operations

theorem legacy (prim : VM.Primitives) {path id job script j s r} (h : LegacyMeter path id job script j s r) :
    ∃ c, Charge Collector.LegacyVisit Collector.legacyLimit j r c := by
  rcases h with ⟨err,lost⟩ | ⟨b,o,w,_,meter⟩
  · exact ⟨_,.censored err lost⟩
  obtain ⟨es,waiting,c,path,visit,_⟩ := NU8ScriptDrive.legacy_visit prim _ meter.1 j w
  refine ⟨c,.issued visit ?_⟩
  have he := meter.visible path
  cases visit <;> exact he

theorem old (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    {path id job script j s r} (h : OldMeter path id job script j s r) :
    ∃ c, Charge Collector.OldVisit Collector.oldLimit j r c := by
  rcases h with ⟨err,lost⟩ | ⟨b,o,w,_,meter⟩
  · exact ⟨_,.censored err lost⟩
  obtain ⟨es,waiting,c,path,visit,_⟩ := NU8ScriptDrive.old_visit prim digest _ meter.1 j w
  refine ⟨c,.issued visit ?_⟩
  have he := meter.visible path
  cases visit <;> exact he

/-- PQ starts its driver at the worker's own entry world. No callback
counter is trusted: the success count is the actual returned receipt count.
The driver returns no prefix on failure, so preserve the full reservation. -/
theorem pq (backend : V7PQ.Backend) (id : String) (session : PQ.Session) :
    AtWorker (pqTask backend id session) fun j _ r =>
      ∃ c, Charge Collector.PQVisit Collector.pqLimit j r c := by
  intro j s r t ran
  cases raw : (pqSample backend id session j).toBaseIO s with
  | mk value u =>
    change (match (pqSample backend id session j).toBaseIO s with
      | ⟨v,w⟩ => ST.Out.mk (Except.ok (ε := IO.Error) (entry (normalize v))) w) = _ at ran
    rw [raw] at ran
    cases ran
    unfold pqSample at raw
    cases parsed : PQ.VM.parse j.script j.commitment with
    | error err =>
      simp only [parsed] at raw
      cases raw
      exact ⟨_,.issued (.finished (.parseError parsed)) (Nat.zero_le _)⟩
    | ok opened =>
      obtain ⟨es,stop,path⟩ := NU8PQDrive.driveRun_exists backend id
        (PQ.header session j opened.body.data) (PQ.program j opened) #[] s
      obtain ⟨waiting,c,visit⟩ := NU8PQDrive.driveRun_visit parsed path
      simp only [parsed] at raw
      change EIO.toBaseIO (EST.bind (EST.tryCatch (EST.bind (drivePQ backend id session j opened) _) _) _
        : IO (Sample PQ.Record PQ.VM.Failure)) s = _ at raw
      cases result : drivePQ backend id session j opened s with
      | error => simp only [EIO.toBaseIO,EST.tryCatch,EST.bind,result] at raw; cases raw; exact ⟨_,.censored rfl rfl⟩
      | ok out w =>
        simp only [EIO.toBaseIO,EST.tryCatch,EST.bind,result] at raw
        cases out with
        | error => cases raw; exact ⟨_,.censored rfl rfl⟩
        | ok pair =>
          obtain ⟨calls,v⟩ := pair
          have size : calls.length = es.length := by
            simp [(NU8PQDrive.driveRun_success path result).2.1]
          suffices (entry (normalize value)).operations = es.length by
            refine ⟨c,.issued visit ?_⟩
            rw [this]; cases visit <;> exact Nat.le_refl _
          cases v with
          | ok => cases raw; exact size
          | error e =>
            cases detail : V7PQ.diagnose j opened (calls.map PQ.Receipt.event) e <;>
              simp only [detail] at raw <;> cases raw <;> exact size

end Zcash.Runtime.NU8ParallelVisits
