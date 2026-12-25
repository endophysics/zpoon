module

import all Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelIO
public import Zcash.Experimental.NU8.Resources.Replacement

@[expose] public section
namespace Zcash.Runtime.NU8ParallelCost
open Zcash.Experimental.NU8 Acceptance Resources Authorization
open NU8ParallelResults NU8ParallelRefinement NU8ParallelIO NU8ParallelVisits
open Zcash.Pools.Transparent.Script
open Zcash.Primitives.Blake2b256 (Digest)

/-- The measured counter is a lower observation; the debit includes
suspensions or, if a worker lost its transcript, its entire reservation. -/
def reported (x : Rows) := (measure x.scripts.legacy).calls +
  ((measure x.scripts.pq).calls + (measure x.scripts.old).calls)

structure Accounted (r : Execution b other c p) (x : Rows) (cost : Collector.Cost) : Prop where
  entered : Entered r.toEnvironment r.afterLog x
  paths : ∃ a d f,
    Issued Collector.LegacyVisit Collector.legacyLimit (Legacy.jobs c.prepared.proposal) x.scripts.legacy a ∧
    Issued Collector.PQVisit Collector.pqLimit (PQ.jobs c.prepared.proposal) x.scripts.pq d ∧
    Issued Collector.OldVisit Collector.oldLimit (Collector.oldJobs c.prepared) x.scripts.old f ∧
    cost = Collector.add a (Collector.add d f)
  visible : reported x ≤ cost .events
  bounded : Collector.Below cost (Collector.allowance c.prepared)
  replies : (measure x.bundles).output ≤ (MixedShielded.jobs p).length * (limits r.pool).outputBytes
  recovery : (measure x.recovery).calls ≤ c.job.actions.length
  workers : 0 < r.pool.plan.owner.limits.workers ∧ r.pool.plan.owner.limits.workers ≤ 8

private theorem recovery_count {pool exe j raw rows}
    (entered : NU8ParallelRecoveryIO.Entered pool exe j raw rows) : (measure rows).calls ≤ j.actions.length := by
  cases entered with
  | absent => exact Nat.zero_le _
  | one _ _ _ _ count =>
    simp only [NU8ParallelResults.measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,count]
    split <;> simp

/-- Both conclusions are projections of the same actual issued waves. In
particular no independent store, visit trace, or per-row cap is an input. -/
theorem physical (prim : VM.Primitives) (digest : Digest) (r : Execution b other c p) :
    other c p = b.collect c p ∧ ∃ x cost, Accounted r x cost := by
  obtain ⟨eq,x,entered⟩ := reconstruction r
  have native := r.tasks r.afterLog
  obtain ⟨_,actual⟩ := entered.vm.legacy
  obtain ⟨a,la⟩ := issue actual (fun j s v t h => legacy prim (native.legacyMeter j s v t h))
  have getPQ : ∃ d, Issued Collector.PQVisit Collector.pqLimit (PQ.jobs c.prepared.proposal) x.scripts.pq d := by
    have seen := entered.vm.pq
    split at seen
    · obtain ⟨_,tasks⟩ := seen
      exact issue tasks (NU8ParallelVisits.pq _ _ _)
    · rw [seen]; exact ⟨_,.stop⟩
  have getOld : ∃ f, Issued Collector.OldVisit Collector.oldLimit (Collector.oldJobs c.prepared) x.scripts.old f := by
    have seen := entered.vm.old
    split at seen
    · obtain ⟨_,tasks⟩ := seen
      exact issue tasks (fun j s v t h => NU8ParallelVisits.old prim digest (native.oldMeter j s v t h))
    · rw [seen]; exact ⟨_,.stop⟩
  obtain ⟨d,pq⟩ := getPQ
  obtain ⟨f,old⟩ := getOld
  have lb := la.bound (fun h => Collector.legacyBound prim h)
  have pb := pq.bound (fun h => Collector.pqBound h)
  have ob := old.bound (fun h => Collector.oldBound prim digest h)
  refine ⟨eq,x,_,entered,⟨a,d,f,la,pq,old,rfl⟩,
    Nat.add_le_add lb.1 (Nat.add_le_add pb.1 ob.1),
    Collector.plus lb.2 (Collector.plus pb.2 ob.2),?_,?_,r.workers⟩
  · have seen := entered.wire
    split at seen
    · exact NU8ParallelWireIO.response_bound r.transport r.scheduled.before seen
    · rw [seen]; exact Nat.zero_le _
  · have seen := entered.recovery
    split at seen
    · exact recovery_count seen
    · rw [seen]; exact Nat.zero_le _

abbrev Calls (b : Backend Id) (other : Collect) (q : Scope) :=
  ∀ c w, AtDemand q b c w → Nonempty (Execution b other c w.plan)

theorem attempt {m b q other src} (calls : Calls b other q)
    (d : Attempt.Domain m b q src) (prim : VM.Primitives) (digest : Digest) :
    (Attempt.run m.sha b q).result = validateM (m := Id) {b with collect := other} q ∧
    (∀ axis, (Attempt.run m.sha b q).spent axis ≤ Attempt.budget m.sha q src axis) ∧
    ∀ c w, AtDemand q b c w → ∀ r : Execution b other c w.plan, ∃ x cost, Accounted r x cost := by
  have logical := attempt_budget (run_view calls) d
  exact ⟨logical.1,logical.2,fun _ _ _ r => (physical prim digest r).2⟩

/-- Private replays accumulate physical lower observations and conservative
reservations separately. Neither field participates in consensus accounting. -/
structure Tally where
  attempts : Nat
  observed : Nat
  charged : Collector.Cost
  reserved : Collector.Cost
  responseBytes : Nat
  responseBound : Nat
  visible : observed ≤ charged .events
  bounded : Collector.Below charged reserved
  buffers : responseBytes ≤ responseBound

def Tally.empty : Tally := ⟨0,0,Collector.zero,Collector.zero,0,0,Nat.le_refl _,fun _ => Nat.le_refl _,Nat.le_refl _⟩

def Tally.plus (a b : Tally) : Tally :=
  ⟨a.attempts+b.attempts,a.observed+b.observed,Collector.add a.charged b.charged,
    Collector.add a.reserved b.reserved,a.responseBytes+b.responseBytes,a.responseBound+b.responseBound,
    Nat.add_le_add a.visible b.visible,Collector.plus a.bounded b.bounded,Nat.add_le_add a.buffers b.buffers⟩

noncomputable def charged (prim : VM.Primitives) (digest : Digest) (r : Execution b other c p) : Tally :=
  let done := (physical prim digest r).2
  let x := done.choose
  let debit := done.choose_spec.choose
  let meter := done.choose_spec.choose_spec
  ⟨1,reported x,debit,Collector.allowance c.prepared,(measure x.bundles).output,
   (MixedShielded.jobs p).length * (limits r.pool).outputBytes,meter.visible,meter.bounded,meter.replies⟩

noncomputable def atScope (prim : VM.Primitives) (digest : Digest) (b : Backend Id)
    (other : Collect) (q : Scope) (calls : Calls b other q) : Tally :=
  if Supported q then
    match a : Economics.staged b.send q with
    | .error _ => .empty
    | .ok c => match k : beginWithHeader q c (Header.checkM (m := Id) b.header q c.prepared.block) with
      | .error _ => .empty
      | .ok w => charged prim digest (Classical.choice (calls c w ⟨a,k⟩))
  else .empty

open Selection
variable {m : Meaning} {v : Replacement.Host m} {other : Nat → Scope → Collect}

abbrev History (v : Replacement.Host m) (other : Nat → Scope → Collect) :=
  ∀ session q, Calls (v.backend session q) (other session q) q

def validators (v : Replacement.Host m) (other : Nat → Scope → Collect) : Validators Id :=
  ⟨v.historical,fun session q => validateM {(v.backend session q) with collect := other session q} q⟩

noncomputable def edge (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    (c : Controller) (x : Request) : Tally :=
  match route c.active.image with
  | .error _ | .ok .historical => .empty
  | .ok .activation | .ok .modern =>
    if x.block.receipts.isEmpty then atScope prim digest _ _ _ (runs c.session (modernScope c x)) else .empty

/-- The failing edge is priced before the branch on `checkM`. The next
scope uses the privately installed child, never the public parent again. -/
noncomputable def record (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    (c : Controller) (n : Nat) : List Request → Except Stop Controller × Tally
  | [] => (.ok c,.empty)
  | x :: xs =>
    let one := edge prim digest runs c x
    match checkM (validators v other) c x with
    | .error e => (.error ⟨e,n,c.generation⟩,one)
    | .ok ok => let r := record prim digest runs (install ok) (n+1) xs; (r.1,one.plus r.2)

theorem record_erases (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    (c : Controller) (n : Nat) (xs : List Request) :
    (record prim digest runs c n xs).1 = rebuildM (validators v other) c n xs := by
  induction xs generalizing c n with
  | nil => rfl
  | cons x xs ih =>
    rw [record]
    cases h : checkM (validators v other) c x <;>
      simp only [rebuildM,Zcash.Chain.Retained.rebuildM,h,bind,pure,ih]

theorem failing_edge (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    (c : Controller) (n : Nat) (x : Request) (xs : List Request)
    (failed : checkM (validators v other) c x = Except.error reason) :
    record prim digest runs c n (x :: xs) = (.error ⟨reason,n,c.generation⟩,edge prim digest runs c x) := by
  rw [record,failed]

noncomputable def selectedRecord (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    (s : Book) (key : Ticket) : Option (Except Stop Controller × Tally) := do
  let t ← Replacement.selected s key
  let a := s.current.active
  let base ← (rewind s.current.session s.current.generation a (handles a t.path)).toOption
  return record prim digest runs ⟨base,s.current.generation,s.current.session⟩ 0 (replacement a t.path)

/-- No caller-provided list of entered attempts. Only a selected ticket
and a successful rewind can start private execution. -/
theorem private_prefix (prim : VM.Primitives) (digest : Digest) (runs : History v other)
    {s : Book} {key : Ticket} {t base} (selected : Replacement.selected s key = some t)
    (unwound : rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) = .ok base) :
    let parent : Controller := ⟨base,s.current.generation,s.current.session⟩
    let xs := replacement s.current.active t.path
    let r := record prim digest runs parent 0 xs
    selectedRecord prim digest runs s key = some r ∧
    r.1 = rebuildM v.validators parent 0 xs ∧ r.2.observed ≤ r.2.charged .events ∧
    Collector.Below r.2.charged r.2.reserved ∧ r.2.responseBytes ≤ r.2.responseBound := by
  have same : validators v other = v.validators := congrArg (Validators.mk v.historical)
    (funext fun session => funext fun q => equivalent (run_view (runs session q)))
  dsimp only
  refine ⟨?_,?_,Tally.visible _,Tally.bounded _,Tally.buffers _⟩
  · simp [selectedRecord,selected,unwound,Except.toOption]
  · exact (record_erases ..).trans (by rw [same])

end Zcash.Runtime.NU8ParallelCost
