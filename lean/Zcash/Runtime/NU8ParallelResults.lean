module

import all Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.NU8ParallelDispatch
public import Zcash.Experimental.NU8.Parallel.PlanProofs

@[expose] public section
namespace Zcash.Runtime.NU8ParallelResults
open Zcash.Experimental.NU8 Parallel NU8ParallelPool NU8ParallelVM

/-- Only the result of *one* launched worker is constrained. No loop,
prefix, stop marker or result installation is a runtime assumption. -/
def Authentic (work : α → IO (Entry β)) (leaf : α → Entry β) :=
  ∀ j s r t, (work j).toBaseIO s = ⟨r,t⟩ → r = .ok (leaf j)

def closeAt (cap : Nat) (rows : List (Entry β)) : Cut β :=
  (rows.map Except.ok).foldl (push cap) {}

/-- Retain the actual wave partition, final state and reply projection with
the store. In particular its width and flags concern these same rows. -/
def Recorded (pool : Pool) (name : String) (jobs : List α) (work : α → IO (Entry β))
    (cap : Nat) (rows : List (Entry β)) : Prop :=
  ∃ site s t waves final,
    NU8ParallelDispatch.Executed (driver pool name site work cap) (pool.plan.owner.limits.workers - 1)
      0 jobs {} s waves final t ∧
    NU8ParallelDispatch.Summary (driver pool name site work cap) pool.plan.owner.limits.workers
      0 jobs {} waves final (fun job r => Emitted work job r.reply) ∧
    waves.flatten.map (fun e => e.reply.reply) = rows.map Except.ok

/-- Joined rows are in handle order. Completion clocks, which may tie,
are neither slot identities nor inputs to reconstruction. -/
structure Completed (pool : Pool) (name : String) (jobs : List α) (work : α → IO (Entry β))
    (cap : Nat) (leaf : α → Entry β) (out : Except String (List β)) (rows : List (Entry β)) : Prop where
  dispatch : Produced pool name jobs work cap out (rows.map Except.ok)
  prefixOf : rows <+: jobs.map leaf
  actual : Recorded pool name jobs work cap rows

theorem from_dispatch {pool : Pool} {name jobs site work cap out s t} {leaf : α → Entry β}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : NU8ParallelPool.run pool name jobs site work cap s = .ok out t) (auth : Authentic work leaf) :
    ∃ rows, Completed pool name jobs work cap leaf out rows := by
  obtain ⟨waves,final,execution,summary,seen⟩ := run_with_ledger handles positive ran
  let raw := waves.flatten.map (fun e => e.reply.reply)
  let rows := (jobs.map leaf).take raw.length
  have n : rows.length = raw.length := by
    simpa only [rows,List.length_take,List.length_map] using (Nat.min_eq_left (show raw.length ≤ jobs.length from seen.size))
  have eq : raw = rows.map Except.ok := by
    apply List.ext_getElem
    · simp [n]
    intro i hi _
    obtain ⟨j,hj,s,t,ran⟩ := seen.slot i _ (List.getElem?_eq_getElem hi)
    have hji := List.getElem?_eq_some_iff.mp hj
    rw [auth j s _ t ran]
    simp only [List.getElem_map,rows,List.getElem_take,hji.choose_spec]
  exact ⟨rows,eq ▸ seen,List.take_prefix _ _,site,s,t,waves,final,execution,summary,eq⟩

theorem Completed.exact {pool name jobs work cap leaf out rows}
    (h : Completed (α := α) (β := β) pool name jobs work cap leaf out rows) :
    closeAt cap rows = closeAt cap (jobs.map leaf) := by
  obtain ⟨tail,parts⟩ := h.prefixOf
  rcases h.dispatch.drained with full | closed
  · have size := congrArg List.length parts
    simp only [List.length_map] at full
    simp [full] at size
    rw [← parts,size,List.append_nil]
  · rw [← parts,closeAt,closeAt,List.map_append,List.foldl_append]
    exact (retired _ _ closed _).symm

theorem Completed.physical {pool name jobs work cap leaf out rows}
    (h : Completed (α := α) (β := β) pool name jobs work cap leaf out rows) :
    rows.length ≤ jobs.length ∧ (List.range rows.length).Nodup ∧
    ∀ (i : Nat) r, rows[i]? = some r → ∃ j, jobs[i]? = some j ∧ r = leaf j ∧
      ∃ s t, (work j).toBaseIO s = ⟨.ok r,t⟩ := by
  refine ⟨by simpa using h.dispatch.size,List.nodup_range,?_⟩
  intro i r atRow
  obtain ⟨j,hj,ran⟩ := h.dispatch.slot i (.ok r) (by simp [atRow])
  have same := List.prefix_iff_getElem?.mp h.prefixOf i
    (List.getElem?_eq_some_iff.mp atRow).choose
  exact ⟨j,hj,by simpa [hj,(List.getElem?_eq_some_iff.mp atRow).choose_spec] using same.symm,ran⟩

/-- Serial per-input observation: request the next fixed VM outcome only
when the previous one did not end its logical family. -/
def serial (cap used : Nat) : List (Entry β) → List β
  | [] => []
  | e :: es => e.value :: if e.stop || decide (cap ≠ 0 ∧ used + e.retainedBytes > cap) then []
      else serial cap (used + e.retainedBytes) es

private theorem fold_serial (cap : Nat) (s : Cut β) (open_ : s.closed = false) (rows : List (Entry β)) :
    ((rows.map Except.ok).foldl (push cap) s).values.reverse = s.values.reverse ++ serial cap s.bytes rows := by
  induction rows generalizing s with
  | nil => simp [serial]
  | cons r rs ih =>
    simp only [List.map_cons,List.foldl_cons,serial]
    by_cases stop : (r.stop || decide (cap ≠ 0 ∧ s.bytes + r.retainedBytes > cap)) = true
    · have h : (push cap s (.ok r)).closed = true := by
        simpa only [push,open_,Bool.false_eq_true,↓reduceIte] using stop
      rw [retired _ _ h]
      simp only [push,open_,Bool.false_eq_true,↓reduceIte,stop,List.reverse_cons,List.append_nil]
    · have no : (r.stop || decide (cap ≠ 0 ∧ s.bytes + r.retainedBytes > cap)) = false := by
        cases h : (r.stop || decide (cap ≠ 0 ∧ s.bytes + r.retainedBytes > cap))
        · rfl
        · exact (stop h).elim
      have h : (push cap s (.ok r)).closed = false := by
        simpa only [push,open_,Bool.false_eq_true,↓reduceIte] using no
      rw [ih _ h]
      simp only [push,open_,Bool.false_eq_true,↓reduceIte,stop,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem no_raise (cap : Nat) (rows : List (Entry β)) (s : Cut β) :
    ((rows.map Except.ok).foldl (push cap) s).raised = s.raised := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    simp only [push]; split <;> rfl

theorem Completed.serial_prefix {pool name jobs work cap leaf out rows}
    (h : Completed (α := α) (β := β) pool name jobs work cap leaf out rows) :
    out = .ok (serial cap 0 (jobs.map leaf)) := by
  have result := h.dispatch.result
  rw [no_raise] at result
  change out = .ok (closeAt cap rows).values.reverse at result
  rw [result,h.exact,closeAt,fold_serial cap {} rfl]
  rfl

/-- Derive the marker/length law from the two actual VM task constructors.
No assertion of successful verification is part of this relation. -/
def Marked (e : Entry (Outcome α ε)) : Prop := match e.value with
  | .error _ => e.stop = true
  | .ok r => e.stop = r.failure.isSome ∧ e.retainedBytes = r.bytes

theorem entry_marked (sample : Sample α ε) : Marked (NU8ParallelVM.entry sample) := by
  rcases sample with ⟨(_|_),_⟩
  · rfl
  · exact ⟨rfl,rfl⟩

theorem entry_value (sample : Sample α ε) : (NU8ParallelVM.entry sample).value = sample.1 := by
  rcases sample with ⟨(_|_),_⟩ <;> rfl

/-- Stopping a wave cannot drop the reason for stopping or charge a later
speculative event. This uses the genuine family quota and first-error fold. -/
theorem vm_prefix (cap : Nat) (failure : NU8Transparent.CollectFailure) (kept : Prefix α ε)
    (rows : List (Entry (Outcome α ε))) (ok : ∀ e ∈ rows, Marked e) :
    retainedPrefix cap failure kept (serial cap kept.used rows) =
      retainedPrefix cap failure kept (rows.map (·.value)) := by
  induction rows generalizing kept with
  | nil => rfl
  | cons e es ih =>
    have mark := ok e (by simp)
    have more := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    simp only [serial,List.map_cons,retainedPrefix]
    cases h : e.value with
    | error => simp [retain]
    | ok row =>
      simp only [Marked,h] at mark
      rcases mark with ⟨stop,bytes⟩
      simp only [retain,NU8Framing.debit,stop,bytes]
      by_cases over : cap ≠ 0 ∧ kept.used + row.bytes > cap
      · simp [over]
      · cases negative : row.failure.isSome with
        | true => simp [over]
        | false =>
          simp only [over,decide_false,Bool.or_self,reduceCtorEq,↓reduceIte]
          exact ih _ more

/-- The physical ledger includes the retired tail. Summing per-attempt
ledgers in a private replacement never resets it when a block fails. -/
structure Ledger where
  calls : Nat
  input : Nat
  output : Nat
  retained : Nat
  deriving DecidableEq

def measure (xs : List (Entry β)) : Ledger :=
  ⟨(xs.map (·.operations)).sum,(xs.map (·.requestBytes)).sum,
    (xs.map (·.responseBytes)).sum,(xs.map (·.retainedBytes)).sum⟩

def Ledger.add (a b : Ledger) : Ledger :=
  ⟨a.calls+b.calls,a.input+b.input,a.output+b.output,a.retained+b.retained⟩

theorem complete_debit (logical extra : List (Entry β)) :
    measure (logical ++ extra) = (measure logical).add (measure extra) := by
  simp [measure,Ledger.add]

end Zcash.Runtime.NU8ParallelResults
