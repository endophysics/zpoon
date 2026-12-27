module

public import Zcash.Experimental.NU8.Resources.Retention
public import Zcash.Experimental.NU8.Selection.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.SelectionCost
open Selection

/-- The selected sequence contains originals, not an advertised length or
job count. Cut and membership are recomputed by the actual selector. -/
def capacity (s : Book) (t : Tip) := (replacement s.current.active t.path).length

theorem capacity_mono (s : Book) (t : Tip) {n m : Nat} (fits : capacity s t ≤ n) (more : n ≤ m) :
    (ticket s t).withinCapacity n = true ∧ (ticket s t).withinCapacity m = true :=
  ⟨(within_capacity_iff s t n).2 fits,(within_capacity_iff s t m).2 (Nat.le_trans fits more)⟩

/-- The original prefixes alone bound both comparisons and selected suffix
storage. A handle is not an undo copy of the complete phase state. -/
theorem geometry (a b : Path) :
    (handles a b).length ≤ a.frames.length ∧ (replacement a b).length ≤ b.frames.length ∧
    (sequence a).length + (sequence b).length = a.frames.length + b.frames.length := by
  simp [handles,replacement,Selection.sequence]

/-- Meter the actual branch checker, including a failed last call. This
instrumented interpreter does not change order, session or generation. -/
def run (v : Validators Id) (c : Controller) (progress : Nat) :
    List Request → Except Stop Controller × List Request
  | [] => (.ok c,[])
  | x :: xs =>
    match checkM v c x with
    | .error e => (.error ⟨e,progress,c.generation⟩,[x])
    | .ok ok =>
      let tail := run v (install ok) (progress+1) xs
      (tail.1,x :: tail.2)

theorem run_refines (v : Validators Id) (c : Controller) (progress : Nat) (xs : List Request) :
    (run v c progress xs).1 = rebuildM v c progress xs ∧
    Retention.Prefix (run v c progress xs).2 xs := by
  induction xs generalizing c progress with
  | nil => exact ⟨rfl,.nil _⟩
  | cons x xs ih =>
    cases h : checkM v c x with
    | error e =>
      simp only [run,h,rebuildM,Zcash.Chain.Retained.rebuildM,bind,pure]
      exact ⟨trivial,.cons (.nil _)⟩
    | ok ok =>
      simp only [run,h,rebuildM,Zcash.Chain.Retained.rebuildM,bind]
      have next := ih (install ok) (progress+1)
      exact ⟨next.1,.cons next.2⟩

def bytes (xs : List Request) := (xs.map (fun x => x.block.source.raw.size)).sum

theorem prefix_bytes {xs ys : List Request} (p : Retention.Prefix xs ys) : bytes xs ≤ bytes ys := by
  induction p with
  | nil => simp [bytes]
  | cons _ ih => simp only [bytes,List.map_cons,List.sum_cons] at ih ⊢; omega

/-- Publication either stops before the first check or runs one prefix of
the original replacement, not an arbitrary number of full retries. -/
def publish (v : Validators Id) (s : Book) (key : Ticket) : Result × List Request :=
  match nominate s with
  | .error _ => (⟨s,.stale,0⟩,[])
  | .ok t =>
    if key = ticket s t then
      let a := s.current.active
      let xs := replacement a t.path
      match rewind s.current.session s.current.generation a (handles a t.path) with
      | .error e => (finish s t ⟨retire s.current,some e,0⟩,[])
      | .ok base =>
        let result := run v ⟨base,s.current.generation,s.current.session⟩ 0 xs
        (finish s t (settle s.current xs.length result.1),result.2)
    else (⟨s,.stale,0⟩,[])

theorem publish_refines (v : Validators Id) (s : Book) (key : Ticket) :
    (publish v s key).1 = publishM v s key ∧
    (publish v s key).2.length ≤ key.required ∧
    bytes (publish v s key).2 ≤ (key.selected.map (fun x => x.2.raw.size)).sum := by
  cases h : nominate s with
  | error => simp [publish,publishM,h,pure,bytes]
  | ok t =>
    by_cases valid : key = ticket s t
    · subst key
      let xs := replacement s.current.active t.path
      cases r : rewind s.current.session s.current.generation s.current.active (handles s.current.active t.path) with
      | error => simp [publish,publishM,h,switchM,Zcash.Chain.Retained.switchM,r,bind,pure,bytes]
      | ok base =>
        have checked := run_refines v ⟨base,s.current.generation,s.current.session⟩ 0 xs
        have subset : bytes xs ≤ ((ticket s t).selected.map fun x => x.2.raw.size).sum := by
          let fs := t.path.frames.reverse
          let n := cut s.current.active t.path
          let width := fun f : Frame => f.request.block.source.raw.size
          have eq := congrArg (fun l : List Frame => (l.map width).sum) (List.take_append_drop n fs)
          simp only [List.map_append,List.sum_append] at eq
          simp only [xs,bytes,replacement,ticket,Selection.sequence,List.map_map,Function.comp_def]
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)
        simp only [publish,publishM,h,switchM,Zcash.Chain.Retained.switchM,r,bind,pure,
          ↓reduceIte,replacement_cost]
        exact ⟨congrArg (fun z => finish s t (settle s.current xs.length z)) checked.1,
          Retention.prefix_length checked.2,Nat.le_trans (prefix_bytes checked.2) subset⟩
    · simp [publish,publishM,h,valid,pure,bytes]

end Zcash.Experimental.NU8.Resources.SelectionCost
