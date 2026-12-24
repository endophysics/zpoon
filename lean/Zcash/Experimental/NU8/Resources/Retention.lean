module

public import Zcash.Experimental.NU8.Acceptance.Retained

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Retention

open Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical

abbrev Input := Branch.Input
abbrev Controller := RetainedCore.Controller
abbrev Handle := RetainedCore.Handle
abbrev Path := RetainedCore.Path
abbrev Stop := RetainedCore.Stop

/-- The sum is over original block buffers, not decoded or reserialized data. -/
def originalBytes : List Input → Nat
  | [] => 0
  | x :: xs => x.raw.size + originalBytes xs

/-- The recorded calls are the actual prefix reached by the worker.  The
checker is kept abstract: this counts invocations, not their internal work. -/
def rebuild (check : RetainedCore.Checker Id) (c : Controller) (progress : Nat) :
    List Input → Except Stop Controller × List Input
  | [] => (.ok c, [])
  | x :: xs =>
    match RetainedCore.checkAt check c x with
    | .error e => (.error ⟨e, progress, c.generation⟩, [x])
    | .ok ok =>
      let r := rebuild check (RetainedCore.install ok) (progress + 1) xs
      (r.1, x :: r.2)

/-- Erasure is the production cold-rebuild worker with the same checker and
parent, including failed checks. -/
theorem rebuild_erases (check : RetainedCore.Checker Id) (c : Controller)
    (progress : Nat) (xs : List Input) :
    (rebuild check c progress xs).1 = RetainedCore.rebuildM check c progress xs := by
  induction xs generalizing c progress with
  | nil => rfl
  | cons x xs ih =>
    cases h : RetainedCore.checkAt check c x with
    | error e => simp [rebuild, RetainedCore.rebuildM, Zcash.Chain.Retained.rebuildM, h, bind, pure]
    | ok ok =>
      simp only [rebuild, h, RetainedCore.rebuildM, Zcash.Chain.Retained.rebuildM, bind]
      exact ih _ _

/-- Prefix witnesses do not assert success: the final call may be the first
rejection, and no subsequent input is checked. -/
inductive Prefix {α : Type} : List α → List α → Prop where
  | nil (xs) : Prefix [] xs
  | cons {x xs ys} : Prefix xs ys → Prefix (x :: xs) (x :: ys)

theorem rebuild_prefix (check : RetainedCore.Checker Id) (c : Controller)
    (progress : Nat) (xs : List Input) : Prefix (rebuild check c progress xs).2 xs := by
  induction xs generalizing c progress with
  | nil => exact .nil []
  | cons x xs ih =>
    cases h : RetainedCore.checkAt check c x with
    | error e => simpa [rebuild, h] using (Prefix.cons (x := x) (Prefix.nil xs))
    | ok ok => simpa [rebuild, h] using (Prefix.cons (x := x) (ih (RetainedCore.install ok) (progress + 1)))

theorem prefix_length {α : Type} {xs ys : List α} (h : Prefix xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => simp
  | cons _ ih => simp only [List.length_cons]; omega

theorem prefix_bytes {xs ys : List Input} (h : Prefix xs ys) : originalBytes xs ≤ originalBytes ys := by
  induction h with
  | nil => simp [originalBytes]
  | cons _ ih => simp only [originalBytes]; omega

theorem rebuild_bounds (check : RetainedCore.Checker Id) (c : Controller)
    (progress : Nat) (xs : List Input) :
    (rebuild check c progress xs).2.length ≤ xs.length ∧
    originalBytes (rebuild check c progress xs).2 ≤ originalBytes xs :=
  ⟨prefix_length (rebuild_prefix check c progress xs),
   prefix_bytes (rebuild_prefix check c progress xs)⟩

/-- The suffix contributes at most one retained source occurrence per checked
input.  This is a logical extent, not a claim about physical heap sharing or
the memory occupied by certificates and state before-images. -/
structure Budget where
  undoAttempts : Nat
  checkerCalls : Nat
  originalInputBytes : Nat
  privateEdges : Nat
  cleanupEdges : Nat

def budget (keys : List Handle) (xs : List Input) : Budget :=
  ⟨keys.length, xs.length, originalBytes xs, xs.length, xs.length⟩

/-- On failure the stop's progress is exactly the number of successful private
installs before the rejected call, relative to the starting progress. -/
theorem rebuild_failure_progress (check : RetainedCore.Checker Id) (c : Controller)
    (progress : Nat) (xs : List Input) (stop : Stop)
    (h : (rebuild check c progress xs).1 = .error stop) :
    stop.progress + 1 = progress + (rebuild check c progress xs).2.length := by
  induction xs generalizing c progress with
  | nil => simp [rebuild] at h
  | cons x xs ih =>
    cases hc : RetainedCore.checkAt check c x with
    | error e =>
      simp [rebuild, hc] at h ⊢
      subst stop
      simp
    | ok ok =>
      have hr : (rebuild check (RetainedCore.install ok) (progress + 1) xs).1 = .error stop := by
        simpa [rebuild, hc] using h
      have step := ih (RetainedCore.install ok) (progress + 1) hr
      simp only [rebuild, hc, List.length_cons]
      omega

/-- Each successful checker call installs one new retained edge, and the
existing suffix remains as the tail. -/
theorem rebuild_success_records (check : RetainedCore.Checker Id) (c : Controller)
    (progress : Nat) (xs : List Input) (out : Controller)
    (h : (rebuild check c progress xs).1 = .ok out) :
    out.active.records.length = c.active.records.length + (rebuild check c progress xs).2.length := by
  induction xs generalizing c progress with
  | nil =>
    simp [rebuild] at h
    subst out
    simp [rebuild]
  | cons x xs ih =>
    cases hc : RetainedCore.checkAt check c x with
    | error e => simp [rebuild, hc] at h
    | ok ok =>
      have hr : (rebuild check (RetainedCore.install ok) (progress + 1) xs).1 = .ok out := by
        simpa [rebuild, hc] using h
      have step := ih (RetainedCore.install ok) (progress + 1) hr
      simp only [RetainedCore.install, List.length_cons] at step
      simp only [rebuild, hc, RetainedCore.install, List.length_cons]
      omega

theorem rebuild_failure_cleanup_bound (check : RetainedCore.Checker Id) (c : Controller)
    (xs : List Input) (stop : Stop)
    (h : (rebuild check c 0 xs).1 = .error stop) :
    stop.progress ≤ (budget [] xs).cleanupEdges := by
  have hp := rebuild_failure_progress check c 0 xs stop h
  have hb := (rebuild_bounds check c 0 xs).1
  simp only [budget]
  omega

/-- A metered rewind records each attempted undo, including the first failed
undo; it neither invents handles nor continues after a failure. -/
def rewind (session generation : Nat) (path : Path) :
    List Handle → Except Acceptance.Failure Path × List Handle
  | [] => (.ok path, [])
  | key :: keys =>
    match RetainedCore.undo session generation path key with
    | .error e => (.error e, [key])
    | .ok parent =>
      let r := rewind session generation parent keys
      (r.1, key :: r.2)

theorem rewind_erases (session generation : Nat) (path : Path) (keys : List Handle) :
    (rewind session generation path keys).1 = RetainedCore.rewind session generation path keys := by
  induction keys generalizing path with
  | nil => rfl
  | cons key keys ih =>
    cases h : RetainedCore.undo session generation path key with
    | error e => simp [rewind, RetainedCore.rewind, Zcash.Chain.Retained.rewind, h]
    | ok parent =>
      simp only [rewind, h, RetainedCore.rewind, Zcash.Chain.Retained.rewind]
      exact ih parent

theorem rewind_prefix (session generation : Nat) (path : Path) (keys : List Handle) :
    Prefix (rewind session generation path keys).2 keys := by
  induction keys generalizing path with
  | nil => exact .nil []
  | cons key keys ih =>
    cases h : RetainedCore.undo session generation path key with
    | error e => simpa [rewind, h] using (Prefix.cons (x := key) (Prefix.nil keys))
    | ok parent => simpa [rewind, h] using (Prefix.cons (x := key) (ih parent))

theorem rewind_bound (session generation : Nat) (path : Path) (keys : List Handle) :
    (rewind session generation path keys).2.length ≤ keys.length :=
  prefix_length (rewind_prefix session generation path keys)

/-- The switch records only work that actually happens.  A failed rewind does
not run a checker.  Private successful edges are not published on rejection. -/
def switch (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) : RetainedCore.Outcome × List Handle × List Input :=
  let r := rewind c.session c.generation c.active keys
  match r.1 with
  | .error e => (⟨RetainedCore.retire c, some e, 0⟩, r.2, [])
  | .ok base =>
    let b := rebuild check ⟨base, c.generation, c.session⟩ 0 xs
    (RetainedCore.settle c xs.length b.1, r.2, b.2)

theorem switch_erases (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) :
    (switch check c keys xs).1 = Retained.switchM check c keys xs := by
  have hr := rewind_erases c.session c.generation c.active keys
  cases h : (rewind c.session c.generation c.active keys).1 with
  | error e =>
    have hp : RetainedCore.rewind c.session c.generation c.active keys = .error e := by rw [← hr, h]
    simp [switch, h, Retained.switchM, RetainedCore.switchM, Zcash.Chain.Retained.switchM, hp, pure]
  | ok base =>
    have hp : RetainedCore.rewind c.session c.generation c.active keys = .ok base := by rw [← hr, h]
    simp only [switch, h, Retained.switchM, RetainedCore.switchM, Zcash.Chain.Retained.switchM, hp, bind, pure]
    rw [rebuild_erases]

/-- Limits are selected solely from the requested handles and original input
buffers, before observing any validator result. -/
theorem budget_covers (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) :
    (switch check c keys xs).2.1.length ≤ (budget keys xs).undoAttempts ∧
    (switch check c keys xs).2.2.length ≤ (budget keys xs).checkerCalls ∧
    originalBytes (switch check c keys xs).2.2 ≤ (budget keys xs).originalInputBytes := by
  cases h : (rewind c.session c.generation c.active keys).1 with
  | error e =>
    simpa [switch, h, budget, originalBytes] using rewind_bound c.session c.generation c.active keys
  | ok base =>
    have hb := rebuild_bounds check ⟨base, c.generation, c.session⟩ 0 xs
    have hr := rewind_bound c.session c.generation c.active keys
    simpa [switch, h, budget] using And.intro hr hb

theorem switch_bounds (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) :
    (switch check c keys xs).2.1.length ≤ keys.length ∧
    (switch check c keys xs).2.2.length ≤ xs.length ∧
    originalBytes (switch check c keys xs).2.2 ≤ originalBytes xs := by
  cases h : (rewind c.session c.generation c.active keys).1 with
  | error e =>
    simpa [switch, h, originalBytes] using rewind_bound c.session c.generation c.active keys
  | ok base =>
    have hb := rebuild_bounds check ⟨base, c.generation, c.session⟩ 0 xs
    have hr := rewind_bound c.session c.generation c.active keys
    simpa [switch, h] using And.intro hr hb

/-- A rewind rejection publishes the original path and performs no rebuild. -/
theorem switch_rewind_failure (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) (e : Acceptance.Failure)
    (h : RetainedCore.rewind c.session c.generation c.active keys = .error e) :
    (Retained.switchM check c keys xs).published.active = c.active := by
  simp [Retained.switchM, RetainedCore.switchM, Zcash.Chain.Retained.switchM,
    h, RetainedCore.retire, pure]

/-- Rebuild failure also restores the original path, irrespective of how much
private work preceded the first rejected input. -/
theorem switch_rebuild_failure (check : RetainedCore.Checker Id) (c : Controller)
    (keys : List Handle) (xs : List Input) (base : Path) (stop : Stop)
    (hr : RetainedCore.rewind c.session c.generation c.active keys = .ok base)
    (hb : RetainedCore.rebuildM check ⟨base, c.generation, c.session⟩ 0 xs = .error stop) :
    (Retained.switchM check c keys xs).published.active = c.active := by
  simp [Retained.switchM, RetainedCore.switchM, Zcash.Chain.Retained.switchM,
    hr, hb, RetainedCore.settle, Zcash.Chain.Retained.settle, bind, pure]

/-- Failed replacement retains the original active path; generation retirement
is an ownership operation, not publication of a partially checked suffix. -/
theorem failed_rebuild_unpublished (c : Controller) (count : Nat) (stop : Stop) :
    (RetainedCore.settle c count (.error stop)).published.active = c.active := by
  rfl

end Zcash.Experimental.NU8.Resources.Retention
