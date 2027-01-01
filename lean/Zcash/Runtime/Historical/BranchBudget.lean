module

public import Zcash.Runtime.Historical.RetainedReplay
public import Zcash.Runtime.Historical.WorkerPublication
import all Zcash.Runtime.Historical.WorkerPublication
public import Zcash.Chain.Historical.RegistryProofs
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.SelectionExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection WorkerPublication

/-- The selected worker has a single generation gate. Increasing an already
adequate allowance does not alter any IO, including a refusal or its diagnostics. -/
theorem attemptWith_budget_eq {p realize c x lo hi}
    (low : c.generation < lo) (high : c.generation < hi) :
    attemptWith p lo realize c x = attemptWith p hi realize c x := by
  simp only [attemptWith, Nat.not_le_of_lt low, Nat.not_le_of_lt high, ↓reduceIte]

/-- Zero admits no checker call. Neither allocation nor validation is reached. -/
theorem attemptWith_budget_zero {p realize c x} :
    attemptWith p c.generation realize c x = pure (.error .attemptBudget) := by
  simp only [attemptWith, Nat.le_refl, ↓reduceIte]

/-- The sealed actor preserves the mandatory append (or append refusal)
when the allowance changes: only the entered checker sees that number. -/
theorem persisted_budget_eq {p realize c x lo hi context spool failed}
    (low : c.generation < lo) (high : c.generation < hi) :
    persistAttempt context spool failed (attemptWith p lo realize) c x =
      persistAttempt context spool failed (attemptWith p hi realize) c x := by
  unfold persistAttempt
  rw [attemptWith_budget_eq low high]

private theorem rebuild_budget_eq {p realize context spool failed work progress blocks lo hi}
    (low : work.generation + blocks.length ≤ lo)
    (high : work.generation + blocks.length ≤ hi) :
    rebuildM (persistAttempt context spool failed (attemptWith p lo realize)) work progress blocks =
      rebuildM (persistAttempt context spool failed (attemptWith p hi realize)) work progress blocks := by
  induction blocks generalizing work progress with
  | nil => rfl
  | cons x rest ih =>
    have first := persisted_budget_eq (context := context) (spool := spool) (failed := failed)
      (p := p) (realize := realize) (x := x)
      (show work.generation < lo by simp only [List.length_cons] at low; omega)
      (show work.generation < hi by simp only [List.length_cons] at high; omega)
    simp only [rebuildM, first]
    congr 1
    funext result
    cases result with
    | error => rfl
    | ok accepted =>
      apply ih
      · change work.generation + 1 + rest.length ≤ lo
        simp only [List.length_cons] at low
        omega
      · change work.generation + 1 + rest.length ≤ hi
        simp only [List.length_cons] at high
        omega

/-- A direct or staged switch needs exactly one dispatch allowance per
submitted occurrence, regardless of undo depth. This equality is between
actual IO computations, including early stops, not two successful runs. -/
theorem switchM_budget_eq {p realize context spool failed c keys blocks budget} (adequate : blocks.length ≤ budget) :
    switchM (persistAttempt context spool failed (attemptWith p (c.generation + budget) realize)) c keys blocks =
      switchM (persistAttempt context spool failed (attemptWith p (c.generation + blocks.length) realize)) c keys blocks := by
  unfold switchM
  cases cut : rewind c.generation c.active keys with
  | error => rfl
  | ok base =>
    have eq := rebuild_budget_eq (context := context) (spool := spool) (failed := failed)
      (p := p) (realize := realize)
      (work := ⟨base,c.generation⟩) (progress := 0)
      (Nat.add_le_add_left adequate c.generation) (Nat.le_refl (c.generation + blocks.length))
    dsimp only
    rw [eq]

/-- A retained check has one attempt at the contender's actual parent.
Selection sets its fresh generation from the incumbent, not the contender. -/
theorem completeM_budget_eq {p realize context spool failed book rank x budget} (adequate : 1 ≤ budget) :
    completeM (persistAttempt context spool failed (attemptWith p (book.current.generation + budget) realize)) book rank x =
      completeM (persistAttempt context spool failed (attemptWith p (book.current.generation + 1) realize)) book rank x := by
  unfold completeM
  cases h : checkedAt book rank x with
  | error => rfl
  | ok pair =>
    obtain ⟨parent, candidate⟩ := pair
    obtain ⟨_,_,_,tip,_,_,same,_,_⟩ := checkedAt_info h
    subst parent
    have low : book.current.generation < book.current.generation + budget := by omega
    dsimp only
    rw [persisted_budget_eq (c := ⟨tip.path,book.current.generation⟩) low (Nat.lt_succ_self _)]

/-- The default retained allowance comes from the ordered replay, not the
number of stored tips or the number of earlier commands in this session. -/
theorem chooseRetained_budget_eq {p realize context spool failed book tip key budget}
    (selected : nominate book = .ok tip) (adequate : (replacement book tip).length ≤ budget) :
    chooseRetained p realize (persistAttempt context spool failed) (book.current.generation + budget) book key =
      chooseRetained p realize (persistAttempt context spool failed)
        (book.current.generation + (replacement book tip).length) book key := by
  simp only [chooseRetained, publishM, selected]
  split
  · rw [switchM_budget_eq adequate]
  · rfl
end Zcash.Runtime.Historical.BranchProbe
