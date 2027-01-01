module

public import Zcash.Runtime.Historical.WorkerStage
public import Zcash.Runtime.Historical.BranchBudget
import all Zcash.Runtime.Historical.WorkerStage
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerStage

open Zcash.Chain.Historical.Branch

/-- The append-only owner holds decoded inputs in reverse wire order; these
are the entered immutable occurrences, not speculative validation results. -/
structure Stage.Source (s : Stage) (owner : Owner) (undoCount blockCount budget : Nat)
    (undo : List Nat) (blocks : List Candidate) : Prop where
  ownership : s.owner = owner
  undoDeclared : s.undoCount = undoCount
  blockDeclared : s.blockCount = blockCount
  allowance : s.budget = budget
  position : s.next = undo.length + blocks.length
  undoInput : s.undo = undo.reverse
  blockInput : s.blocks = blocks.reverse

theorem Stage.source_begin (owner : Owner) (undoCount blockCount : Nat) (budget : Option Nat) :
    (Stage.begin owner undoCount blockCount budget).Source owner undoCount blockCount
      (budget.getD blockCount) [] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Stage.Source.bound {s owner u b n undo blocks}
    (h : Stage.Source s owner u b n undo blocks) : s.bound owner.generation owner.wire = true := by
  simp [Stage.bound, h.ownership]

/-- The next undo ordinal is the length of the already entered undo prefix. -/
theorem Stage.Source.appendUndo {s owner u b n undo issued}
    (h : Stage.Source s owner u b n undo []) (room : undo.length < u) :
    ∃ next, s.appendUndo owner.generation owner.wire undo.length issued = .ok next ∧
      next.Source owner u b n (undo ++ [issued]) [] := by
  refine ⟨{ s with next := undo.length + 1, undo := issued :: s.undo }, ?_, ?_⟩
  · simp [Stage.appendUndo, h.bound, h.position, h.undoDeclared, room, bind, Except.bind,
      pure, Except.pure]
  · exact ⟨h.ownership, h.undoDeclared, h.blockDeclared, h.allowance, by simp,
      by simp [h.undoInput], h.blockInput⟩

/-- Blocks follow the complete undo prefix. No count bound on the logical
replacement other than the entered cardinality appears in this step. -/
theorem Stage.Source.appendBlock {s owner u b n undo blocks block}
    (h : Stage.Source s owner u b n undo blocks) (undone : undo.length = u) (room : blocks.length < b) :
    ∃ next, s.appendBlock owner.generation owner.wire (u + blocks.length) block = .ok next ∧
      next.Source owner u b n undo (blocks ++ [block]) := by
  refine ⟨{ s with next := u + blocks.length + 1, blocks := block :: s.blocks }, ?_, ?_⟩
  · have upper : u + blocks.length < u + b := Nat.add_lt_add_left room u
    simp [Stage.appendBlock, h.bound, h.position, h.undoDeclared, h.blockDeclared, undone, upper,
      Nat.le_add_right, bind, Except.bind, pure, Except.pure]
  · exact ⟨h.ownership, h.undoDeclared, h.blockDeclared, h.allowance,
      by simp [undone, Nat.add_assoc], h.undoInput, by simp [h.blockInput]⟩

/-- Once both counts are reached, the worker derives the handles from the
incumbent and the exact submitted undo IDs. There is no collector premise. -/
theorem Stage.Source.ready {s owner u b n undo blocks c keys}
    (h : Stage.Source s owner u b n undo blocks) (same : c.generation = owner.generation)
    (undone : undo.length = u) (entered : blocks.length = b)
    (cut : selectHandles c.generation c.active.records undo = .ok keys) :
    s.ready c owner.wire = .ok (keys, blocks) := by
  have owned : s.bound c.generation owner.wire = true := same.symm ▸ h.bound
  simp [Stage.ready, owned, h.position, h.undoDeclared, h.blockDeclared, undone, entered,
    h.undoInput, h.blockInput, cut, bind, Except.bind, pure, Except.pure]

/-- Stale input cannot select a retained state, even if the state bytes have
returned to an earlier value. A different begin invocation is also stale. -/
theorem Stage.ready_stale {s : Stage} {c : Controller} {owner : List Nat}
    (stale : s.owner.generation ≠ c.generation ∨ s.owner.wire ≠ owner) :
    s.ready c owner = .error .stale := by
  rcases stale with stale | stale <;>
    simp [Stage.ready, Stage.bound, stale, throw, throwThe, bind, Except.bind] <;> rfl

theorem Stage.ready_incomplete {s : Stage} {c : Controller} {owner : List Nat}
    (live : s.bound c.generation owner = true)
    (truncated : s.next ≠ s.undoCount + s.blockCount) :
    s.ready c owner = .error .record := by
  simp [Stage.ready, live, truncated, throw, throwThe, bind, Except.bind]
  rfl

/-- Worker commit uses the exact ordered input, with the same controller and
checker as the ordinary switch. -/
theorem commitStaged_source {s c owner u b n undo blocks keys} {checker : Nat → Checker IO}
    (h : Stage.Source s owner u b n undo blocks) (same : c.generation = owner.generation)
    (undone : undo.length = u) (entered : blocks.length = b)
    (cut : selectHandles c.generation c.active.records undo = .ok keys) :
    commitStaged checker c owner.wire s = switchM (checker (c.generation + n)) c keys blocks := by
  simp only [commitStaged, h.ready same undone entered cut, h.allowance]

theorem commitStaged_refused {s c owner out} {checker : Nat → Checker IO}
    (ran : Returned (commitStaged checker c owner s) out) (failed : out.failure ≠ none) :
    out.published.active = c.active := by
  cases checked : s.ready c owner with
  | error why =>
    obtain ⟨_,_,ran⟩ := ran
    simp only [commitStaged, checked] at ran
    cases ran
    rfl
  | ok pair =>
    obtain ⟨keys,blocks⟩ := pair
    exact switchM_refused (by simpa only [commitStaged, checked] using ran) failed

end Zcash.Runtime.Historical.BranchProbe.WorkerStage
