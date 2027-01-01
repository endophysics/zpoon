module

public import Zcash.Chain.Historical.BranchExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerStage

open Zcash.Chain.Historical.Branch

/-- The generation binds the incumbent; the invocation prevents reusing an
aborted or replaced stage while that same incumbent is still live. The
worker binds one validation mode for the lifetime of the enclosing session. -/
structure Owner where
  generation : Nat
  invocation : Nat
  deriving DecidableEq

def Owner.wire (owner : Owner) : List Nat := [owner.generation, owner.invocation]

structure Stage where private mk ::
  owner : Owner
  undoCount : Nat
  blockCount : Nat
  budget : Nat
  next : Nat
  /-- Newest appended entry first; `ready` restores wire order. -/
  undo : List Nat
  blocks : List Candidate

/-- A zero budget permits an undo-only replacement, but no checker calls.
Absent budget grants one check per entered replacement candidate. -/
@[no_expose] def Stage.begin (owner : Owner) (undoCount blockCount : Nat) (budget : Option Nat) : Stage :=
  ⟨owner, undoCount, blockCount, budget.getD blockCount, 0, [], []⟩

def Stage.bound (stage : Stage) (generation : Nat) (owner : List Nat) : Bool :=
  stage.owner.generation == generation && stage.owner.wire == owner

@[no_expose] def Stage.appendUndo (stage : Stage) (generation : Nat) (owner : List Nat)
    (ordinal issued : Nat) : Except Failure Stage := do
  unless stage.bound generation owner do throw .stale
  unless ordinal == stage.next && ordinal < stage.undoCount do throw .record
  return { stage with next := ordinal + 1, undo := issued :: stage.undo }

@[no_expose] def Stage.appendBlock (stage : Stage) (generation : Nat) (owner : List Nat)
    (ordinal : Nat) (block : Candidate) : Except Failure Stage := do
  unless stage.bound generation owner do throw .stale
  unless ordinal == stage.next && stage.undoCount ≤ ordinal && ordinal < stage.undoCount + stage.blockCount do
    throw .record
  return { stage with next := ordinal + 1, blocks := block :: stage.blocks }

/-- Commit extracts only the exact append sequence anchored to the actual
incumbent. No staged input is a receipt of private validation or a path. -/
@[no_expose] def Stage.ready (stage : Stage) (c : Controller) (owner : List Nat) :
    Except Failure (List Handle × List Candidate) := do
  unless stage.bound c.generation owner do throw .stale
  unless stage.next == stage.undoCount + stage.blockCount do throw .record
  let keys ← selectHandles c.generation c.active.records stage.undo.reverse
  return (keys, stage.blocks.reverse)

def commitStaged (checker : Nat → Checker IO) (c : Controller) (owner : List Nat) (stage : Stage) : IO Outcome :=
  match stage.ready c owner with
  | .error e => pure ⟨retire c, some e, 0⟩
  | .ok (keys, blocks) => switchM (checker (c.generation + stage.budget)) c keys blocks

end Zcash.Runtime.Historical.BranchProbe.WorkerStage
