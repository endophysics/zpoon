module

public import Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Experimental.NU8.Acceptance.RetainedProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Retained

open Zcash.Chain.Historical
abbrev Input := Branch.Input
abbrev Phase := RetainedCore.Phase
abbrev Edge := RetainedCore.Edge
abbrev Path := RetainedCore.Path
abbrev Controller := RetainedCore.Controller
abbrev Handle := RetainedCore.Handle
abbrev Pending := RetainedCore.Pending
abbrev Outcome := RetainedCore.Outcome
abbrev Checker (m : Type → Type) := (q : Scope) → m (Except Failure (Ready q))

/-- Import only a historical predecessor. The separate ancestry theorem must
establish that this is the configured activation predecessor. -/
def Controller.start (session : Nat) (old : Zcash.Validation.Historical.State) : Controller :=
  ⟨⟨.historical old, []⟩, 0, session⟩

def handle (c : Controller) (e : Edge) : Handle := RetainedCore.handle c e

def selectHandles (c : Controller) : List Nat → Except Failure (List Handle) :=
  go c.active.records
where
  go : List Edge → List Nat → Except Failure (List Handle)
    | _, [] => .ok []
    | [], _ :: _ => .error (.stale "empty retained path")
    | e :: es, id :: ids =>
      if e.issued = id then (go es ids).map (handle c e :: ·)
      else .error (.stale "retained occurrence")

def rewind (c : Controller) (keys : List Handle) : Except Failure Path :=
  RetainedCore.rewind c.session c.generation c.active keys

def switchM [Monad m] (check : Checker m) (c : Controller) (keys : List Handle)
    (inputs : List Input) : m Outcome :=
  RetainedCore.switchM check c keys inputs

def pending (c : Controller) (source : Input) : Pending := RetainedCore.pending c source

def current (c : Controller) (p : Pending) (session generation : Nat) (source : Input) : Bool :=
  RetainedCore.current c p session generation source

def reissue (c : Controller) (p : Pending) (session generation : Nat) (source : Input) : Except Failure Scope :=
  RetainedCore.reissue c p session generation source

def resumeM [Monad m] (check : Checker m) (c : Controller) (p : Pending)
    (session generation : Nat) (source : Input) : m Outcome :=
  RetainedCore.resumeM check c p session generation source

/-- Detaching the activation transition restores the original historical
object, not a reconstruction from the experimental embedding. -/
theorem activation_undo (session generation : Nat) (old : Zcash.Validation.Historical.State)
    (source : Input) (ok : Ready (scope (embed old) generation source)) :
    let c : Controller := ⟨⟨.historical old, []⟩, generation, session⟩
    let next := RetainedCore.install (c := c) (x := source) ok
    let edge : Edge := ⟨generation, source, .historical old, ok⟩
    RetainedCore.undo next.session next.generation next.active (handle next edge) = .ok c.active :=
  RetainedCore.undo_install (c := ⟨⟨.historical old, []⟩, generation, session⟩) (x := source) ok

end Zcash.Experimental.NU8.Acceptance.Retained
