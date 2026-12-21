module

public import Zcash.Chain.Retained
public import Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RetainedCore

open Zcash.Chain.Historical
abbrev Input := Branch.Input

/-- The activation predecessor is kept in its original representation. -/
inductive Phase where
  | historical (old : Zcash.Validation.Historical.State)
  | modern (state : State)

def Phase.view : Phase → State
  | .historical old => embed old
  | .modern state => state

def Phase.ConsensusEq : Phase → Phase → Prop
  | .historical a, .historical b => Branch.ConsensusEq a b
  | .modern a, .modern b => Acceptance.ConsensusEq a b
  | _, _ => False

instance (a b : Phase) : Decidable (a.ConsensusEq b) := by
  cases a <;> cases b <;> dsimp [Phase.ConsensusEq] <;> infer_instance

theorem Phase.ConsensusEq.refl (p : Phase) : p.ConsensusEq p := by
  cases p with
  | historical s => exact Branch.ConsensusEq.refl s
  | modern s => exact Acceptance.ConsensusEq.refl s

section

/-- Retains the exact checked certificate and the original phase before-image. -/
structure Edge where
  issued : Nat
  source : Input
  before : Phase
  checked : Ready (scope before.view issued source)

def Edge.after (e : Edge) : Phase := .modern (Ready.after e.checked)

structure Path where
  state : Phase
  records : List (Edge)

structure Controller where
  active : Path
  generation : Nat
  session : Nat

structure Handle where
  generation : Nat
  session : Nat
  issued : Nat
  source : Input
  parent : Phase
  child : Phase

def handle (c : Controller) (edge : Edge) : Handle :=
  ⟨c.generation, c.session, edge.issued, edge.source, edge.before, Edge.after edge⟩

def applicable (c : Controller) (edge : Edge) (key : Handle) : Bool :=
  key.generation == c.generation && key.session == c.session && key.issued == edge.issued &&
  decide (key.source = edge.source) && decide (key.parent.ConsensusEq edge.before) &&
  decide (key.child.ConsensusEq (Edge.after edge)) && decide (c.active.state.ConsensusEq (Edge.after edge))

def undo (session generation : Nat) (path : Path) (key : Handle) : Except Failure (Path) :=
  match path.records with
  | [] => .error (.stale "empty retained path")
  | edge :: earlier =>
    if applicable ⟨path, generation, session⟩ edge key then
      .ok ⟨edge.before, earlier⟩
    else .error (.stale "retained occurrence")

def rewind (session generation : Nat) (path : Path) (keys : List Handle) : Except Failure (Path) :=
  Zcash.Chain.Retained.rewind (undo session generation) path keys

abbrev Checker (m : Type → Type) := (q : Scope) → m (Except Failure (Ready q))

def install {c : Controller} {x : Input}
    (ok : Ready (scope c.active.state.view c.generation x)) : Controller :=
  let edge : Edge := ⟨c.generation, x, c.active.state, ok⟩
  ⟨⟨Edge.after edge, edge :: c.active.records⟩, c.generation + 1, c.session⟩

def checkAt [Monad m] (check : Checker m) (c : Controller) (x : Input) :=
  check (scope c.active.state.view c.generation x)

abbrev Stop := Zcash.Chain.Retained.Stop Failure
abbrev Outcome := Zcash.Chain.Retained.Outcome (Controller) Failure

def rebuildM [Monad m] (check : Checker m) (c : Controller) (progress : Nat)
    (inputs : List Input) : m (Except Stop (Controller)) :=
  Zcash.Chain.Retained.rebuildM Controller.generation (checkAt check)
    (install) c progress inputs

def retire (c : Controller) : Controller := { c with generation := c.generation + 1 }

def settle (c : Controller) (count : Nat) : Except Stop (Controller) → Outcome :=
  Zcash.Chain.Retained.settle (fun c generation => { c with generation }) (retire) c count

def switchM [Monad m] (check : Checker m) (c : Controller)
    (keys : List Handle) (inputs : List Input) : m (Outcome) :=
  Zcash.Chain.Retained.switchM Controller.generation Controller.active
    (fun path generation => ⟨path, generation, c.session⟩) (retire)
    (rewind c.session) (rebuildM check) (settle) c keys inputs

/-- A live token is scoped to one owner and source, not a transferable receipt. -/
structure Pending where
  session : Nat
  generation : Nat
  parent : Phase
  source : Input

def pending (c : Controller) (source : Input) : Pending :=
  ⟨c.session, c.generation, c.active.state, source⟩

def current (c : Controller) (p : Pending) (session generation : Nat) (source : Input) : Bool :=
  session == p.session && session == c.session && generation == p.generation && generation == c.generation &&
  decide (source = p.source) && decide (p.parent.ConsensusEq c.active.state)

/-- Reissue constructs the entire scope again; no suspended validator continuation survives. -/
def reissue (c : Controller) (p : Pending) (session generation : Nat) (source : Input) : Except Failure Scope :=
  if current c p session generation source then .ok (scope c.active.state.view c.generation source)
  else .error (.stale "pending owner")

def resumeM [Monad m] (check : Checker m) (c : Controller) (p : Pending)
    (session generation : Nat) (source : Input) : m (Outcome) := do
  if current c p session generation source then
    switchM check c [] [source]
  else pure ⟨retire c, some (.stale "pending owner"), 0⟩

end
end Zcash.Experimental.NU8.Acceptance.RetainedCore
