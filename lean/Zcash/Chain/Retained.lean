module

@[expose] public section

namespace Zcash.Chain.Retained

/-- The kernel controls sequencing and atomic publication; the caller owns the
state images, checked transition, and occurrence-specific undo operation. -/
@[simp] def rewind {Path Handle Error : Type} (undo : Path → Handle → Except Error Path)
    (path : Path) : List Handle → Except Error Path
  | [] => .ok path
  | key :: keys => match undo path key with
    | .error reason => .error reason
    | .ok parent => rewind undo parent keys

structure Stop (Error : Type) where
  reason : Error
  progress : Nat
  issued : Nat

@[simp] def rebuildM {m : Type → Type} [Monad m] {Controller Input Error : Type}
    {Checked : Controller → Input → Type}
    (generation : Controller → Nat)
    (check : (c : Controller) → (x : Input) → m (Except Error (Checked c x)))
    (install : {c : Controller} → {x : Input} → Checked c x → Controller)
    (work : Controller) (progress : Nat) : List Input → m (Except (Stop Error) Controller)
  | [] => pure (.ok work)
  | input :: rest => do
    match ← check work input with
    | .error e => return .error ⟨e, progress, generation work⟩
    | .ok accepted => rebuildM generation check install (install accepted) (progress + 1) rest

structure Outcome (Controller Error : Type) where
  published : Controller
  failure : Option Error
  progress : Nat

@[simp] def settle {Controller Error : Type} (restore : Controller → Nat → Controller)
    (retire : Controller → Controller) (original : Controller) (count : Nat) :
    Except (Stop Error) Controller → Outcome Controller Error
  | .error stop => ⟨restore original (stop.issued + 1), some stop.reason, stop.progress⟩
  | .ok work => ⟨if count = 0 then retire work else work, none, count⟩

def switchM {m : Type → Type} [Monad m] {Controller Path Handle Input Error : Type}
    (generation : Controller → Nat) (active : Controller → Path)
    (atPath : Path → Nat → Controller) (retire : Controller → Controller)
    (rewindOp : Nat → Path → List Handle → Except Error Path)
    (rebuildOp : Controller → Nat → List Input → m (Except (Stop Error) Controller))
    (settleOp : Controller → Nat → Except (Stop Error) Controller → Outcome Controller Error)
    (c : Controller) (keys : List Handle) (blocks : List Input) : m (Outcome Controller Error) := do
  match rewindOp (generation c) (active c) keys with
  | .error reason => return ⟨retire c, some reason, 0⟩
  | .ok base =>
    let result ← rebuildOp (atPath base (generation c)) 0 blocks
    return settleOp c blocks.length result

end Zcash.Chain.Retained
