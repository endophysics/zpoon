module

public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Experimental.NU8.Acceptance.Retained

@[expose] public section

namespace Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical Acceptance
open Zcash.Chain.Historical.Selection (Status)

/-- The historical spine ends at the *actual* predecessor on this branch. A
nonempty suffix consists solely of private NU8 certificates. Neither side
is reconstructed from the other's projection. -/
structure Image where
  past : Branch.Path
  recent : List RetainedCore.Edge

def Image.phase (p : Image) : RetainedCore.Phase :=
  match p.recent with
  | [] => .historical p.past.state
  | e :: _ => e.after

def Image.suffix (p : Image) : RetainedCore.Path := ⟨p.phase, p.recent⟩

def Image.height (p : Image) := match p.phase with
  | .historical s => s.height
  | .modern s => s.height

def Image.profile (p : Image) := match p.phase with
  | .historical s => s.profile
  | .modern s => s.profile

def Image.work (p : Image) := match p.phase with
  | .historical s => s.chainWork
  | .modern s => s.chainWork

/-- The historical observations are immutable evidence, never live replies.
`receivedAt` on the block is the check time, not the first-reception time. -/
structure Request where
  rank : Nat
  block : Branch.Candidate

structure Frame where
  before : Image
  session : Nat
  generation : Nat
  request : Request

structure Path where
  image : Image
  frames : List Frame

structure Controller where
  active : Path
  generation : Nat
  session : Nat

/-- Both APIs require sealed successes indexed by the exact parent and input.
The session is supplied by the controller, not the candidate. -/
structure Validators (m : Type → Type) where
  historical : Nat → Branch.Checker m
  modern : Nat → Retained.Checker m

inductive Refusal where
  | historical (reason : Branch.Failure)
  | modern (reason : Acceptance.Failure)
  | context

def classify : Refusal → Status
  | .historical e => Zcash.Chain.Historical.Selection.classify e
  | .modern (.rejected _) | .modern (.malformed _) => .rejected
  | .modern .timeDeferred => .timeDeferred
  | .modern (.unsupported _) | .modern (.deployment _) | .modern (.unsupportedCause ..) => .unsupported
  | .modern (.context .unknownParent) => .unknownParent
  | .modern (.context .pending) => .pending
  | .modern (.context _) => .wrongContext
  | .modern (.provider _) | .modern (.operational _) | .modern (.operation ..)
  | .modern (.quota _) => .blocked
  | .modern (.stale _) => .stale
  | .context => .wrongContext

structure Checked (c : Controller) (x : Request) where private mk ::
  image : Image

def before (c : Controller) (x : Request) : Frame := ⟨c.active.image,c.session,c.generation,x⟩

def historicalParent (c : Controller) : Branch.Controller := ⟨c.active.image.past,c.generation⟩

def modernScope (c : Controller) (x : Request) :=
  scope c.active.image.phase.view c.generation x.block.source

def extend (p : Image) (generation : Nat) (source : Branch.Input)
    (ok : Ready (scope p.phase.view generation source)) : Image :=
  ⟨p.past, ⟨generation,source,p.phase,ok⟩ :: p.recent⟩

/-- Dispatch examines only the retained deployment and the next height.
A first modern edge must be the activation edge. The historical validator
never receives a legacy projection of a modern image. -/
inductive Lane where
  | historical | activation | modern
  deriving DecidableEq, Repr

def route (p : Image) : Except Refusal Lane :=
  match Deployment.select p.profile (p.height + 1) with
  | .error e => .error (.modern e)
  | .ok .historical => if p.recent.isEmpty then .ok .historical else .error .context
  | .ok (.modern activation) =>
    if p.recent.isEmpty then
      if p.height + 1 = activation then .ok .activation else .error .context
    else if activation < p.height + 1 then .ok .modern else .error .context

@[no_expose] def checkM [Monad m] (v : Validators m) (c : Controller) (x : Request) :
    m (Except Refusal (Checked c x)) := do
  match route c.active.image with
  | .error e => return .error e
  | .ok .historical =>
    match ← v.historical c.session (historicalParent c) x.block with
    | .error e => return .error (.historical e)
    | .ok ok => return .ok ⟨⟨(Branch.install ok).active,[]⟩⟩
  | .ok .activation | .ok .modern =>
    unless x.block.receipts.isEmpty do return .error .context
    match ← v.modern c.session (modernScope c x) with
    | .error e => return .error (.modern e)
    | .ok ok => return .ok ⟨extend c.active.image c.generation x.block.source ok⟩

/-- The only public readout of a success is the branch produced by the
maintained historical checker or the very `Ready` for the indexed scope. -/
inductive Issued (v : Validators Id) (c : Controller) (x : Request) : Image → Prop where
  | historical (ok : Branch.Checked (historicalParent c) x.block)
      (lane : route c.active.image = .ok .historical)
      (checked : v.historical c.session (historicalParent c) x.block = .ok ok) :
      Issued v c x ⟨(Branch.install ok).active,[]⟩
  | modern (ok : Ready (modernScope c x))
      (lane : route c.active.image = .ok .activation ∨ route c.active.image = .ok .modern)
      (empty : x.block.receipts.isEmpty = true)
      (checked : v.modern c.session (modernScope c x) = .ok ok) :
      Issued v c x (extend c.active.image c.generation x.block.source ok)

theorem issued {v : Validators Id} {c x ok} (success : checkM v c x = .ok ok) :
    Issued v c x ok.image := by
  cases lane : route c.active.image with
  | error e => simp [checkM,lane,pure] at success
  | ok phase =>
    cases phase with
    | historical =>
      cases h : v.historical c.session (historicalParent c) x.block with
      | error e => simp [checkM,lane,h,bind,pure] at success
      | ok old =>
        simp only [checkM,lane,h,bind,pure] at success
        cases success
        exact .historical old lane h
    | activation | modern =>
      cases empty : x.block.receipts.isEmpty with
      | false => simp [checkM,lane,empty,pure] at success
      | true =>
        cases h : v.modern c.session (modernScope c x) with
        | error e => simp [checkM,lane,empty,h,bind,pure] at success
        | ok ready =>
          simp only [checkM,lane,empty,h,bind,pure,↓reduceIte] at success
          cases success
          exact .modern ready (by simp [lane]) empty h

def install {c x} (ok : Checked c x) : Controller :=
  ⟨⟨ok.image, before c x :: c.active.frames⟩, c.generation + 1, c.session⟩

def retire (c : Controller) : Controller := { c with generation := c.generation + 1 }

/-- Only internal ordinals, derived from the active spine, may identify a
cut. There is no operation accepting a before-image or a child on the wire. -/
def pop (session generation : Nat) (p : Path) (rank : Nat) : Except Refusal Path :=
  match p.frames with
  | [] => .error .context
  | f :: earlier =>
    if f.session = session ∧ f.generation < generation ∧ f.request.rank = rank then
      .ok ⟨f.before,earlier⟩
    else .error .context

def rewind (session generation : Nat) (p : Path) (keys : List Nat) :=
  Zcash.Chain.Retained.rewind (pop session generation) p keys

abbrev Stop := Zcash.Chain.Retained.Stop Refusal
abbrev Outcome := Zcash.Chain.Retained.Outcome Controller Refusal

def rebuildM [Monad m] (v : Validators m) (c : Controller) (progress : Nat) (xs : List Request) :
    m (Except Stop Controller) :=
  Zcash.Chain.Retained.rebuildM Controller.generation (checkM v) install c progress xs

def settle (c : Controller) (count : Nat) : Except Stop Controller → Outcome :=
  Zcash.Chain.Retained.settle (fun c generation => {c with generation}) retire c count

def switchM [Monad m] (v : Validators m) (c : Controller) (keys : List Nat) (xs : List Request) : m Outcome :=
  Zcash.Chain.Retained.switchM Controller.generation Controller.active
    (fun p g => ⟨p,g,c.session⟩) retire (rewind c.session) (rebuildM v) settle c keys xs

end Zcash.Experimental.NU8.Selection
