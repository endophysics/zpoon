module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan
public import Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open MixedShielded (Job Evidence)
open Authorization.Shielded (Call Role Receipt)

/-- An observation records an actual individual decision. It is not a native
receipt and cannot be fed back into a verifier as a verdict. -/
structure Observation where
  jobIndex : Nat
  job : Job
  site : Site
  use : Use
  accepted : Bool
  native : Bool

structure Report where
  result : Except Failure Unit
  observations : List Observation := []

def stop (f : Failure) : Report := ⟨.error f,[]⟩
def mismatch : Report := stop (.provider "RedJubjub association")

def Report.before (head : Report) (tail : Unit → Report) : Report :=
  match head.result with
  | .error _ => head
  | .ok _ => let next := tail (); ⟨next.result,head.observations ++ next.observations⟩

/-- Only use after matching the *whole* typed call list and the fold readback.
Proof decisions are never attributed to a signature. -/
def checkCalls (i : Nat) (j : Job) : List Step → List Receipt → Report
  | [], [] => ⟨.ok (),[]⟩
  | .proof _ _ _ :: ps, r :: rs =>
    if r.accepted then checkCalls i j ps rs else stop (.rejected (.comparedSaplingProof j.occurrence))
  | .signature site use :: ps, r :: rs =>
    let computed := use.verify site
    let obs : Observation := ⟨i,j,site,use,computed,r.accepted⟩
    if computed != r.accepted then ⟨.error (.provider "RedJubjub disagreement"),[obs]⟩
    else if computed then
      let next := checkCalls i j ps rs
      ⟨next.result,obs :: next.observations⟩
    else ⟨.error (.rejected (.comparedRedJubjub j.occurrence)),[obs]⟩
  | _, _ => mismatch

def unrelated (j : Job) (e : Evidence) : Report :=
  if !MixedShielded.association j e then mismatch
  else if e.receipts.all Receipt.accepted then ⟨.ok (),[]⟩
  else stop (mixedError (.invalid j.occurrence))

/-- An independently derived key, exact arguments and order are mandatory,
including on a negative individual receipt. Transport separately checks the
immutable request, including the resolved context, before calling this gate. -/
def checkInputs (i : Nat) (j : Job) (e : Evidence) {w : Wire} (x : Inputs w) : Report :=
  let binding := x.bindingUse
  let steps := x.stepsWithBinding binding
  if binding.key.val.representation = e.derived ∧ steps.map Step.call = e.receipts.map Receipt.call then
    checkCalls i j steps e.receipts
  else mismatch

def prepareFailure (j : Job) : Refusal → Failure
  | .shape => .provider "Sapling source inventory"
  | .fields _ => .rejected (.saplingSource j.occurrence)
  | .variant => .unsupported "Sapling signature variant"

@[no_expose] def checkJob (i : Nat) (j : Job) (e : Evidence) : Report :=
  match prepare j with
  | .error f => stop (prepareFailure j f)
  | .ok none => unrelated j e
  | .ok (some ⟨_,x⟩) => checkInputs i j e x

def scan : Nat → List Job → List Evidence → Report
  | _, [], [] => ⟨.ok (),[]⟩
  | i, j :: js, e :: es => (checkJob i j e).before fun _ => scan (i+1) js es
  | _, _, _ => mismatch

def inspect (p : MixedShielded.Plan) (es : List Evidence) : Report := scan 0 (MixedShielded.jobs p) es

def collect [Monad n] (observe : List Observation → n Unit)
    (native : Economics.Candidate → MixedShielded.Plan → n (Except Failure Answers))
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : n (Except Failure Answers) := do
  match ← native c plan with
  | .error f => return .error f
  | .ok a =>
    let report := inspect plan a.shielded
    observe report.observations
    return report.result.map (fun _ => a)

def withObserver [Monad n] (observe : List Observation → n Unit) (native : Backend n) : Backend n :=
  { native with collect := collect observe native.collect }

def withConcrete [Monad n] (native : Backend n) : Backend n := withObserver (fun _ => pure ()) native

end Zcash.Experimental.NU8.Acceptance.RedJubjub
