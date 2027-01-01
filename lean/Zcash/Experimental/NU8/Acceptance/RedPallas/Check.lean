module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Operation
public import Zcash.Experimental.NU8.Acceptance.Ready

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas

open MixedShielded (Job Plan jobs association)
open Authorization.Shielded (Call Receipt)
open Zcash.Validation.Historical.Pallas (realization)

/-- A local observation is not a native receipt. It is emitted at the individual
verification branch, including when either decision is negative. -/
structure Observation where
  op : Operation
  accepted : Bool
  native : Bool

structure Report where
  result : Except Failure Unit
  observations : List Observation := []

def stop (failure : Failure) : Report := { result := .error failure }

def mismatch : Report := stop (.provider "shielded concrete correspondence")

def Report.before (tail : Unit → Report) (head : Report) : Report :=
  match head.result with
  | .error _ => head
  | .ok _ =>
    let next := tail ()
    ⟨next.result, head.observations ++ next.observations⟩

/-- The SDK reports an aggregate proof and separate typed signature decisions.
Check the former in place. Never use a combined Item failure as a signature bit. -/
def checkCalls (i : Nat) (j : Job) : List Call → List Receipt → Report
  | [], [] => { result := .ok () }
  | c :: cs, r :: rs =>
    match operation i j c with
    | none => if r.accepted then checkCalls i j cs rs else stop (.rejected (.comparedActionProof j.occurrence))
    | some op =>
      let accepted := op.verify
      let row : Observation := ⟨op, accepted, r.accepted⟩
      if accepted != r.accepted then ⟨.error (.provider "RedPallas disagreement"), [row]⟩
      else if accepted then
        let rest := checkCalls i j cs rs
        ⟨rest.result, row :: rest.observations⟩
      else ⟨.error (.rejected (.comparedRedPallas j.occurrence)), [row]⟩
  | _, _ => mismatch

/-- A hand-built plan cannot turn an unknown sighash variant into an arbitrary
message. The original resolver also checks this before digest construction. -/
def supported : Job → Bool
  | .old .. => true
  | .modern j => match j.bundle with
    | .sapling _ => true
    | .protocol p => p.source.owner.key.variant == 0 && p.binding.site.variant == some 0 &&
        p.actions.all (fun a => a.auth.site.variant == some 0)

/-- A whole job is associated before interpreting any of its bits. The left
spine of `checkCalls` is built from the resolved job by `prepareJob`; a reply
can neither choose its key nor truncate the signature demand. -/
@[no_expose] def checkJob (i : Nat) (j : Job) (e : MixedShielded.Evidence) : Report :=
  if supported j then
    match Pallas.prepareJob realization j with
    | .error f => stop f
    | .ok p =>
      if p.check e && association j e then
        match p.expected with
        | some x => checkCalls i j x.calls e.receipts
        | none =>
          if j.pool = .sapling then
            if e.receipts.all Receipt.accepted then { result := .ok () }
            else stop (mixedError (.invalid j.occurrence))
          else mismatch
      else mismatch
  else stop (.unsupported "shielded signature variant")

/-- Only the next canonical job may extend a successful prefix. Speculative
native work from later jobs does not replace an earlier local verdict. -/
def scan (i : Nat) : List Job → List MixedShielded.Evidence → Report
  | [], [] => { result := .ok () }
  | j :: js, e :: es => (checkJob i j e).before fun _ => scan (i+1) js es
  | _, _ => mismatch

def inspect (p : Plan) (es : List MixedShielded.Evidence) : Report := scan 0 (jobs p) es

/-- A transport or collection failure carries no local invocations. An observer
is write-only and cannot supply an answer or skip the mandatory gate. -/
def collect [Monad n] (observe : List Observation → n Unit)
    (native : Economics.Candidate → Plan → n (Except Failure Answers))
    (c : Economics.Candidate) (plan : Plan) : n (Except Failure Answers) := do
  match ← native c plan with
  | .error e => return .error e
  | .ok a =>
    let report := inspect plan a.shielded
    observe report.observations
    return report.result.map (fun _ => a)

def withObserver [Monad n] (observe : List Observation → n Unit) (native : Backend n) : Backend n :=
  { native with collect := collect observe native.collect }

def withConcrete [Monad n] (native : Backend n) : Backend n := withObserver (fun _ => pure ()) native

end Zcash.Experimental.NU8.Acceptance.RedPallas
