module

public import Zcash.Experimental.NU8.Acceptance.Ready
public import Zcash.Header.EquihashProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolEquihash

open Zcash.Encoding.Fields
open Zcash.Primitives.Equihash (Profile WorkBound)
open Zcash.Primitives.Equihash.Counted (zero profile)
open Zcash.Header

/-- The exchange accepts exactly one complete original header, not a block prefix. -/
def cursor (r : Header.Request) : Cursor := ⟨r.raw, 0, r.raw.size⟩

/-- This is the wire relation and the independently modeled variable-output
BLAKE reconstruction, not a predicate about the adapter's success. -/
def Valid (r : Header.Request) : Prop :=
  ∃ (p : Profile) (v : Wire.View) (next : Cursor),
    Profile.select r.n r.k = some p ∧ next.position = r.raw.size ∧
    Equihash.Source p (cursor r) v next

structure Evaluation where
  profile : Option Profile
  result : Except Equihash.Refusal Bool
  work : WorkBound

/-- No width or position arithmetic depends on unselected parameters. After
exact framing, the existing measured verifier counts only reached work. -/
def evaluate (r : Header.Request) (budget : Option Nat := none) : Evaluation :=
  match Profile.select r.n r.k with
  | none => ⟨none, .error (.verifier .unsupportedProfile), zero⟩
  | some p =>
    let fuel := budget.getD p.count
    if fuel < p.count then ⟨some p, .error (.verifier .budget), zero⟩
    else match Wire.decodeExact (cursor r) with
      | .error e => ⟨some p, .error (.framing e), zero⟩
      | .ok view =>
        let measured := profile p fuel (Equihash.fixedBytes view) (Equihash.solutionBytes view)
        ⟨some p, measured.1.mapError .verifier, measured.2⟩

/-- The typed raw endpoint retains the distinction between unsupported, budget,
framing, and a negative solution. Unsupported deployment is stopped earlier by
`Header.prepare` in acceptance; the adapter cannot consider it a solution verdict. -/
def Evaluation.reply (r : Header.Request) (e : Evaluation) : Header.Reply :=
  match e.result with
  | .ok valid => .result r valid
  | .error (.verifier .unsupportedProfile) => .operational "Equihash unsupported profile"
  | .error (.verifier .budget) => .operational "Equihash leaf budget"
  | .error (.verifier .fixedHeaderLength) | .error (.framing _) => .unavailable "Equihash framing"

abbrev Observer (m : Type → Type) := Header.Request → Evaluation → m Unit

/-- Observation cannot supply an answer or change the immutable owner. -/
def exchange [Monad m] (observe : Observer m) (r : Header.Request) (budget : Option Nat := none) :
    m Header.Reply := do
  let e := evaluate r budget
  observe r e
  pure (e.reply r)

/-- A comparison never supplies the validity bit. Any refusal or discrepancy,
including a native negative against local success, withholds publication. -/
def reconcile (r : Header.Request) (localResult : Bool) : Header.Reply → Header.Reply
  | .result owner valid =>
    if owner ≠ r then .unavailable "Equihash comparison association"
    else if valid ≠ localResult then .unavailable "Equihash comparison disagreement"
    else .result r localResult
  | .unavailable e => .unavailable e
  | .operational e => .operational e

def compare [Monad m] (observe : Observer m) (native : Header.Request → m Header.Reply)
    (r : Header.Request) : m Header.Reply := do
  let e := evaluate r
  observe r e
  match e.result with
  | .error _ => pure (e.reply r)
  | .ok valid => pure (reconcile r valid (← native r))

def withLocalHeader [Monad m] (b : Backend m) (observe : Observer m) : Backend m :=
  {b with header := fun r => exchange observe r}

end Zcash.Experimental.NU8.Acceptance.ProtocolEquihash
