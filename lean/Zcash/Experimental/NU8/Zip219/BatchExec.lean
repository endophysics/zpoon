module

public import Zcash.Experimental.NU8.Zip219.BatchSpec
public import Zcash.Experimental.NU8.Zip219.RuleExec
public import Zcash.Experimental.NU8.Zip219.LegacyExec
public import Zcash.Experimental.NU8.Zip219.ModernExec
public import Zcash.Experimental.NU8.Zip219.BalanceExec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Encoding.Fields

def extractFacts (c : Cursor) : Except SourceError Facts :=
  match readLE 4 c with
  | .error _ => .error .malformed
  | .ok (w, _) =>
    if w = 0x80000005 then decode5 c
    else if w = 0x80000006 then decode6 c
    else if w = 0x80000007 then decode7 c
    else .error .unsupportedFormat

structure Row where
  ordinal : Nat
  source : Cursor
  outcome : Except SourceError (Facts × Decision)

def inspectOne (active : Bool) (c : Cursor) (i : Nat) : Row :=
  ⟨i, c, (extractFacts c).map fun f => (f, decidePolicy active f)⟩

def inspectAll (active : Bool) (cs : List Cursor) (start : Nat := 0) : List Row :=
  (cs.zipIdx start).map fun (c,i) => inspectOne active c i

def Row.accepted (row : Row) : Option Facts :=
  match row.outcome with
  | .ok (f, d) => if d.passes then some f else none
  | .error _ => none

structure Report where
  active : Bool
  rows : List Row
  amount : Option (Except AmountError (List Int))

def Report.accepted (report : Report) : Option (List Facts) := report.rows.mapM Row.accepted

/-- A manifest is a caller-supplied sequence of bounded original occurrences,
not a block framing claim. No installation, authorization or branch admission.
`amount = none` means the amount checker was not reached. -/
def run (p : Profile) (cut : CandidateContext) (start : Int) (cs : List Cursor) :
    Except ContextError Report :=
  match resolve p cut with
  | .error e => .error e
  | .ok active =>
    let rows := inspectAll active cs
    let amount := (rows.mapM Row.accepted).map (transition p.consensus start)
    .ok ⟨active, rows, amount⟩

end Zcash.Experimental.NU8.Zip219
