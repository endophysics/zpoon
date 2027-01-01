module

public import Lean.Data.Json
public import Zcash.Validator.Historical.Cause

@[expose] public section

namespace Zcash.Runtime.Historical
open Lean Zcash.Validator Zcash.Chain.Historical

def indexField (name : String) (index : Option Nat) : List (String × Json) :=
  match index with
  | none => []
  | some i => [(name, toJson i)]

/-- Closed cause schema 1. Diagnostics are not inputs to this projection.
Absence of an index means the producer did not identify that occurrence. -/
def causeJson (category : Outcome.Category) (code : String) (tx item : Option Nat := none)
    (quota : Option Outcome.Quota := none) (pool : Option String := none) : Json :=
  let counts := match quota with
    | none => []
    | some q => indexField "requested" q.requested ++ indexField "available" q.available ++
        indexField "reached" q.reached
  let action := match pool with
    | none => []
    | some p => [("pool", Json.str p), ("revision", Json.str "postNu63")]
  .mkObj ([("category", .str category.code), ("code", .str code)] ++
    indexField "txIndex" tx ++ indexField "itemIndex" item ++ counts ++ action)

def historicalCause (failure : Branch.Failure) : Json :=
  let site := Validator.Historical.branchSite failure
  let e := Validator.Historical.branchError failure
  causeJson e.category e.code site.txIndex site.itemIndex (match e with | .quota q => some q | _ => none)

end Zcash.Runtime.Historical
