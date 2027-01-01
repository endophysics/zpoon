module

public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Validator.Historical.Cause

@[expose] public section

namespace Zcash.Validator.Historical

open Zcash.Chain.Historical Zcash.Validation.Historical

abbrev Execution := Zcash.Runtime.Historical.ExecutionConfig
abbrev Input := Branch.Input
abbrev Limits := Selection.Limits

abbrev Delivery := Outcome.Delivery

structure Delivered where
  invocation : Nat
  operation : Option String
  generation : Nat
  committed : Bool
  progress : Nat
  delivery : Delivery

/-- The state is the installed immutable value, not a reconstruction from a
report. Incomplete delivery remains observable after a later command. -/
structure Observation where
  state : State
  rank : Nat
  generation : Nat
  revision : Nat
  last : Option Delivered
  incomplete : Option Delivered

structure Publication where
  committed : Bool
  refusal : Option Error
  progress : Nat
  installed : Observation
  delivery : Delivery

/-- Project legacy observation labels without discarding the decoder error
retained in the underlying selection transition. -/
def wireRefusal (error : Zcash.Block.Supported.Error) : Selection.Status :=
  match (blockWireError error).category with
  | .unsupported => .unsupported
  | .quota => .blocked
  | _ => .wrongContext

end Zcash.Validator.Historical
