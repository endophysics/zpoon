module

public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Validation.Historical.LocalHeader

@[expose] public section

namespace Zcash.Validator.Historical

open Zcash.Chain.Historical Zcash.Validation.Historical

abbrev Execution := Zcash.Runtime.Historical.ExecutionConfig
abbrev Input := Branch.Input
abbrev Limits := Selection.Limits

inductive Error where
  | malformed (reason : String)
  | genesis (error : LocalHeader.Error)
  | unsupported (reason : String)
  | quota (reason : String)
  | rejected (status : Selection.Status)
  | operational (reason : String)
  | selection (status : Selection.Status)
  | stale | closed

inductive Delivery where
  | notRequested | complete | incomplete
  deriving Repr, DecidableEq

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

/-- Wire failures are scoped to reception; time deferral at validation is
neither a wire failure nor evidence of consensus invalidity. -/
def wireRefusal : Zcash.Block.Supported.Error → Selection.Status
  | .transaction _ (.unsupported _) => .unsupported
  | .resourceRefused => .blocked
  | _ => .wrongContext

def refusal (status : Selection.Status) (failure : Option Branch.Failure := none) : Error :=
  match failure with
  | some .resource => .quota "checker budget"
  | some (.localSapling _ (.signature _)) | some (.localSapling _ (.proof ..)) => .rejected .rejected
  | _ => match status with
    | .unsupported => .unsupported "deployment or transaction format"
    | .rejected | .unknownParent => .rejected status
    | .stale => .stale
    | .blocked => .operational "checker unavailable or incomplete evidence"
    | other => .selection other

end Zcash.Validator.Historical
