module

public import Zcash.Validation.Historical.JoinSplitPlan.Groth16Mode

@[expose] public section

namespace Zcash.Validation.Historical.JoinSplitPlan

open Zcash.Primitives.Historical (Job)

/-- The same three ownership choices apply independently to the two proof
kinds. Their flags, inventories and selected keys are distinct. -/
abbrev PhgrMode := Groth16Mode

namespace PhgrMode

abbrev name := Groth16Mode.name

def isFlag (flag : String) : Bool :=
  flag == "--local-sprout-phgr" || flag == "--compare-sprout-phgr"

def select : List String → Option PhgrMode
  | [] => some .native
  | ["--local-sprout-phgr"] => some .standalone
  | ["--compare-sprout-phgr"] => some .compare
  | _ => none

def external (mode : PhgrMode) (job : Job) : Bool := mode != .standalone || job.kind != .phgr

def wireJobs (mode : PhgrMode) (jobs : List Job) : List Job :=
  if mode = .standalone then jobs.filter (external mode) else jobs

end PhgrMode
end Zcash.Validation.Historical.JoinSplitPlan
