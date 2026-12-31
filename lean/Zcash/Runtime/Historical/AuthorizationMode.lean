module

public import Zcash.Validation.Historical.ActionMode
public import Zcash.Validation.Historical.LocalStateMode
public import Zcash.Validation.Historical.JoinSplitPlan.Groth16Mode

@[expose] public section

namespace Zcash.Runtime.Historical

open Zcash.Validation.Historical

/-- The two comparison strategies retain the native Sapling verdict. -/
inductive SaplingMode where
  | native | compareSignatures | compareProofs | fullLocal
  deriving DecidableEq, BEq

/-- Independent choices for one attempt. Deployment coverage is decided from
    the prepared scope, never from a CLI flag or the transaction version. -/
structure AuthorizationMode where
  action : Ironwood.ProofMode
  sapling : SaplingMode
  state : LocalState.Mode := {}
  sproutGroth16 : JoinSplitPlan.Groth16Mode := .native
  deriving DecidableEq, BEq

namespace AuthorizationMode

def stateFlag (flag : String) : Bool :=
  flag == "--local-state-trees" || flag == "--local-coinbase-recovery"

def isFlag (flag : String) : Bool :=
  stateFlag flag || Ironwood.ProofMode.isFlag flag || JoinSplitPlan.Groth16Mode.isFlag flag ||
    ["--local-sapling", "--local-groth16", "--local-redjubjub"].contains flag

/-- Select before acquiring keys or opening providers. Unknown, repeated or
    competing selectors do not designate a fallback mode. -/
def select (flags : List String) : Option AuthorizationMode := do
  let (operations, flags) := flags.partition stateFlag
  guard (operations.eraseDups.length == operations.length)
  let state : LocalState.Mode := ⟨operations.contains "--local-state-trees",
    operations.contains "--local-coinbase-recovery"⟩
  let (sprout, flags) := flags.partition JoinSplitPlan.Groth16Mode.isFlag
  let sproutGroth16 ← JoinSplitPlan.Groth16Mode.select sprout
  let (actions, sapling) := flags.partition Ironwood.ProofMode.isFlag
  let action ← Ironwood.ProofMode.select actions
  let strategy ← match sapling with
    | [] => some SaplingMode.native
    | ["--local-sapling"] => some .fullLocal
    | ["--local-groth16"] => some .compareProofs
    | ["--local-redjubjub"] => some .compareSignatures
    | _ => none
  return ⟨action, strategy, state, sproutGroth16⟩

/-- Retained replay does not collect the Sapling comparison transcript. -/
def retained (flags : List String) : Option AuthorizationMode := do
  let mode ← select flags
  guard (mode.sapling == .native || mode.sapling == .fullLocal)
  return mode

end AuthorizationMode
end Zcash.Runtime.Historical
