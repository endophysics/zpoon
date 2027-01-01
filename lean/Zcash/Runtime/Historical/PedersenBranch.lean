import Zcash.Runtime.Historical.BranchProbe
import Zcash.Runtime.Historical.PedersenChecks
import Zcash.Validation.Historical.Ironwood.LocalDecision

open Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical

def main (args : List String) : IO UInt32 := do
  let .ok (frameBytes, positional) := inputFrameOptions args | return 2
  let sha :: blake :: native :: init :: mode :: options := positional | return 2
  let proofFlag := fun s => s == "--local-sapling" || Ironwood.ProofMode.isFlag s ||
    JoinSplitPlan.Groth16Mode.isFlag s || JoinSplitPlan.PhgrMode.isFlag s ||
      Zcash.Runtime.Historical.AuthorizationMode.stateFlag s
  let (flags, tail) := options.span fun s =>
    proofFlag s || ScriptLocal.isFlag s || ["--local-recovery-keys", "--local-recovery", "--local-sprout"].contains s
  unless flags.eraseDups.length == flags.length && !tail.any proofFlag do return 2
  let localSprout := flags.contains "--local-sprout"
  let some profile := ScriptLocal.select (flags.filter ScriptLocal.isFlag) | return 2
  let recovery ← match (flags.erase "--local-sprout").filter (fun s => !(proofFlag s || ScriptLocal.isFlag s)) with
    | [] => pure none
    | ["--local-recovery-keys"] => pure (some Zcash.Runtime.Historical.RecoveryMode.keys)
    | ["--local-recovery"] => pure (some Zcash.Runtime.Historical.RecoveryMode.complete)
    | _ => return 2
  if recovery.isSome && flags.contains "--local-coinbase-recovery" then return 2
  let proofFlags := flags.filter proofFlag
  runWith Ironwood.LocalDecision.check (fun _ => id)
    (some ConcretePedersen.checkProfile)
    ("--frame-bytes" :: toString frameBytes :: sha :: blake :: native :: init :: mode :: (proofFlags ++ tail))
    profile localSprout
    (afterState := withPedersenChecks recovery profile localSprout)
