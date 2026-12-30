module

public import Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Runtime.Historical.RedPallas.Session
import all Zcash.Runtime.Historical.RedJubjub.Gate
import Zcash.Validation.Historical.SaplingGroth16.Route
import Zcash.Validation.Historical.ScriptLocal

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical

public def run (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH [--local-sapling|--local-redjubjub|--local-groth16] [--local-ironwood|--compare-ironwood] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--redpallas-history|--sinsemilla-history] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    IO.eprintln "  --local-sapling: verify original V4/V5/V6 Sapling proofs and signatures locally; only residual native receipts are accepted"
    IO.eprintln "  --local-groth16: compare local V4/V5/V6 Sapling proof and signature verification with the required native combined batch receipt"
    IO.eprintln "  --local-ironwood: verify post-NU6.3 Orchard and Ironwood proofs locally; require native SpendAuth and Binding receipts"
    IO.eprintln "  --compare-ironwood: require native combined Action verification and the local post-NU6.3 proof check"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let (flags, tail) := rest.span (·.startsWith "--")
  let isSaplingMode := fun flag : String => ["--local-sapling", "--local-redjubjub", "--local-groth16"].contains flag
  let choices := flags.filter isSaplingMode
  unless choices.length ≤ 1 do return ← usage
  let some proofMode := Ironwood.ProofMode.select (flags.filter Ironwood.ProofMode.isFlag) | return ← usage
  let actionProofs := match proofMode with | .native => false | _ => true
  unless actionProofs || !choices.isEmpty || flags.contains "--local-pedersen" || flags.contains "--local-sprout" ||
      flags.contains "--local-recovery-keys" || flags.contains "--local-recovery" || flags.any ScriptLocal.isFlag do return ← usage
  let selected := flags.filter (fun flag => !(isSaplingMode flag || Ironwood.ProofMode.isFlag flag)) ++ tail
  let keys ← if choices == ["--local-sapling"] then some <$> selectedKeys else pure none
  let compareSapling := choices == ["--local-groth16"]
  let redJubjub ← if compareSapling then (fun keys => some (authorizeGroth16 keys)) <$> selectedKeys
    else pure (if choices == ["--local-redjubjub"] then some authorize else none)
  let localAuth := if actionProofs || keys.isSome then some (useLocal check proofMode keys) else none
  LocalSignatures.run sha blake selected usage redJubjub compareSapling localAuth

end Zcash.Runtime.Historical.RedJubjub
