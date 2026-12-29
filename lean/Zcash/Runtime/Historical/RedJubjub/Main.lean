module

import all Zcash.Runtime.Historical.RedPallas.Session
import all Zcash.Runtime.Historical.RedJubjub.Gate
import Zcash.Validation.Historical.SaplingGroth16.Route
import Zcash.Validation.Historical.ScriptLocal

open Zcash.Runtime.Historical Zcash.Runtime.Historical.RedJubjub
open Zcash.Validation.Historical

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH [--local-sapling|--local-redjubjub|--local-groth16] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--redpallas-history|--sinsemilla-history] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    IO.eprintln "  --local-sapling: verify original V4/V5/V6 Sapling proofs and signatures locally; only residual native receipts are accepted"
    IO.eprintln "  --local-groth16: compare local V4/V5/V6 Sapling proof and signature verification with the required native combined batch receipt"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let (flags, tail) := rest.span (·.startsWith "--")
  let isAuthorization := fun flag : String => ["--local-sapling", "--local-redjubjub", "--local-groth16"].contains flag
  let choices := flags.filter isAuthorization
  unless choices.length ≤ 1 do return ← usage
  unless !choices.isEmpty || flags.contains "--local-pedersen" || flags.contains "--local-sprout" ||
      flags.contains "--local-recovery-keys" || flags.contains "--local-recovery" || flags.any ScriptLocal.isFlag do return ← usage
  let selected := flags.filter (fun flag => !isAuthorization flag) ++ tail
  match choices with
  | ["--local-sapling"] => LocalSignatures.run sha blake selected usage (localAuth := some (useLocal (← selectedKeys)))
  | ["--local-groth16"] => LocalSignatures.run sha blake selected usage (some (authorizeGroth16 (← selectedKeys))) true
  | ["--local-redjubjub"] => LocalSignatures.run sha blake selected usage (some authorize)
  | [] => LocalSignatures.run sha blake selected usage
  | _ => usage
