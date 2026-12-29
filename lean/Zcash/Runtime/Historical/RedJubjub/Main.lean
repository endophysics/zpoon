module

import all Zcash.Runtime.Historical.RedPallas.Session
import all Zcash.Runtime.Historical.RedJubjub.Gate
import Zcash.Validation.Historical.SaplingGroth16.Route
import Zcash.Validation.Historical.ScriptLocal

open Zcash.Runtime.Historical Zcash.Runtime.Historical.RedJubjub
open Zcash.Validation.Historical

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH [--local-redjubjub|--local-groth16] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--redpallas-history|--sinsemilla-history] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    IO.eprintln "  --local-groth16: verify original V5/V6 Sapling proofs and signatures locally; also require the native combined batch receipt"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let (flags, tail) := rest.span (·.startsWith "--")
  let signatures := flags.contains "--local-redjubjub"
  let proofs := flags.contains "--local-groth16"
  if signatures && proofs then return ← usage
  unless signatures || proofs || flags.contains "--local-pedersen" || flags.contains "--local-sprout" ||
      flags.contains "--local-recovery-keys" || flags.contains "--local-recovery" || flags.any ScriptLocal.isFlag do return ← usage
  let gate ← if proofs then do
    let load := fun kind => IO.ofExcept ((Zcash.Primitives.Groth16.selectedKey kind).mapError fun e =>
      s!"selected Sapling {role kind} verifying key: {reprStr e}")
    let spend ← load .spend
    let output ← load .output
    pure (some (authorizeGroth16 ⟨spend, output⟩))
  else pure (if signatures then some authorize else none)
  LocalSignatures.run sha blake ((flags.erase "--local-redjubjub").erase "--local-groth16" ++ tail) usage gate proofs
