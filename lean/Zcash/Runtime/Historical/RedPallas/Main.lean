module

import all Zcash.Runtime.Historical.RedPallas.Session

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redpallas_history SHA_BATCH BLAKE_BATCH (--redpallas-history|--sinsemilla-history) [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let flags := rest.takeWhile (·.startsWith "--")
  unless flags.any (fun f => f == "--redpallas-history" || f == "--sinsemilla-history") do return ← usage
  Zcash.Runtime.Historical.LocalSignatures.run sha blake rest usage
