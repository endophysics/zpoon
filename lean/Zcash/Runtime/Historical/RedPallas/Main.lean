module

import all Zcash.Runtime.Historical.RedPallas.Session

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redpallas_history SHA_BATCH BLAKE_BATCH (--redpallas-history|--sinsemilla-history) INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW]"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  Zcash.Runtime.Historical.LocalSignatures.run sha blake rest usage
