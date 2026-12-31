module

import all Zcash.Runtime.Historical.RedPallas.Session

public def main (args : List String) : IO UInt32 := do
  let usage := do
    IO.eprintln "usage: redpallas_history SHA_BATCH BLAKE_BATCH (--redpallas-history|--sinsemilla-history) [--local-state-trees] [--local-coinbase-recovery] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    IO.eprintln "  --local-state-trees and --local-coinbase-recovery remove the selected native jobs; --local-recovery compares supplied replies"
    IO.eprintln "  --local-sprout-groth16 removes native V4 Sprout proof jobs; --compare-sprout-groth16 requires both results"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let some plan := Zcash.Runtime.Historical.LocalSignatures.selectHistory rest | return ← usage
  unless plan.comparePallas && plan.authorization.action == .native && plan.authorization.sapling == .native do
    return ← usage
  Zcash.Runtime.Historical.LocalSignatures.run sha blake plan
