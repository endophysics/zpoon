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
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH [--local-sapling|--local-redjubjub|--local-groth16] [--local-ironwood|--local-action-authorization|--compare-ironwood] [--local-state-trees] [--local-coinbase-recovery] [--local-pedersen] [--local-sprout] [--local-recovery-keys|--local-recovery] [--redpallas-history|--sinsemilla-history] [--concrete-sha-history|--concrete-blake-history] [--local-script-hashes|--local-ecdsa|--local-script] INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]"
    IO.eprintln "       redjubjub_history SHA_BATCH BLAKE_BATCH --local-validator GENESIS.raw INITIALIZE --note-tree NATIVE [--local-joinsplit-signature modern|legacy]"
    IO.eprintln "  --local-state-trees and --local-coinbase-recovery remove the selected native jobs; --local-recovery compares supplied replies"
    IO.eprintln "  --local-sprout-groth16 removes native V4 Sprout proof jobs; --compare-sprout-groth16 requires both results"
    IO.eprintln "  --local-sapling: verify original V4/V5/V6 Sapling proofs and signatures locally; only residual native receipts are accepted"
    IO.eprintln "  --local-groth16: compare local V4/V5/V6 Sapling proof and signature verification with the required native combined batch receipt"
    IO.eprintln "  --local-ironwood: verify post-NU6.3 Orchard and Ironwood proofs locally; require native SpendAuth and Binding receipts"
    IO.eprintln "  --local-action-authorization: verify covered proofs, SpendAuth and Binding locally; incompatible with --redpallas-history"
    IO.eprintln "  --compare-ironwood: require native combined Action verification and the local post-NU6.3 proof check"
    pure (2 : UInt32)
  let sha :: blake :: rest := args | return ← usage
  let selected := if rest.head? == some "--local-validator" then
    LocalSignatures.selectCoveredHistory rest else LocalSignatures.selectHistory rest
  let some plan := selected | return ← usage
  let auth := plan.authorization
  unless auth.action != .native || auth.sapling != .native || auth.sproutGroth16 != .native ||
      plan.localSaplingTree || plan.sprout ||
      plan.recovery.isSome || plan.profile.enabled || auth.state.enabled do return ← usage
  let (keys, redJubjub) ← match auth.sapling with
    | .native => pure (none, none)
    | .compareSignatures => pure (none, some authorize)
    | .compareProofs => pure (none, some (authorizeGroth16 (← selectedKeys)))
    | .fullLocal => pure (some (← selectedKeys), none)
  let localAuth := if auth.action != .native || keys.isSome then some (useLocal check auth.action keys) else none
  LocalSignatures.run sha blake plan redJubjub localAuth

end Zcash.Runtime.Historical.RedJubjub
