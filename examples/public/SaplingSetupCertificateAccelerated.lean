module

import Zcash.Pools.Sapling.Circuit.HistoricalSetupOffline

open Zcash.Pools.Sapling.Circuit

-- The fallback is the logical equation, not a proof about the linked C/Rust
-- implementation. This entry point only emits an observation under its contract.
@[extern "zpoon_setup_pair_eq"]
private def evalNative (_packed : @& ByteArray) (fallback : @& (Unit → Bool)) : Bool := fallback ()

private theorem evalNative_eq (packed : ByteArray) (fallback : Unit → Bool) :
    evalNative packed fallback = fallback () := rfl

private def evaluator : BellmanSetupPairing.Evaluator :=
  ⟨fun p q r s => evalNative (BellmanSetupPairing.pack p q r s)
      (fun _ => BellmanSetupPairing.compare p q r s),
    fun p q r s => evalNative_eq (BellmanSetupPairing.pack p q r s)
      (fun _ => BellmanSetupPairing.compare p q r s)⟩

-- The foreign primitive rejects a zero-length packet, but the Lean fallback
-- deliberately returns true here. Do not report FFI success via the fallback.
private def checkLinked : IO Unit := do
  if evalNative .empty (fun _ => true) then
    throw (IO.userError "Sapling setup FFI link control did not reach the foreign pairing primitive")

public def main := HistoricalSetup.Offline.runAccelerated evaluator checkLinked
