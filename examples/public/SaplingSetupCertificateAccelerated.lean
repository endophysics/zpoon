module

import all Zcash.Pools.Sapling.Circuit.HistoricalSetupOffline
import all Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

open Zcash.Pools.Sapling.Circuit BellmanSetupOffline HistoricalSetup.Offline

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
private def checkLinked : IO ByteArray := do
  let sample := ByteArray.empty
  if evalNative sample (fun _ => true) then
    throw (IO.userError "Sapling setup FFI link control did not reach the foreign pairing primitive")
  return sample

private def runAccelerated (args : List String) : IO Unit := do
  let help := usage .saplingFfi
  if args == ["--help"] then IO.println help else
    let job ← parseJob help args
    let sample ← checkLinked
    checkJob evaluator (loadWith evaluator) (subject .saplingFfi) job
    reportJob .saplingFfi job (some sample)

public def main := runAccelerated
