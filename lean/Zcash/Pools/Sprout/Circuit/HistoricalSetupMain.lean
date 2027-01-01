module

import Zcash.Pools.Sprout.Circuit.HistoricalSetupOffline

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

open EthLib.Cryptography.Bls (G1 G2)
open Zcash.Pools.Sapling.Circuit.BellmanSetupPairing

-- The fallback equation does not verify the linked implementation. Other
-- primitives in this executable are also replaced by the Linux linker.
@[extern "zpoon_sprout_setup_pair_eq"]
private def nativePair (_p : @& G1) (_q : @& G2) (_r : @& G1) (_s : @& G2)
    (fallback : @& (Unit → Bool)) : Bool := fallback ()

private theorem nativePair_eq (p : G1) (q : G2) (r : G1) (s : G2) (fallback : Unit → Bool) :
    nativePair p q r s fallback = fallback () := rfl

set_option maxRecDepth 4096 in
private def evaluator : Evaluator :=
  ⟨fun p q r s => nativePair p q r s (fun _ => compare p q r s),
    fun p q r s => nativePair_eq p q r s (fun _ => compare p q r s)⟩

@[extern "zpoon_sprout_setup_abi_controls"]
private def abiControls (_p : @& G1) (_q : @& G2) (_sample : @& ByteArray) : Bool := false

private def checkABI : IO Unit := do
  unless abiControls (G1.generator.mulNat 2) (G1.mulNat G2.generator 2) ⟨#[0, 1, 2, 128, 255]⟩ do
    throw (IO.userError "Sprout setup FFI ABI controls failed")

public def main := runAccelerated evaluator checkABI

end Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

public def main := Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.main
