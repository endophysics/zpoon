module

import all Zcash.Pools.Sprout.Circuit.HistoricalSetupOffline
import all Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

open EthLib.Cryptography.Bls (G1 G2)
open Zcash.Pools.Sapling.Circuit.BellmanSetupPairing
open Zcash.Pools.Sapling.Circuit.BellmanSetupOffline
open Zcash.Validation.Historical.JoinSplitPlan (CertifiedCircuit)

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

private def checkABI : IO ByteArray := do
  -- Both pairings are one, but the deliberately false fallback cannot pass.
  unless nativePair G1.zero G2.generator G1.generator (G1.zero : G2) (fun _ => false) do
    throw (IO.userError "Sprout setup FFI link control did not reach the foreign pairing primitive")
  let sample : ByteArray := ⟨#[0, 1, 2, 128, 255]⟩
  unless abiControls (G1.generator.mulNat 2) (G1.mulNat G2.generator 2) sample do
    throw (IO.userError "Sprout setup FFI ABI controls failed")
  return sample

/-- The Linux wrapped executable reports under both its projective-pairing
and its other wrapped primitive contracts. -/
private def runAccelerated (args : List String) : IO Unit := do
  let help := usage .sproutFfi
  if args == ["--help"] then IO.println help else
    let job ← parseJob help args
    let sample ← checkABI
    checkJob (Cert := fun _ => CertifiedCircuit) evaluator
      (fun _ files => CertifiedCircuit.load files.matrix files.parameters files.phase1Radix files.phase1RadixOne evaluator)
      (subject .sproutFfi) job
    reportJob .sproutFfi job (some sample)

public def main := runAccelerated

end Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

public def main := Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.main
