module

import Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

open EthLib.Cryptography.Bls (G1 G2)
open Zcash.Pools.Sapling.Circuit.BellmanSetupPairing
open Zcash.Validation.Historical.JoinSplitPlan (CertifiedCircuit)

-- Only the offline executable links this replacement. The definitional
-- evaluation is unchanged, and the native operation is one exact equation.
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
private def abiControls (_p : @& G1) (_q : @& G2) (_sample : @& ByteArray) : Bool := true

private def controls : IO Unit := do
  let p := G1.generator
  let q := G2.generator
  let p2 := p.mulNat 2
  let q2 := G1.mulNat q 2
  unless abiControls p2 q2 ⟨#[0, 1, 2, 128, 255]⟩ &&
      evaluator.run p2 q p q2 && evaluator.run p2 q p q2 &&
      !evaluator.run p2 q p q && evaluator.run G1.zero q p (G1.zero : G2) &&
      !evaluator.run G1.zero q p q do
    throw (IO.userError "offline setup native primitive controls failed")

private def produce (input : System.FilePath) : IO CertifiedCircuit := do
  match ← certifyFiles (input / "sprout.r1cs") (input / "sprout-groth16.params")
    (input / "phase1radix2m21") (input / "phase1radix2m1") evaluator with
  | .error err => throw (IO.userError s!"Sprout setup certificate refused: {repr err}")
  | .ok files =>
    IO.eprintln s!"sprout setup: file certificate returned; all {contributionCount} contribution mappings and updates checked"
    IO.eprintln "sprout setup: recognizing the same ordered JoinSplit artifact"
    match CertifiedCircuit.ofFileCertificate files with
    | .error err => throw (IO.userError s!"Sprout circuit recognition refused: {repr err}")
    | .ok result => return result

public def main (args : List String) : IO Unit := do
  match args with
  | ["--controls"] =>
    controls
    IO.println "offline Sprout setup native primitive controls passed"
  | [input] =>
    controls
    let circuit ← produce ⟨input⟩
    IO.println s!"certified Sprout Groth16: rows={circuit.artifact.system.rows.length} aux={circuit.artifact.system.auxCount} original_parameter_bytes={circuit.raw.size} contributions={contributionCount}"
  | _ => throw (IO.userError "usage: sprout_setup_certificate INPUT_DIRECTORY | --controls")

end Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

public def main := Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.main
