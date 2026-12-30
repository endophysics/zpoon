module

import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate

open EthLib.Cryptography.Bls (G1 G2)
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Pools.Sapling.Circuit

-- Only this opt-in executable substitutes the concrete accelerator. The
-- kernel rule for `evalNative` remains the exact Lean pairing comparison.
@[extern "zpoon_setup_pair_eq"]
private def evalNative (_packed : @& ByteArray) (fallback : @& (Unit → Bool)) : Bool := fallback ()

private theorem evalNative_eq (packed : ByteArray) (fallback : Unit → Bool) :
    evalNative packed fallback = fallback () := rfl

private def evaluator : BellmanSetupPairing.Evaluator :=
  ⟨fun p q r s => evalNative (BellmanSetupPairing.pack p q r s)
      (fun _ => BellmanSetupPairing.compare p q r s),
    fun p q r s => evalNative_eq (BellmanSetupPairing.pack p q r s)
      (fun _ => BellmanSetupPairing.compare p q r s)⟩

private def pairingControls : IO Unit := do
  let p := G1.generator
  let q := G2.generator
  let p2 := p.mulNat 2
  let q2 := G1.mulNat q 2
  unless evaluator.run p2 q p q2 && !evaluator.run p2 q p q do
    throw (IO.userError "native pairing accelerator failed the linked pairing controls")

public def main (args : List String) : IO Unit := do
  let [role, matrix, params, radix, radixOne] := args
    | throw (IO.userError "supply spend|output, original matrix, parameters, phase1 radix, and phase1 m1")
  let kind : SaplingCircuitKind ← match role with
    | "spend" => pure .spend
    | "output" => pure .output
    | _ => throw (IO.userError "expected Sapling circuit role spend or output")
  pairingControls
  match ← HistoricalSetup.certifyFiles kind matrix params radix radixOne (eval := evaluator) with
  | .error _ => throw (IO.userError s!"selected {role} setup did not certify")
  | .ok checked =>
    let _association : HistoricalSetup.Association checked.key checked.artifact := checked.cert.association
    IO.println s!"certified role={role}"
