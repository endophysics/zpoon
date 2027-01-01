module

public import Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader
public import Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

public section

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

open Zcash.Pools.Sapling.Circuit BellmanSetupOffline
open BellmanSetupPairing (Evaluator)
open Zcash.Validation.Historical.JoinSplitPlan (CertifiedCircuit)

private def run (mode : Mode) (eval : Evaluator) (abiControls : IO Unit)
    (load : SetupInputFiles → IO (Except CertifiedCircuit.LoadError CertifiedCircuit))
    (args : List String) : IO Unit := do
  let usage := s!"Sprout Groth16 setup {mode.description}\nNot a proof artifact.\n  --controls\n  INPUT_DIRECTORY\n  MATRIX PARAMS PHASE1_RADIX PHASE1_M1"
  let controls := abiControls *> pairingControls eval
  match args with
  | ["--help"] => IO.println usage
  | ["--controls"] =>
    controls
    basisControls eval
    observeControls mode "sprout-groth16"
  | _ =>
    let files : SetupInputFiles ← match args with
      | [input] =>
        let root : System.FilePath := ⟨input⟩
        pure ⟨root / "sprout.r1cs", root / "sprout-groth16.params", root / "phase1radix2m21", root / "phase1radix2m1"⟩
      | [matrix, params, radix, radixOne] => pure ⟨⟨matrix⟩, ⟨params⟩, ⟨radix⟩, ⟨radixOne⟩⟩
      | _ => throw (IO.userError usage)
    controls
    match ← load files with
    | .error err => throw (IO.userError s!"Sprout setup {mode.label} refused: {repr err}")
    | .ok _ =>
      observeAssociation mode "sprout-groth16" files
        ⟨matrixDigest, parameterDigest, radixDigest, radixOneDigest⟩ radixExponent

def runReference (args : List String) : IO Unit :=
  run .leanReference .lean (pure ()) CertifiedCircuit.loadReference args

/-- The runtime verdict of the Linux wrapped executable is an observation
under both its projective-pairing and its other wrapped primitive contracts. -/
def runAccelerated (eval : Evaluator) (abiControls : IO Unit) (args : List String) : IO Unit :=
  run .sproutFfi eval abiControls (fun files =>
    CertifiedCircuit.load files.matrix files.parameters files.phase1Radix files.phase1RadixOne eval) args

end Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline
