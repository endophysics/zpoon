module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate
public import Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline

open BellmanSetupPairing (Evaluator)
open BellmanSetupOffline

/-- Read the four named original inputs using the Lean pairing evaluator.
This IO result is not a ground theorem that the files exist or pass. -/
def loadReference (kind : SaplingCircuitKind) (files : SetupInputFiles) :
    IO (Except Error (FileCertificate kind)) :=
  certifyFiles kind files.matrix files.parameters files.phase1Radix files.phase1RadixOne .lean

private def run (mode : Mode) (eval : Evaluator) (linkControl : IO Unit)
    (load : (kind : SaplingCircuitKind) → SetupInputFiles → IO (Except Error (FileCertificate kind)))
    (args : List String) : IO Unit := do
  let usage := s!"Sapling setup {mode.description}\nNot a proof artifact.\n  --controls\n  spend|output MATRIX PARAMS PHASE1_RADIX PHASE1_M1"
  let controls := linkControl *> pairingControls eval
  match args with
  | ["--help"] => IO.println usage
  | ["--controls"] =>
    controls
    basisControls eval
    observeControls mode "sapling"
  | [role, matrix, params, radix, radixOne] =>
    let kind : SaplingCircuitKind ← match role with
      | "spend" => pure .spend
      | "output" => pure .output
      | _ => throw (IO.userError usage)
    let files : SetupInputFiles := ⟨⟨matrix⟩, ⟨params⟩, ⟨radix⟩, ⟨radixOne⟩⟩
    controls
    match ← load kind files with
    | .error err => throw (IO.userError s!"Sapling setup {mode.label} {role} refused: {repr err}")
    | .ok _ =>
      observeAssociation mode role files
        ⟨matrixDigest kind, parameterDigest kind, radixDigest kind, radixOneDigest⟩ (radixExponent kind)
  | _ => throw (IO.userError usage)

def runReference (args : List String) : IO Unit :=
  run .leanReference .lean (pure ()) loadReference args

/-- Only the opt-in paired native executable supplies a foreign evaluator.
The runtime verdict is reported under the packed-pairing implementation contract. -/
def runAccelerated (eval : Evaluator) (linkControl : IO Unit) (args : List String) : IO Unit :=
  run .saplingFfi eval linkControl (fun kind files =>
    certifyFiles kind files.matrix files.parameters files.phase1Radix files.phase1RadixOne eval) args

end Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline
