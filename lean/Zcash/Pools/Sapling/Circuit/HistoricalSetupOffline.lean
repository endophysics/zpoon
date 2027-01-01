module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate
public import Zcash.Pools.Sapling.Circuit.BellmanSetupOffline
import all Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline

open BellmanSetupPairing (Evaluator)
open BellmanSetupOffline

private def loadWith (eval : Evaluator) (kind : SaplingCircuitKind) (files : SetupInputFiles) :
    IO (Except Error (FileCertificate kind)) :=
  certifyFiles kind files.matrix files.parameters files.phase1Radix files.phase1RadixOne eval

/-- Read the four named original inputs using the Lean pairing evaluator.
This IO result is not a ground theorem that the files exist or pass. -/
def loadReference (kind : SaplingCircuitKind) (files : SetupInputFiles) :
    IO (Except Error (FileCertificate kind)) :=
  loadWith .lean kind files

private def usage (mode : Mode) : String :=
  s!"Sapling setup {mode.description}\nNot a proof artifact.\n  --controls\n  spend|output MATRIX PARAMS PHASE1_RADIX PHASE1_M1"

private def parseJob (usage : String) : List String → IO (Job SaplingCircuitKind)
  | ["--controls"] => pure .controls
  | [role, matrix, params, radix, radixOne] => do
    let kind : SaplingCircuitKind ← match role with
      | "spend" => pure .spend
      | "output" => pure .output
      | _ => throw (IO.userError usage)
    return .association kind ⟨⟨matrix⟩, ⟨params⟩, ⟨radix⟩, ⟨radixOne⟩⟩
  | _ => throw (IO.userError usage)

private def roleName : SaplingCircuitKind → String
  | .spend => "spend"
  | .output => "output"

private def subject (mode : Mode) (kind : SaplingCircuitKind) : String :=
  s!"Sapling setup {mode.label} {roleName kind}"

private def reportJob (mode : Mode) (job : Job SaplingCircuitKind)
    (abiSample : Option ByteArray := none) : IO Unit :=
  match job with
  | .controls => observeControls mode "sapling" abiSample
  | .association kind files =>
    observeAssociation mode (roleName kind) files
      ⟨matrixDigest kind, parameterDigest kind, radixDigest kind, radixOneDigest⟩ (radixExponent kind)

def runReference (args : List String) : IO Unit := do
  let help := usage .leanReference
  if args == ["--help"] then IO.println help else
    let job ← parseJob help args
    checkJob .lean loadReference (subject .leanReference) job
    reportJob .leanReference job

end Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline
