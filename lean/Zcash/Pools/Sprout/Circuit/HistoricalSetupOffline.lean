module

public import Zcash.Validation.Historical.JoinSplitPlan.CertifiedCircuitLoader
public import Zcash.Pools.Sapling.Circuit.BellmanSetupOffline
import all Zcash.Pools.Sapling.Circuit.BellmanSetupOffline

public section

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline

open Zcash.Pools.Sapling.Circuit BellmanSetupOffline
open Zcash.Validation.Historical.JoinSplitPlan (CertifiedCircuit)

private def usage (mode : Mode) : String :=
  s!"Sprout Groth16 setup {mode.description}\nNot a proof artifact.\n  --controls\n  INPUT_DIRECTORY\n  MATRIX PARAMS PHASE1_RADIX PHASE1_M1"

private def parseJob (usage : String) : List String → IO (Job Unit)
  | ["--controls"] => pure .controls
  | [input] =>
    let root : System.FilePath := ⟨input⟩
    pure <| .association () ⟨root / "sprout.r1cs", root / "sprout-groth16.params",
      root / "phase1radix2m21", root / "phase1radix2m1"⟩
  | [matrix, params, radix, radixOne] => pure <| .association () ⟨⟨matrix⟩, ⟨params⟩, ⟨radix⟩, ⟨radixOne⟩⟩
  | _ => throw (IO.userError usage)

private def subject (mode : Mode) (_ : Unit) : String :=
  s!"Sprout setup {mode.label}"

private def reportJob (mode : Mode) (job : Job Unit) (abiSample : Option ByteArray := none) : IO Unit :=
  match job with
  | .controls => observeControls mode "sprout-groth16" abiSample
  | .association () files =>
    observeAssociation mode "sprout-groth16" files
      ⟨matrixDigest, parameterDigest, radixDigest, radixOneDigest⟩ radixExponent

def runReference (args : List String) : IO Unit := do
  let help := usage .leanReference
  if args == ["--help"] then IO.println help else
    let job ← parseJob help args
    checkJob (Cert := fun _ => CertifiedCircuit) .lean
      (fun _ => CertifiedCircuit.loadReference) (subject .leanReference) job
    reportJob .leanReference job

end Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline
