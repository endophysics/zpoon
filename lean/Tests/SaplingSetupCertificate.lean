module

import Zcash.Pools.Sapling.Circuit.HistoricalSetup
import Zcash.Pools.Sapling.Circuit.HistoricalSetupOffline
import Zcash.Pools.Sprout.Circuit.HistoricalSetupOffline
meta import Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Primitives.Groth16

-- A reference evaluator and an empty control action must not acquire an FFI label.
/-- error: Unknown identifier `Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline.runAccelerated` -/
#guard_msgs in
#check Zcash.Pools.Sapling.Circuit.HistoricalSetup.Offline.runAccelerated .lean (pure ()) ["--controls"]

/-- error: Unknown identifier `Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.runAccelerated` -/
#guard_msgs in
#check Zcash.Pools.Sprout.Circuit.HistoricalSetup.Offline.runAccelerated .lean (pure ()) ["--controls"]

/-- error: Unknown identifier `BellmanSetupOffline.observeControls` -/
#guard_msgs in
#check BellmanSetupOffline.observeControls

-- A client can combine newly checked public facts with the exact residual.
-- It cannot derive setup association from the checked public facts alone.
example {k : SaplingCircuitKind} {key : SelectedKey k} {artifact : Artifact.Validated k} {raw : ByteArray}
    (checked : HistoricalSetup.check key artifact raw = true) (residual : HistoricalSetup.Algebraic key artifact raw) :
    HistoricalSetup.Association key artifact :=
  (HistoricalSetup.check_iff.mp checked).associate residual

private def inspect (kind : SaplingCircuitKind) (matrixPath parameterPath : System.FilePath) : IO Unit := do
  let role := match kind with | .spend => "Spend" | .output => "Output"
  let .ok artifact := Artifact.validate kind (← IO.FS.readBinFile matrixPath)
    | throw (IO.userError s!"invalid {role} matrix")
  let .ok key := selectedKey kind | throw (IO.userError s!"invalid selected {role} key")
  let raw ← IO.FS.readBinFile parameterPath
  unless HistoricalSetup.check key artifact raw do throw (IO.userError s!"selected {role} admission failed")
  IO.println s!"Historical {role}: {artifact.system.rows.length} rows, {raw.size} parameter bytes; matrix and complete parameter digest, exact key prefix, H/L sizes, query headers, density rows and fixed key equations checked"
  -- Leave every query intact. This tests suffix binding, not algebraic consistency.
  let last := raw.size - 1
  let view := ParameterWire.layout (kind.arity + 1) (HistoricalSetup.counts kind)
  unless view.bG2.stop ≤ last do throw (IO.userError "negative did not stay outside parameter core")
  let changed := raw.set! last (raw[last]! ^^^ 1)
  if HistoricalSetup.check key artifact changed then throw (IO.userError "changed suffix admitted")
  IO.println "Last suffix byte changed, with the entire parameter core intact: selected digest rejected"

public def main : List String → IO Unit
  | ["spend", matrix, params] => inspect .spend matrix params
  | ["output", matrix, params] => inspect .output matrix params
  | _ => throw (IO.userError "usage: sapling_setup_admission (spend|output) MATRIX PARAMETERS")

#print axioms HistoricalSetup.check_iff
#print axioms HistoricalSetup.PublicCertificate.satisfied_iff_dvd
#print axioms BellmanParameters.KeyMatches.icCombination_commitment
