module

import Zcash.Pools.Sapling.Circuit.HistoricalSetup
meta import Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Primitives.Groth16

-- A client can combine newly checked public facts with the exact residual.
-- It cannot derive setup association from the checked public facts alone.
example {k : SaplingCircuitKind} {key : SelectedKey k} {artifact : Artifact.Validated k} {raw : ByteArray}
    (checked : HistoricalSetup.check key artifact raw = true) (residual : HistoricalSetup.Algebraic key artifact raw) :
    HistoricalSetup.Association key artifact :=
  (HistoricalSetup.check_iff.mp checked).associate residual

public def main (args : List String) : IO Unit := do
  let [matrixPath, parameterPath] := args
    | throw (IO.userError "supply the Output matrix and original Output parameter paths")
  let .ok artifact := Artifact.validate .output (← IO.FS.readBinFile matrixPath)
    | throw (IO.userError "invalid Output matrix")
  let .ok key := selectedKey .output | throw (IO.userError "invalid selected Output key")
  let raw ← IO.FS.readBinFile parameterPath
  unless HistoricalSetup.check key artifact raw do throw (IO.userError "selected Output admission failed")
  IO.println "Historical Output: matrix and complete parameter digest, exact key prefix, H/L sizes, query headers, density rows and fixed key equations checked"
  let last := raw.size - 1
  let changed := raw.set! last (raw[last]! ^^^ 1)
  -- The change leaves the complete parameter core intact. This negative
  -- qualifies digest binding of the suffix, not any algebraic check.
  let view := ParameterWire.layout 6 (HistoricalSetup.counts .output)
  unless view.bG2.stop ≤ last do throw (IO.userError "negative did not stay outside parameter core")
  if HistoricalSetup.check key artifact changed then throw (IO.userError "changed suffix admitted")
  IO.println "Last suffix byte changed, with the entire parameter core intact: selected digest rejected"

#print axioms HistoricalSetup.check_iff
#print axioms HistoricalSetup.PublicCertificate.satisfied_iff_dvd
#print axioms BellmanParameters.KeyMatches.icCombination_commitment
