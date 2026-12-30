module

import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate

open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Pools.Sapling.Circuit

public def main (args : List String) : IO Unit := do
  let [role, matrix, params, radix, radixOne] := args
    | throw (IO.userError "supply spend|output, original matrix, parameters, phase1 radix, and phase1 m1")
  let kind : SaplingCircuitKind ← match role with
    | "spend" => pure .spend
    | "output" => pure .output
    | _ => throw (IO.userError "expected Sapling circuit role spend or output")
  match ← HistoricalSetup.certifyFiles kind matrix params radix radixOne with
  | .error _ => throw (IO.userError s!"selected {role} setup did not certify")
  | .ok checked =>
    let _association : HistoricalSetup.Association checked.key checked.artifact := checked.cert.association
    IO.println s!"certified role={role}"
