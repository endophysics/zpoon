module

import Zcash.Chain.Historical.SaplingSelectedCircuit
meta import Zcash.Chain.Historical.SaplingSelectedCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Validation.Historical.SaplingCircuit

private def unwrap [Repr ε] (r : Except ε α) : IO α :=
  match r with
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

private def load (dir : System.FilePath) (k : SaplingCircuitKind) (stem : String) : IO (Artifact.Validated k) := do
  unwrap (Artifact.validate k (← IO.FS.readBinFile (dir / (stem ++ ".r1cs"))))

private def checked {k : SaplingCircuitKind} (m : Artifact.Validated k) (dir : System.FilePath) (name : String)
    (project : (R1CS.Var → Fr) → k.Inputs) : IO Unit := do
  let a ← unwrap (m.readAssignment (← IO.FS.readBinFile (dir / (name ++ ".assignment"))))
  unless m.checkInput (project a.get) a do throw (IO.userError (name ++ ": projection or row failure"))
  IO.println s!"{name}: all {m.system.rows.length} rows, {a.primary.size} primary slots, {a.aux.size} auxiliary wires"

/-- Run once per synthesis, not once per proof. These inputs are artificial
    circuit witnesses; a live transaction never supplies an assignment. -/
public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "supply the SDK capture directory")
  let out ← load root .output "output"
  let spend ← load root .spend "spend"
  let matrices : (k : SaplingCircuitKind) → Artifact.Validated k
    | .spend => spend
    | .output => out
  unless checkSystems matrices do throw (IO.userError "structural circuit comparison failed")
  IO.println "Both structural checks passed"
  checked out root "output-nominal" projectedOutput
  checked spend root "spend-nominal" projectedSpend
