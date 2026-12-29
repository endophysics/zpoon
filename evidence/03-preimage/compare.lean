import Zcash.Pools.Sapling.Circuit.WitnessFill

open Zcash.Pools.Sapling
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.WitnessFill

private def fail [Repr ε] (x : Except ε α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

private def verify (kind : SaplingCircuitKind) (artifact : Artifact.Validated kind)
    (label : String) (expected : Assignment) (actual : Assignment) : IO Unit := do
  unless actual.primary == expected.primary && actual.aux == expected.aux do
    let first := (actual.aux.zip expected.aux).findIdx? fun (a, b) => a != b
    throw (IO.userError s!"{label}: differing assignment; first auxiliary discrepancy: {first}")
  unless artifact.check actual do
    throw (IO.userError s!"{label}: reconstructed assignment violates the selected capture")
  IO.println s!"{label}: exact assignment ({actual.primary.size} primary, {actual.aux.size} auxiliary), all {artifact.system.rows.length} rows hold"

private def coords (a : Assignment) (i : Nat) : Point :=
  Coordinates.point (a.get (.primary i)).val (a.get (.primary (i+1))).val

private def inputOutput (a : Assignment) : OutputInputs :=
  ⟨coords a 1, ofField (a.get (.primary 5)), coords a 3⟩

private def inputSpend (a : Assignment) : SpendInputs :=
  ⟨ofField (a.get (.primary 5)), coords a 3,
    BitVec.ofNat 256 ((a.get (.primary 6)).val + 2^254 * (a.get (.primary 7)).val), coords a 1⟩

private def outputs (dir : System.FilePath) : IO Unit := do
  let sys ← fail (Artifact.validate .output (← IO.FS.readBinFile (dir / "output.r1cs")))
  for name in ["nominal", "zero", "max-high"] do
    let label := s!"output-{name}"
    let a ← fail (sys.readAssignment (← IO.FS.readBinFile (dir / (label ++ ".assignment"))))
    let b ← fail (WitnessFill.output sys (inputOutput a) (outputWitness a.get))
    verify .output sys label a b

private def spends (dir : System.FilePath) : IO Unit := do
  let sys ← fail (Artifact.validate .spend (← IO.FS.readBinFile (dir / "spend.r1cs")))
  for name in ["nominal", "zero-waiver", "max-high"] do
    let label := s!"spend-{name}"
    let a ← fail (sys.readAssignment (← IO.FS.readBinFile (dir / (label ++ ".assignment"))))
    let i := inputSpend a
    let w := spendWitness a.get
    let path := spendLayout.merkle.map (·.readCurrent a.get)
    let b ← fail (WitnessFill.spend sys i w path)
    verify .spend sys label a b
    if name == "zero-waiver" then
      let x := path[31].val + jubjubQ
      let changed := path.set 31 (Fin.ofNat (2^255) x)
      unless x < 2^255 && w.value == 0 do
        throw (IO.userError "zero-waiver vector no longer supports the noncanonical last representative test")
      let c ← fail (WitnessFill.spend sys i w changed)
      unless c.publicInputs == b.publicInputs && sys.check c &&
          ((spendLayout.merkle.map (·.readCurrent c.get))[31]).val == x do
        throw (IO.userError "noncanonical running-node representative was not preserved")
      IO.println "spend-zero-waiver noncanonical: replaced last running-node representative by x+q, preserved the public queue, all rows hold"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: compare.lean SDK_CAPTURE_DIRECTORY")
  outputs ⟨path⟩
  spends ⟨path⟩
