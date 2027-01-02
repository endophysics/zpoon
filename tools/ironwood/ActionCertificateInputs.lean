import Ironwood.Snark.Keygen.CertificateStructure
import Ironwood.Arithmetic.CommitLagrange
import Clean.Halo2.Compiler.PermutationRows

/-! Untrusted witness discovery. Run from `lean/` with
`lake --offline env lean --run ../tools/ironwood/ActionCertificateInputs.lean OUTPUT_DIR`.
`coefficients` supplies `generate_action_certificate.py`. `rows` supplies the fixed
and permutation generators, with `--constants OUTPUT_DIR/constants` and
`--copies OUTPUT_DIR/copies` respectively. `regions` supplies the placed writes for
`generate_region_writes.py`.
No result of this executable is assumed by any proof. -/

open Zcash.Snark.Fixture Zcash.Arithmetic Zcash.Snark.Keygen Zcash.Circuits.Action Halo2

private def writeRows (out : System.FilePath) (rows : List (List Nat)) : IO Unit :=
  IO.FS.writeFile out (String.intercalate "\n" <| rows.map fun row => String.intercalate " " (row.map toString))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output directory")
  let out : System.FilePath := path
  IO.FS.createDirAll out
  let cs := TopLevelCompilation.constraintSystem actionFormalCircuit
  let columns := Layout.permColsOf cs
  let constants := FloorPlanner.V1.constantAssignments actionOperations (cs.constants.map (·.index))
  IO.FS.writeFile (out / "constants") (String.intercalate "\n" <|
    constants.map fun (v,c,r) => s!"{v.val} {c} {r}")
  let regions := Layout.regionAssignments actionReducedRegionStarts (indexedRegions actionOperations 0).1
  IO.FS.writeFile (out / "regions") (String.intercalate "\n" <|
    regions.map fun (c,r,v) => s!"{c} {r} {v.val}")
  let copies := Layout.V1.copyList columns actionReducedRegionStarts actionOperations
    (Layout.constantCopyEntries cs actionOperations)
  let tags := columns.map fun c => match c with
    | .advice i => s!"advice {i}"
    | .fixed i => s!"fixed {i}"
    | .instance i => s!"instance {i}"
  IO.FS.writeFile (out / "copies") (String.intercalate "\n" <|
    tags ++ copies.map fun (a,b,c,d) => s!"{a} {b} {c} {d}")
  let rows := actionCircuit.fixedRows ++ Layout.permutationRows actionCircuit.domainExponent
    actionCircuit.constraintSystem actionCircuit.operations
  writeRows (out / "rows") (rows.map (List.map ZMod.val))
  let lagrange := (List.range' 1 9).map fun i => (lagrangeRow capturedURS.k i).map ZMod.val
  writeRows (out / "coefficients") (lagrange ++ rows.map (invDftScalars capturedURS.k))
