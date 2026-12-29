module

import Zcash.Pools.Sapling.Circuit.PathRows
import Zcash.Pools.Sapling.Circuit.WitnessFamily
public import Zcash.Pools.Sapling.Statement.Spec
meta import Zcash.Pools.Sapling.Circuit.PathRows
meta import Zcash.Pools.Sapling.Circuit.WitnessFamily

open Zcash.Pools.Sapling
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.WitnessFamily

-- Compare all semantic fields, including Spend's sibling and running-node words.
deriving instance DecidableEq for MerklePath, SpendWitness, OutputWitness

private instance (kind : SaplingCircuitKind) : DecidableEq (Data kind) :=
  match kind with
  | .spend => inferInstanceAs (DecidableEq (SpendWitness × WitnessFill.Currents))
  | .output => inferInstanceAs (DecidableEq OutputWitness)

private instance {kind : SaplingCircuitKind} (b v k : Data kind) :
    Decidable (Compatible (kind := kind) b v k) := by
  cases kind with
  | output => unfold Compatible; infer_instance
  | spend =>
    cases b; cases v; cases k
    unfold Compatible
    infer_instance

private def unwrap [Repr ε] (r : Except ε α) : IO α :=
  match r with
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

private abbrev ReadBasis {kind : SaplingCircuitKind} (a : Artifact.Validated kind) :=
  { b : Basis a // readData kind b.assignment.get = b.data }

private def basis {kind : SaplingCircuitKind} (a : Artifact.Validated kind) (label : String)
    (i : kind.Inputs) (w : Data kind) : IO (ReadBasis a) := do
  let some b := Basis.create a i w |
    throw (IO.userError s!"{label}: generated basis does not satisfy the captured system")
  if h : readData kind b.assignment.get = b.data then
    return ⟨b, h⟩
  else
    throw (IO.userError s!"{label}: exact semantic readback differs from the basis opening")

private def sameCapture {kind : SaplingCircuitKind} {a : Artifact.Validated kind}
    (label : String) (base : ReadBasis a) (seed : Assignment) : IO Unit := do
  unless base.val.assignment.primary == seed.primary && base.val.assignment.aux == seed.aux do
    throw (IO.userError s!"{label}: generated base does not match the capture")

/-- The runtime checks concern only the three fixed bases. The returned proof
    of the fresh opening is supplied by the public catalogue theorem. -/
private def certify {kind : SaplingCircuitKind} {a : Artifact.Validated kind} (label : String)
    (base value key : ReadBasis a) : IO { cat : Catalogue a 1 1 //
      ∃ fresh : Assignment, fresh.publicInputs = kind.primary (cat.input 0 0) ∧
        readData kind fresh.get = cat.data 0 0 ∧ Satisfied a.system fresh } := do
  if ports : Compatible (kind := kind) base.val.data value.val.data key.val.data then
    if factors : checkFactor a base.val value.val key.val = true then
      let cat : Catalogue a 1 1 :=
        ⟨base.val, fun _ => value.val, fun _ => key.val, fun _ _ => ports, fun _ _ => factors⟩
      return ⟨cat, cat.complete base.property (fun _ => value.property) (fun _ => key.property)
        (cat.input 0 0) (cat.data 0 0) ⟨0, 0, rfl, rfl⟩⟩
    else
      throw (IO.userError s!"{label}: catalogue row factor certificate failed")
  else
    throw (IO.userError s!"{label}: catalogue semantic ports disagree")

private def requireFresh {kind : SaplingCircuitKind} {a : Artifact.Validated kind}
    (label : String) (cat : Catalogue a 1 1) (fresh : Assignment) : IO Unit := do
  unless fresh.primary != cat.base.assignment.primary &&
      fresh.primary != (cat.value 0).assignment.primary &&
      fresh.primary != (cat.key 0).assignment.primary do
    throw (IO.userError s!"{label}: combined opening reuses a basis public row")

private def output (dir : System.FilePath) : IO Unit := do
  let a ← unwrap (Artifact.validate .output (← IO.FS.readBinFile (dir / "output.r1cs")))
  let seed ← unwrap (a.readAssignment (← IO.FS.readBinFile (dir / "output-nominal.assignment")))
  let i := projectedOutput seed.get
  let w := outputWitness seed.get
  let rv : ScalarBits := Fin.ofNat _ (w.valueRandomness.val + 7)
  let es : ScalarBits := Fin.ofNat _ (w.ephemeralSecret.val + 11)
  let base ← basis a "Output base" i w
  sameCapture "Output" base seed
  let value ← basis a "Output value axis" { i with cv := group.valueCommit w.value rv }
    { w with valueRandomness := rv }
  let key ← basis a "Output key axis" { i with ephemeralKey := group.scale es.val w.diversifiedBase }
    { w with ephemeralSecret := es }
  let certified ← certify "Output" base value key
  let fresh := certified.val.assignment 0 0
  requireFresh "Output" certified.val fresh
  let readback := outputWitness fresh.get
  unless readback.valueRandomness == rv && readback.ephemeralSecret == es do
    throw (IO.userError "Output: fresh readback did not incorporate both independent changes")
  IO.println s!"Output: output-nominal reproduced; three basis readbacks, semantic ports and row factors passed; fresh cv and ephemeral key, Catalogue.complete certified exact readback and all {a.system.rows.length} rows"

private def spend (dir : System.FilePath) : IO Unit := do
  let a ← unwrap (Artifact.validate .spend (← IO.FS.readBinFile (dir / "spend.r1cs")))
  let seed ← unwrap (a.readAssignment (← IO.FS.readBinFile (dir / "spend-nominal.assignment")))
  let i := projectedSpend seed.get
  let (w, path) := readData .spend seed.get
  let rv : ScalarBits := Fin.ofNat _ (w.valueRandomness.val + 7)
  let ar : ScalarBits := Fin.ofNat _ (w.randomizer.val + 11)
  let base ← basis a "Spend base" i (w, path)
  sameCapture "Spend" base seed
  let value ← basis a "Spend value axis" { i with cv := group.valueCommit w.value rv }
    ({ w with valueRandomness := rv }, path)
  let key ← basis a "Spend key axis" { i with rk := group.add w.authorizationKey (group.scale ar.val group.spendBase) }
    ({ w with randomizer := ar }, path)
  let certified ← certify "Spend" base value key
  let fresh := certified.val.assignment 0 0
  requireFresh "Spend" certified.val fresh
  let readback := spendWitness fresh.get
  unless readback.valueRandomness == rv && readback.randomizer == ar do
    throw (IO.userError "Spend: fresh readback did not incorporate both independent changes")
  IO.println s!"Spend: spend-nominal reproduced; three basis readbacks, semantic ports and row factors passed; fresh cv and randomized key, Catalogue.complete certified exact readback (including all path representatives) and all {a.system.rows.length} rows"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: SaplingCatalogue.lean SDK_CAPTURE_DIRECTORY")
  output ⟨dir⟩
  spend ⟨dir⟩

#print axioms certify
