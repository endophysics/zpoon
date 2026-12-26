import Zcash.Validation.Historical.ConcreteSinsemilla
import Lean

/-! Native and constructed trees coincide after a successful comparison, so
    no extensional test of honest replies can tell which producer was used.
    Compare *open* successful branches, without a propositional equality or
    proofs erased by the compiler. This tests definitional origin in Lean,
    not machine-code provenance. -/

open Lean Meta Elab Command Zcash.Validation.Historical
open Zcash.Validation.Historical.NoteTreeValidation (compareTrees)

private def built (native : Completion) (orchard ironwood : TreeState) :
    Except NoteTreeValidation.Error Completion :=
  if orchard ≠ native.orchard then .error (.comparison .orchard)
  else if ironwood ≠ native.ironwood then .error (.comparison .ironwood)
  else .ok { native with orchard, ironwood }

private def substituted (native : Completion) (orchard ironwood : TreeState) :
    Except NoteTreeValidation.Error Completion :=
  if orchard ≠ native.orchard then .error (.comparison .orchard)
  else if ironwood ≠ native.ironwood then .error (.comparison .ironwood)
  else .ok native

run_cmd liftTermElabM do
  let source := mkConst ``compareTrees
  unless ← isDefEq source (mkConst ``built) do throwError "construction mismatch"
  if ← isDefEq source (mkConst ``substituted) then throwError "producer distinction lost"
  IO.println "constructed: true, substituted: false"
