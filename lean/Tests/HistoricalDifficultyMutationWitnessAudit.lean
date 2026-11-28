import Lean
import Lean.Util.CollectAxioms
import Zcash.Header.Historical.Exec
import Tests.HistoricalDifficultyMutationFixtures

open Lean Elab Command Meta

namespace Tests.HistoricalDifficultyMutationWitnessAudit

private def homeModule? (environment : Environment) (name : Name) : Option Name := do
  let index ← environment.getModuleIdxFor? name
  environment.header.moduleNames[index]?

private def allowedAxioms : NameSet :=
  [``propext, ``Classical.choice, ``Quot.sound].foldl (fun names name => names.insert name) {}

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def transitiveModules (environment : Environment) (root : Name) : Array Name := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut stack := #[root]
  let mut modules := ({} : NameSet)
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if let some module := homeModule? environment name then
      modules := modules.insert module
    if let some information := environment.find? name then
      for dependency in information.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          stack := stack.push dependency
  return modules.toArray.qsort Name.lt

private def audit (kind : String) (declarationName : Name) (expected : Expr) (sourceOnly : Bool) : CommandElabM Unit := do
  let environment ← getEnv
  let some information := environment.find? declarationName
    | throwError "DIFFICULTY_WITNESS_MISSING_DECLARATION: {declarationName}"
  match information with
  | .thmInfo _ => pure ()
  | _ => throwError "DIFFICULTY_WITNESS_NOT_THEOREM: {declarationName}"
  unless information.type == expected do
    throwError "DIFFICULTY_WITNESS_TYPE_MISMATCH: {declarationName}"
  if sourceOnly then
    unless expected.isAppOfArity' ``Zcash.Header.Historical.SourceDifficulty 3 do
      throwError "DIFFICULTY_SOURCE_WITNESS_EXPECTED_SHAPE: expected SourceDifficulty"
  else
    unless expected.isAppOfArity' ``Eq 3 &&
      (expected.appFn!.appArg!).isAppOfArity' ``Zcash.Header.Historical.expectedBitsAt 4 do
      throwError "DIFFICULTY_EXECUTION_WITNESS_EXPECTED_SHAPE: expected an expectedBitsAt equality"
  let axioms := (← collectAxioms declarationName).qsort Name.lt
  let disallowed := axioms.filter fun name => !allowedAxioms.contains name
  unless disallowed.isEmpty do
    throwError "DIFFICULTY_WITNESS_UNSUPPORTED_AXIOMS: {disallowed}"
  let modules := transitiveModules environment declarationName
  if sourceOnly && modules.any (fun module =>
      module.toString == "Zcash.Header.Historical.Exec" ||
      module.toString == "Zcash.Header.Historical.Proofs") then
    throwError "DIFFICULTY_SOURCE_WITNESS_EXECUTOR_DEPENDENCY: {modules}"
  let proposition ← runTermElabM fun _ =>
    withOptions (fun options => options.set `pp.all true) do
      return toString (← ppExpr information.type)
  let record := Json.mkObj [
    ("kind", .str kind),
    ("declaration", .str declarationName.toString),
    ("proposition", .str proposition),
    ("axioms", namesJson axioms),
    ("transitiveModules", namesJson modules),
    ("sourceClosure", namesJson modules),
    ("sourceIndependent", toJson sourceOnly)
  ]
  IO.println s!"difficulty-witness: {record.compress}"

syntax "#audit_difficulty_source_witness " ident " : " term : command
syntax "#audit_difficulty_execution_witness " ident " : " term : command

elab_rules : command
  | `(#audit_difficulty_source_witness $declaration:ident : $proposition:term) => do
      let declarationName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
      let expected ← runTermElabM fun _ => do
        let expected ← Term.elabTerm proposition none
        Term.synthesizeSyntheticMVarsNoPostponing
        return ← instantiateMVars expected
      if expected.hasMVar then
        throwError "DIFFICULTY_WITNESS_EXPECTED_METAVARIABLE: {declarationName}"
      audit "source" declarationName expected true
  | `(#audit_difficulty_execution_witness $declaration:ident : $proposition:term) => do
      let declarationName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
      let expected ← runTermElabM fun _ => do
        let expected ← Term.elabTerm proposition none
        Term.synthesizeSyntheticMVarsNoPostponing
        return ← instantiateMVars expected
      if expected.hasMVar then
        throwError "DIFFICULTY_WITNESS_EXPECTED_METAVARIABLE: {declarationName}"
      audit "execution" declarationName expected false

end Tests.HistoricalDifficultyMutationWitnessAudit
