module

public import Lean
public import Lean.Util.CollectAxioms
public import Zcash.Header.Historical.Exec
public import Tests.HistoricalDifficultyMutationFixtures

public meta section

open Lean Elab Command Meta

namespace Tests.HistoricalDifficultyMutationWitnessAudit

private def homeModule? (environment : Environment) (name : Name) : Option Name := do
  let index ← environment.getModuleIdxFor? name
  environment.header.moduleNames[index]?

private def allowedAxioms : NameSet :=
  [``propext, ``Classical.choice, ``Quot.sound].foldl (fun names name => names.insert name) {}

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def transitiveDeclarations (environment : Environment) (root : Name) : Array Name := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut stack := #[root]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if let some information := environment.find? name then
      for dependency in information.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          stack := stack.push dependency
  return seen.toArray.qsort Name.lt

private def transitiveModules (environment : Environment) (declarations : Array Name) : Array Name :=
  (declarations.foldl (fun modules name =>
    match homeModule? environment name with
    | some module => modules.insert module
    | none => modules) ({} : NameSet)).toArray.qsort Name.lt

private def sourceRefinementDeclarations : NameSet :=
  [`Zcash.Header.Historical.expectedBitsAt_sound,
    `Zcash.Header.Historical.median_source,
    ``Zcash.Validation.Historical.median].foldl (fun names name => names.insert name) {}

private def sourceExecutorModules : NameSet :=
  [`Zcash.Header.Historical.Exec,
    `Zcash.Header.Historical.Proofs].foldl (fun names name => names.insert name) {}
private def rejectSourceDependency (declarationName dependency : Name) : CommandElabM Unit := do
  let record := Json.mkObj [
    ("declaration", .str declarationName.toString),
    ("dependency", .str dependency.toString)
  ]
  IO.println s!"difficulty-witness-rejection: {record.compress}"
  throwError "DIFFICULTY_SOURCE_WITNESS_EXECUTOR_DEPENDENCY: {dependency}"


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
  let declarations := transitiveDeclarations environment declarationName
  let modules := transitiveModules environment declarations
  let sourceDependencies := declarations.filter sourceRefinementDeclarations.contains
  if sourceOnly then
    if let some dependency := sourceDependencies[0]? then
      rejectSourceDependency declarationName dependency
    let moduleDependencies := declarations.filter fun name =>
      match homeModule? environment name with
      | some module => sourceExecutorModules.contains module
      | none => false
    if let some dependency := moduleDependencies[0]? then
      rejectSourceDependency declarationName dependency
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
    ("sourceDependencies", namesJson sourceDependencies),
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
