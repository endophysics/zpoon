module

public import Lean
public import Lean.Util.CollectAxioms
public import Tests.HistoricalGenesisFixtures

public meta section

open Lean Elab Command Meta

namespace Tests.HistoricalGenesisWitnessAudit

private def homeModule? (environment : Environment) (name : Name) : Option Name := do
  let index ← environment.getModuleIdxFor? name
  environment.header.moduleNames[index]?

/- Kernel-transitive closure covers declaration types, definitions, theorem
proof terms, inductive constructors, and recursor dependencies. -/
private def inspectKernelClosure (environment : Environment) (root : Name) : Nat × Array Name := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut stack := #[root]
  let mut count := 0
  let mut executor := #[]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if homeModule? environment name == some `Zcash.Validation.Historical.Exec then
      executor := executor.push name
    if let some information := environment.find? name then
      for dependency in information.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          stack := stack.push dependency
          count := count + 1
  return (count, executor)

private def allowedAxioms : NameSet :=
  [``propext, ``Classical.choice, ``Quot.sound].foldl
    (fun allowed name => allowed.insert name) {}

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def isSourceGenesisState (proposition : Expr) : Bool :=
  proposition.isAppOfArity' ``Zcash.Validation.Historical.SourceGenesisState 3

private def isAuditedProposition (proposition : Expr) : Bool :=
  if isSourceGenesisState proposition then true
  else if proposition.isAppOfArity' ``Not 1 then
    isSourceGenesisState proposition.appArg!
  else false

syntax "#audit_genesis_witness " ident " : " term : command

elab_rules : command
  | `(#audit_genesis_witness $declaration:ident : $proposition:term) => do
      let declarationName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
      let environment ← getEnv
      let some information := environment.find? declarationName
        | throwError "GENESIS_WITNESS_MISSING_DECLARATION: {declarationName}"
      match information with
      | .thmInfo _ => pure ()
      | _ => throwError "GENESIS_WITNESS_NOT_THEOREM: {declarationName}"
      let expected ← runTermElabM fun _ => do
        let expected ← Term.elabTerm proposition none
        Term.synthesizeSyntheticMVarsNoPostponing
        return ← instantiateMVars expected
      if expected.hasMVar then
        throwError "GENESIS_WITNESS_EXPECTED_METAVARIABLE: {declarationName}"
      unless information.type == expected do
        throwError "GENESIS_WITNESS_TYPE_MISMATCH: {declarationName}"
      unless isAuditedProposition expected do
        throwError "GENESIS_WITNESS_EXPECTED_SHAPE: expected SourceGenesisState profile block state or its negation"
      let axioms := (← collectAxioms declarationName).qsort Name.lt
      let disallowedAxioms := axioms.filter fun name => !allowedAxioms.contains name
      unless disallowedAxioms.isEmpty do
        throwError "GENESIS_WITNESS_UNSUPPORTED_AXIOMS: {disallowedAxioms}"
      let (dependencyCount, executorDependencies) := inspectKernelClosure environment declarationName
      unless executorDependencies.isEmpty do
        throwError "GENESIS_WITNESS_EXECUTOR_DEPENDENCY: {executorDependencies}"
      let propositionText ← runTermElabM fun _ =>
        withOptions (fun options => options.set `pp.all true) do
          return toString (← ppExpr information.type)
      let record := Json.mkObj [
        ("declaration", .str declarationName.toString),
        ("proposition", .str propositionText),
        ("axioms", namesJson axioms),
        ("dependencies", .mkObj [
          ("kernel_transitive_count", toJson dependencyCount),
          ("executor_module_boundary", .str "Zcash.Validation.Historical.Exec"),
          ("scope", .str "kernel-types-definitions-proof-terms")
        ])
      ]
      IO.println s!"genesis-witness: {record.compress}"

end Tests.HistoricalGenesisWitnessAudit
