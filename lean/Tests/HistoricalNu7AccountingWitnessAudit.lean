module

public import Lean
public import Lean.Util.CollectAxioms
public import Tests.HistoricalNu7AccountingMutationFixtures

public meta section

open Lean Elab Command Meta

namespace Tests.HistoricalNu7AccountingWitnessAudit

private def homeModule? (environment : Environment) (name : Name) : Option Name := do
  let index ← environment.getModuleIdxFor? name
  environment.header.moduleNames[index]?

private def allowedAxiomNames : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def allowedAxioms : NameSet :=
  allowedAxiomNames.foldl (fun allowed name => allowed.insert name) {}

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def accountingSourceDependencies : NameSet :=
  [``Zcash.Validation.Historical.sourceNsmFeeContribution,
    ``Zcash.Validation.Historical.sourceAdditionalBlockSubsidy,
    ``Zcash.Validation.Historical.sourceNextNsmValueBalance].foldl
      (fun allowed name => allowed.insert name) ({} : NameSet)

/-! Kernel-transitive closure covers declaration types, definitions, theorem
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

syntax "#audit_nu7_accounting_witness " ident " : " term " using " ident : command

elab_rules : command
  | `(#audit_nu7_accounting_witness $declaration:ident : $proposition:term using $allowed:ident) => do
      let declarationName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
      let allowedName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo allowed
      let environment ← getEnv
      let some information := environment.find? declarationName
        | throwError "NU7_ACCOUNTING_WITNESS_MISSING_DECLARATION: {declarationName}"
      match information with
      | .thmInfo _ => pure ()
      | _ => throwError "NU7_ACCOUNTING_WITNESS_NOT_THEOREM: {declarationName}"
      let expected ← runTermElabM fun _ => do
        let expected ← Term.elabTerm proposition none
        Term.synthesizeSyntheticMVarsNoPostponing
        return ← instantiateMVars expected
      if expected.hasMVar then
        throwError "NU7_ACCOUNTING_WITNESS_EXPECTED_METAVARIABLE: {declarationName}"
      unless information.type == expected do
        throwError "NU7_ACCOUNTING_WITNESS_TYPE_MISMATCH: {declarationName}"
      unless accountingSourceDependencies.contains allowedName do
        throwError "NU7_ACCOUNTING_WITNESS_UNSUPPORTED_SOURCE_DEPENDENCY: {allowedName}"
      let direct := (information.getUsedConstantsAsSet.toArray.filter accountingSourceDependencies.contains).qsort Name.lt
      unless direct == #[allowedName] do
        throwError "NU7_ACCOUNTING_WITNESS_DIRECT_DEPENDENCY: expected only {allowedName}, got {direct}"
      let axioms := (← collectAxioms declarationName).qsort Name.lt
      let disallowedAxioms := axioms.filter fun name => !allowedAxioms.contains name
      unless disallowedAxioms.isEmpty do
        throwError "NU7_ACCOUNTING_WITNESS_UNSUPPORTED_AXIOMS: {disallowedAxioms}"
      let (dependencyCount, executorDependencies) := inspectKernelClosure environment declarationName
      unless executorDependencies.isEmpty do
        throwError "NU7_ACCOUNTING_WITNESS_EXECUTOR_DEPENDENCY: {executorDependencies}"
      let propositionText ← runTermElabM fun _ =>
        withOptions (fun options => options.set `pp.all true) do
          return toString (← ppExpr information.type)
      let record := Json.mkObj [
        ("declaration", .str declarationName.toString),
        ("proposition", .str propositionText),
        ("axioms", namesJson axioms),
        ("allowedAxioms", namesJson (allowedAxiomNames.qsort Name.lt)),
        ("directSourceDependencies", namesJson direct),
        ("allowedSourceDirectDependencies", namesJson #[allowedName]),
        ("dependencies", .mkObj [
          ("kernel_transitive_count", toJson dependencyCount),
          ("executor_module_boundary", .str "Zcash.Validation.Historical.Exec"),
          ("scope", .str "kernel-types-definitions-proof-terms")
        ])
      ]
      IO.println s!"nu7-accounting-witness: {record.compress}"

end Tests.HistoricalNu7AccountingWitnessAudit
