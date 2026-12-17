module

public import Lean
public import Lean.Util.CollectAxioms

public meta section

/-! Machine-readable transitive kernel dependencies for the experimental audit. -/
open Lean Elab Command Meta

namespace Zcash.Meta.V7IntegrityAudit

private def namesJson (names : Array Name) : Json :=
  .arr <| (names.qsort Name.lt).map fun name => .str name.toString

private def kernelClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut pending := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if let some info := env.find? name then
      for used in info.getUsedConstantsAsSet do
        if !seen.contains used then
          seen := seen.insert used
          pending := pending.push used
  return seen

syntax "#v7_integrity_audit " str : command

elab_rules : command
  | `(#v7_integrity_audit $decl:str) => do
    let name := decl.getString.toName
    let env ← getEnv
    let some information := env.find? name | throwError "missing declaration {name}"
    let axioms ← collectAxioms name
    let statement ← runTermElabM fun _ => return toString (← ppExpr information.type)
    let closure := (kernelClosure env name).toArray
    IO.println (Json.mkObj [
      ("name", toJson name.toString),
      ("theoremType", toJson statement),
      ("typeHash", toJson (toString (hash information.type))),
      ("axioms", namesJson axioms),
      ("directTypeDependencies", namesJson information.type.getUsedConstants),
      ("kernelDependencies", namesJson closure)
    ]).compress

/-- Run at the end of the actual `lean --run` unit. Imported declarations
cannot discharge a local elaboration obligation. Missing proofs deliberately
yield a partial inventory so the omission control can still run its probe. -/
syntax "#v7_mutation_audit " str str str str* : command

elab_rules : command
  | `(#v7_mutation_audit $path:str $label:str $digest:str $[$decls:str]*) => do
    let env ← getEnv
    let mut reports := #[]
    for decl in decls do
      let name := decl.getString.toName
      if (env.getModuleIdxFor? name).isSome then continue
      let some (.thmInfo info) := env.find? name | continue
      let locals := (kernelClosure env name).toArray.filter fun dep =>
        ((`Zcash.Transaction.V7).isPrefixOf dep || (`Zcash.Experimental.NU8.Zip219).isPrefixOf dep ||
          (`Zcash.Experimental.NU8.Fees).isPrefixOf dep) &&
          (env.getModuleIdxFor? dep).isNone
      let axioms ← collectAxioms name
      reports := reports.push (Json.mkObj [
        ("name", toJson name.toString),
        ("typeHash", toJson (toString (hash info.type))),
        ("directTypeDependencies", namesJson info.type.getUsedConstants),
        ("localKernelDependencies", namesJson locals),
        ("axioms", namesJson axioms)])
    IO.FS.writeFile path.getString ((Json.mkObj [
      ("label", toJson label.getString), ("bodySha256", toJson digest.getString),
      ("theorems", Json.arr reports)]).compress ++ "\n")

end Zcash.Meta.V7IntegrityAudit
