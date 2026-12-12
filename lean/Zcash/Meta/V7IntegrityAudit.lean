import Lean
import Lean.Util.CollectAxioms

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
      ("axioms", namesJson axioms),
      ("directTypeDependencies", namesJson information.type.getUsedConstants),
      ("kernelDependencies", namesJson closure)
    ]).compress

end Zcash.Meta.V7IntegrityAudit
