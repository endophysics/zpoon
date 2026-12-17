module

public import Lean
public import Lean.Util.CollectAxioms

public meta section

/-!
The NU7 review exporter consumes the JSON emitted by this command rather than
pretty-printer text.  It reports compiled type and proof-term dependencies for
explicitly selected declarations; policy enforcement remains in
`tools/integrity.py`.
-/

open Lean Elab Command Meta

namespace Zcash.Meta.Nu7ReviewAudit

private def jsonNames (names : Array Name) : Json :=
  .arr <| (names.qsort Name.lt).map fun name => .str name.toString

private def declarationKind : ConstantInfo → String
  | .defnInfo _ => "defn"
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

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

private def valueDependencies (information : ConstantInfo) : Array Name :=
  information.value? (allowOpaque := true) |>.map Expr.getUsedConstants |>.getD #[]

private def proofTermDependencies (information : ConstantInfo) : Array Name :=
  match information with
  | .thmInfo info => info.value.getUsedConstants
  | _ => #[]

syntax "#nu7_review_audit " ident : command

elab_rules : command
  | `(#nu7_review_audit $decl:ident) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
    let env ← getEnv
    let some information := env.find? name | throwError "missing declaration {name}"
    let axioms ← collectAxioms name
    let closure := (kernelClosure env name).toArray
    let statement ← runTermElabM fun _ => return toString (← ppExpr information.type)
    IO.println (Json.mkObj [
      ("name", toJson name.toString),
      ("kind", toJson (declarationKind information)),
      ("theoremType", toJson statement),
      ("axioms", jsonNames axioms),
      ("directTypeDependencies", jsonNames information.type.getUsedConstants),
      ("directValueDependencies", jsonNames (valueDependencies information)),
      ("directProofTermDependencies", jsonNames (proofTermDependencies information)),
      ("proofTermDependenciesAvailable", toJson (match information with | .thmInfo _ => true | _ => false)),
      ("transitiveKernelDependencyCount", toJson (closure.size - 1))
    ]).compress

end Zcash.Meta.Nu7ReviewAudit
