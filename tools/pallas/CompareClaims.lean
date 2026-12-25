module

import Lean
import Lean.Util.CollectAxioms

/-! Read compiled declarations from either package layout. This exporter only
imports the pinned compiler; `compare_claims.py` selects and maps the roots. -/

open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  .arr (#[.str tag] ++ fields)

private partial def levelJson (params : List Name) : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson params u]
  | .max u v => node "max" #[levelJson params u, levelJson params v]
  | .imax u v => node "imax" #[levelJson params u, levelJson params v]
  | .param u => node "param" #[toJson (params.idxOf u)]
  | .mvar u => node "levelMVar" #[toJson u.name.toString]

private def binderJson : BinderInfo → Json
  | .default => .str "default"
  | .implicit => .str "implicit"
  | .strictImplicit => .str "strictImplicit"
  | .instImplicit => .str "instImplicit"

-- Keep explicit instances, universe arguments, binder visibility, indices,
-- and literal values. Drop metadata and alpha-irrelevant binder labels only.
private partial def exprJson (params : List Name) : Expr → Json
  | .bvar i => node "bvar" #[toJson i]
  | .fvar v => node "fvar" #[toJson v.name.toString]
  | .mvar v => node "mvar" #[toJson v.name.toString]
  | .sort u => node "sort" #[levelJson params u]
  | .const n us => node "const" #[toJson n.toString, .arr (us.toArray.map (levelJson params))]
  | .app f x => node "app" #[exprJson params f, exprJson params x]
  | .lam _ a b bi => node "lam" #[binderJson bi, exprJson params a, exprJson params b]
  | .forallE _ a b bi => node "forall" #[binderJson bi, exprJson params a, exprJson params b]
  | .letE _ a v b nondep => node "let" #[exprJson params a, exprJson params v, exprJson params b, toJson nondep]
  | .lit (.natVal n) => node "nat" #[toJson n]
  | .lit (.strVal s) => node "str" #[toJson s]
  | .mdata _ e => exprJson params e
  | .proj n i e => node "proj" #[toJson n.toString, toJson i, exprJson params e]

private def namesJson (names : Array Name) : Json :=
  toJson (names.qsort Name.lt |>.map Name.toString)

private def actualAxioms (env : Environment) (n : Name) : IO Json := do
  let names ← Core.CoreM.toIO' (collectAxioms n) {fileName := "CompareClaims", fileMap := default} {env}
  return namesJson names

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo d => match d.hints with
    | .abbrev => "abbrev"
    | .regular _ => "definition"
    | .opaque => "irreducibleDefinition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def claim (env : Environment) (n : Name) : IO Json := do
  let some info := env.find? n | throw (IO.userError s!"missing claim: {n}")
  let some i := env.getModuleIdxFor? n | throw (IO.userError s!"missing claim owner: {n}")
  if info.type.hasFVar || info.type.hasMVar then
    throw (IO.userError s!"open expression in compiled statement: {n}")
  return Json.mkObj [
    ("name", toJson n.toString),
    ("home", toJson env.header.moduleNames[i]!.toString),
    ("kind", toJson (declarationKind info)),
    ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
    ("universes", toJson info.levelParams.length),
    ("type", exprJson info.levelParams info.type),
    ("typeDependencies", namesJson info.type.getUsedConstants),
    ("valueDependencies", (info.value? (allowOpaque := true)).map (namesJson ∘ Expr.getUsedConstants) |>.getD .null),
    ("axioms", ← actualAxioms env n)]

private def externEntry : ExternEntry → Json
  | .adhoc backend => node "adhoc" #[toJson backend.toString]
  | .inline backend pattern => node "inline" #[toJson backend.toString, toJson pattern]
  | .standard backend fn => node "standard" #[toJson backend.toString, toJson fn]
  | .opaque => node "opaque"

-- Compare actual compiler substitutions transitively, not just attributes
-- attached to the names of the principal claims. Keep external edges too.
private def lowerings (env : Environment) (starts : Array Name) : IO (Array Json) := do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut seen : NameSet := {}
  let mut pending := starts
  let mut result := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw (IO.userError s!"missing runtime declaration: {n}")
    let redirect := Compiler.getImplementedBy? env n
    let ext := getExternAttrData? env n
    let rule := csimp.find? n
    if redirect.isSome || ext.isSome || rule.isSome then
      let proofAxioms ← match rule with
        | some edge => actualAxioms env edge.thmName
        | none => pure .null
      result := result.push (Json.mkObj [
        ("name", toJson n.toString),
        ("extern", ext.map (fun data => .arr (data.entries.toArray.map externEntry)) |>.getD .null),
        ("implementedBy", toJson (redirect.map Name.toString)),
        ("csimpTarget", toJson (rule.map (·.toDeclName.toString))),
        ("csimpProof", toJson (rule.map (·.thmName.toString))),
        ("csimpAxioms", proofAxioms)])
    if let some target := redirect then pending := pending.push target
    if let some edge := rule then pending := pending.push edge.toDeclName
    unless info.isTheorem do
      if let some value := info.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
  return result

public unsafe def main (args : List String) : IO Unit := do
  let moduleName :: roots := args | throw (IO.userError "expected MODULE ROOT [...]")
  if roots.isEmpty then throw (IO.userError "expected at least one root")
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private)
    #[{module := moduleName.toName, importAll := true}] {}
  let names := roots.toArray.map String.toName
  let claims ← names.mapM (claim env)
  let substitutions ← lowerings env names
  IO.println (Json.mkObj [("claims", .arr claims), ("lowerings", .arr substitutions)]).compress
