module

public import Lean

open Lean

namespace Zcash.Meta

/-- Lean 4.37's `mkCtorIdx` implements the index of a multi-constructor
inductive by reading the runtime tag. Check the actual linked definition,
not a suffix or a blanket exemption for generated declarations. -/
public def reviewedTag (env : Environment) (source : Name) : Bool := Id.run do
  let .str parent "ctorIdx" := source | return false
  let some (.inductInfo ind) := env.find? parent | return false
  let some (.defnInfo spec) := env.find? source | return false
  let some target := Compiler.getImplementedBy? env source | return false
  let some (.defnInfo impl) := env.find? target | return false
  unless ind.numCtors > 1 && target == source.str "_impl" &&
      env.getModuleIdxFor? ind.name == env.getModuleIdxFor? source &&
      env.getModuleIdxFor? source == env.getModuleIdxFor? target &&
      spec.safety == DefinitionSafety.safe && impl.safety == DefinitionSafety.unsafe && impl.type == spec.type &&
      impl.levelParams == spec.levelParams && (Compiler.getImplementedBy? env target).isNone &&
      (getExternAttrData? env target).isNone && (getExternAttrData? env source).isNone do
    return false
  let mut value := impl.value
  let arity := ind.numParams + ind.numIndices
  for _ in [:arity] do
    let .lam _ _ body _ := value | return false
    value := body
  let .lam _ ty (.app (.app (.const ``getObjTagNat _) tagTy) (.bvar 0)) _ := value | return false
  return ty.getAppFn.isConstOf ind.name && ty.getAppNumArgs == arity && tagTy == ty.liftLooseBVars 0 1

/-- No project substitution is permitted. Compiler-owned tag definitions
remain in the exported dependency and body inventory. -/
public def unreviewedRuntime (env : Environment) (n : Name) (info : ConstantInfo) : Bool :=
  (getExternAttrData? env n).isSome ||
  (info.isUnsafe && !(n == n.getPrefix.str "_impl" && reviewedTag env n.getPrefix)) ||
  ((Compiler.getImplementedBy? env n).isSome && !reviewedTag env n)

end Zcash.Meta
