import Lean
import Ironwood.Meta.AxiomCheck
import Zcash.Meta.CompilerLowering

/-! Qualification-only export. The pinned check separately reviews every reachable
lowering (including the toolchain and Mathlib), while the import-wide override
census forbids adding a new unchecked substitution to project or port code. -/
namespace Zcash.Meta.IronwoodAudit

open Lean Elab Command

private def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => env.mainModule

private def owned (mod : Name) : Bool :=
  #[`Zcash, `Ironwood, `Clean, `CompPoly, `CompElliptic, `Tests].contains mod.getRoot

private def allowedModule (entry mod : Name) : Bool :=
  if mod.getRoot == `Tests then false
  else if (`Zcash.Runtime).isPrefixOf mod then
    entry == `Zcash.Runtime.Ironwood.Main &&
      (mod == entry || mod == `Zcash.Runtime.Ironwood.Work || mod == `Zcash.Runtime.Ironwood.Transport)
  else true

private def row (kind : String) (fields : Array Json) : IO Unit :=
  IO.println ("IRONWOOD-AUDIT " ++ (Json.arr (#[toJson kind] ++ fields)).compress)

private def name (n : Name) : Json := toJson n.toString

private def lookup (env : Environment) (n : Name) : CoreM ConstantInfo := do
  let some info := env.find? n | throwError "missing closure declaration: {n}"
  return info

private def externEntry : ExternEntry → Json
  | .adhoc backend => toJson #[name backend, toJson "adhoc"]
  | .inline backend pattern => toJson #[name backend, toJson "inline", toJson pattern]
  | .standard backend fn => toJson #[name backend, toJson "standard", toJson fn]
  | .opaque => toJson #[toJson "opaque"]

private def axioms (env : Environment) (n : Name) (allowNative : Bool) : CoreM (Array Name) := do
  let axs := (← collectAxioms n).qsort Name.lt
  for a in axs do
    if standardAxioms.contains a then continue
    let some cert := nativeAxiomOwner? a | throwError "unapproved axiom for {n}: {a}"
    unless allowNative do throwError "unapproved native axiom for {n}: {a}"
    let sameModule := env.getModuleIdxFor? cert == env.getModuleIdxFor? a
    let inside := match (← findDeclarationRanges? cert), (← findDeclarationRanges? a) with
      | some outer, some inner => rangeStartsInside outer.range inner.range
      | _, _ => false
    unless sameModule && inside && (← collectAxioms cert).contains a do
      throwError "native axiom not generated in its certificate: {a}"
  return axs

/-- Conservative body reachability. Traverse erased arguments, but do not
execute theorem proofs. A checked simplification has its own audited proof,
its original call and its substituted target. No module-root pruning here. -/
private def runtime (env : Environment) (scope : String) (roots required : Array Name) : CoreM Unit := do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut seen : NameSet := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let info ← lookup env n
    let mod := moduleOf env n
    let redirect := Compiler.getImplementedBy? env n
    let external := getExternAttrData? env n
    let rule := csimp.find? n
    let isPartial := isPartialDecl env n
    let generated := reviewedTag env n || (n == n.getPrefix.str "_impl" && reviewedTag env n.getPrefix)
    let body := if info.isTheorem then none else info.value? (allowOpaque := true)
    if body.any Expr.hasSorry || n == ``sorryAx then throwError "admission in runtime closure: {n}"
    if info matches .axiomInfo _ then
      -- The pinned unsafeCast implementation erases a cast proof with lcProof.
      -- Record this unsafe intrinsic, never allow it in a logical footprint.
      let erased := n == `lcProof && mod == `Init.Prelude && info.isUnsafe
      unless standardAxioms.contains n || erased do throwError "unapproved runtime axiom: {n}"
    if owned mod || mod == env.mainModule then
      if isPartial || unreviewedRuntime env n info then throwError "unreviewed runtime override: {mod}:{n}"
    row "runtime" #[toJson scope, name n, name mod, toJson info.type.hash.toNat, toJson (body.map (·.hash.toNat))]
    if let some target := redirect then pending := pending.push target
    let partialTarget := if isPartial then some (Compiler.mkUnsafeRecName n) else none
    if let some target := partialTarget then pending := pending.push target
    let mut proof := Json.null
    if let some edge := rule then
      let thm ← lookup env edge.thmName
      let some value := thm.value? (allowOpaque := true) | throwError "missing csimp proof: {edge.thmName}"
      if value.hasSorry || thm.isUnsafe then throwError "unchecked csimp proof: {edge.thmName}"
      let ax ← axioms env edge.thmName false
      if owned mod || owned (moduleOf env edge.thmName) then
        unless n == `Zcash.Arithmetic.Msm.evalNat && edge.toDeclName == `Zcash.Arithmetic.Msm.evalNatFast &&
            edge.thmName == `Zcash.Arithmetic.Msm.evalNat_eq_evalNatFast &&
            moduleOf env edge.thmName == `Ironwood.Arithmetic.FastMsm do
          throwError "unreviewed project csimp proof: {edge.thmName}"
      proof := toJson #[name edge.thmName, name (moduleOf env edge.thmName), toJson thm.type.hash.toNat,
        toJson value.hash.toNat, toJson (ax.map Name.toString)]
      pending := pending.push edge.toDeclName
    let isNoncomp := isNoncomputable env n
    if redirect.isSome || external.isSome || rule.isSome || isPartial || info.isUnsafe || isNoncomp then
      row "lowering" #[toJson scope, name n, name mod, toJson (redirect.map Name.toString),
        toJson (external.map fun attr => attr.entries.map externEntry),
        toJson (rule.map (·.toDeclName.toString)), proof, toJson (partialTarget.map Name.toString),
        toJson info.isUnsafe, toJson isNoncomp, toJson generated]
    if let some value := body then pending := pending ++ value.getUsedConstants
  for n in required do
    unless seen.contains n do throwError "unreachable runtime declaration: {scope}:{n}"

private def logicalModules (env : Environment) (starts : Array Name) : CoreM Unit := do
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut pending := starts
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let mod := moduleOf env n
      modules := modules.insert mod
      -- Imported theorem axiom footprints are checked separately by collectAxioms.
      -- This part of the census locates the project and attributed proof sources.
      if owned mod || mod == env.mainModule then
        let info ← lookup env n
        pending := pending ++ info.type.getUsedConstants
        if let some value := info.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        if let .inductInfo v := info then pending := pending ++ v.ctors.toArray
  for mod in modules.toList do row "dependency" #[name mod]

/-- Shared invocation for a freshly elaborated client and for the imported,
private environment of the built comparator. The latter is rooted only at main. -/
def exportClosure (entry : Name) (endpoints executable : Array Name) (required : Array Name := #[]) : CoreM Unit := do
  let env ← getEnv
  for mod in env.header.moduleNames do
    unless allowedModule entry mod do throwError "unexpected test/runtime module: {mod}"
    row "loaded" #[name mod]
  for (decl, attr) in undisclosedCompiledBodyOverrides env do
    unless attr == `implemented_by && reviewedTag env decl do
      throwError "unreviewed compiled override: {decl} ({attr})"
    let some target := Compiler.getImplementedBy? env decl | throwError "missing constructor tag target: {decl}"
    row "override" #[name decl, name target, name (moduleOf env decl)]
  let names := endpoints ++ executable
  let mut native : NameSet := {}
  for n in names do
    let info ← lookup env n
    let ax ← axioms env n true
    for a in ax do
      if isNativeDecideAxiom a then native := native.insert a
    let statement ← Meta.MetaM.run' <| withOptions (fun opts =>
      opts.setBool `pp.fullNames true |>.setBool `pp.explicit true |>.setBool `pp.universes true) do
        return (← Meta.ppExpr info.type).pretty
    row "endpoint" #[name n, name (moduleOf env n), toJson info.type.hash.toNat,
      toJson (ax.map Name.toString), toJson statement]
  for n in executable do
    let .defnInfo info ← lookup env n | throwError "not an executable definition: {n}"
    unless info.safety matches .safe do throwError "unsafe or partial definition: {n}"
    if isNoncomputable env n then throwError "noncomputable definition: {n}"
    row "executable" #[name n]
  logicalModules env names
  unless executable.isEmpty do
    runtime env "executable" executable (executable ++ required)
  for a in native.toList do
    let info ← lookup env a
    let some (_, lhs, rhs) := info.type.eq? | throwError "not a native evaluation certificate: {a}"
    unless rhs.isConstOf ``Bool.true do throwError "not a native equality-to-true certificate: {a}"
    let some cert := nativeAxiomOwner? a | throwError "missing native certificate owner: {a}"
    row "certificate" #[name a, name cert, name (moduleOf env a), toJson info.type.hash.toNat]
    runtime env a.toString lhs.getUsedConstants #[]
  row "done" #[name entry]

def report (endpoints : Array Name) (executable : Array Name := #[]) : CommandElabM Unit := do
  liftCoreM <| exportClosure (← getEnv).mainModule endpoints executable

end Zcash.Meta.IronwoodAudit
