module
import Lean
import Lean.Util.CollectAxioms
import Zcash.Meta.CompilerLowering
meta import Zcash.Meta.CompilerLowering

/-!
The integrity contract consumes this program's JSON, not pretty-printer output.
It loads the requested compiled modules into a Lean environment and serializes the
kernel declarations which are actually owned by their home modules.
-/

open Lean

namespace Zcash.Meta.IntegrityExport

private structure Arguments where
  modules : Array Name
  ownedPrefixes : Array String
  dependencyModules : NameSet
  checkClosure : Bool
  graphOnly : Bool

private def moduleName (text : String) : Except String Name :=
  if text.isEmpty then
    .error "module name must not be empty"
  else
    .ok text.toName

private partial def parseArguments (arguments : List String) : Except String Arguments :=
  go arguments { modules := #[], ownedPrefixes := #[], dependencyModules := {},
                 checkClosure := false, graphOnly := false }
where
  go : List String → Arguments → Except String Arguments
    | [], args =>
        if args.modules.isEmpty then
          .error "at least one --module MODULE is required"
        else
          .ok { args with ownedPrefixes := if args.ownedPrefixes.isEmpty then #["Zcash"] else args.ownedPrefixes }
    | "--" :: rest, args => go rest args
    | "--check-closure" :: rest, args => go rest { args with checkClosure := true }
    | "--graph-only" :: rest, args => go rest { args with checkClosure := true, graphOnly := true }
    | "--module" :: module :: rest, args => do
        go rest { args with modules := args.modules.push (← moduleName module) }
    | "--owned-prefix" :: ownedPrefix :: rest, args =>
        if ownedPrefix.isEmpty then
          .error "--owned-prefix must not be empty"
        else
          go rest { args with ownedPrefixes := args.ownedPrefixes.push ownedPrefix }
    | "--dependency-module" :: module :: rest, args => do
        let name ← moduleName module
        go rest { args with dependencyModules := args.dependencyModules.insert name }
    | flag :: _, _ =>
        .error s!"unknown or incomplete argument {flag}"

private def matchesPrefix (head value : String) : Bool :=
  value == head || value.startsWith (head ++ ".")

private def isOwnedModule (prefixes : Array String) (moduleName : Name) : Bool :=
  prefixes.any fun head => matchesPrefix head moduleName.toString

private def homeModule? (environment : Environment) (name : Name) : Option Name := do
  let index ← environment.getModuleIdxFor? name
  environment.header.moduleNames[index]?

private def inventoriesDeclarations (args : Arguments) (name : Name) : Bool :=
  !args.dependencyModules.contains name && isOwnedModule args.ownedPrefixes name

private def isOwnedDeclaration (environment : Environment) (args : Arguments) (name : Name) : Bool :=
  (homeModule? environment name).any (inventoriesDeclarations args)

private partial def nameJson : Name → Json
  | .anonymous => .null
  | .str parent text =>
      .mkObj [("str", .arr #[nameJson parent, .str text])]
  | .num parent value =>
      .mkObj [("num", .arr #[nameJson parent, toJson value])]

private partial def levelJson : Level → Json
  | .zero => .mkObj [("zero", .null)]
  | .succ level => .mkObj [("succ", levelJson level)]
  | .max left right => .mkObj [("max", .arr #[levelJson left, levelJson right])]
  | .imax left right => .mkObj [("imax", .arr #[levelJson left, levelJson right])]
  | .param name => .mkObj [("param", nameJson name)]
  | .mvar identifier => .mkObj [("mvar", nameJson identifier.name)]

private def literalJson : Literal → Json
  | .natVal value => .mkObj [("natVal", toJson value)]
  | .strVal value => .mkObj [("strVal", .str value)]

private def binderInfoText : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def sortedDistinct (names : Array Name) : Array Name :=
  names.foldl (fun seen name => seen.insert name) ({} : NameSet) |>.toArray.qsort Name.lt

private def wellFormedExpression (declaration : Name) (part : String) (expression : Expr) : IO Unit := do
  if expression.hasMVar then
    throw <| IO.userError s!"INTEGRITY_MALFORMED_MVAR: {declaration} {part} contains a metavariable"
  if expression.hasFVar then
    throw <| IO.userError s!"INTEGRITY_MALFORMED_FVAR: {declaration} {part} contains a free variable"

private partial def expressionJson : Expr → Json
  | .bvar index => .mkObj [("bvar", toJson index)]
  | .fvar identifier => .mkObj [("fvar", nameJson identifier.name)]
  | .mvar identifier => .mkObj [("mvar", nameJson identifier.name)]
  | .sort level => .mkObj [("sort", levelJson level)]
  | .const name levels =>
      .mkObj [
        ("const", nameJson name),
        ("levels", .arr <| levels.toArray.map levelJson)
      ]
  | .app function argument =>
      .mkObj [("app", .arr #[expressionJson function, expressionJson argument])]
  | .lam _ domain body binderInfo =>
      .mkObj [("lam", .mkObj [
        ("type", expressionJson domain),
        ("body", expressionJson body),
        ("bi", .str (binderInfoText binderInfo))
      ])]
  | .forallE _ domain body binderInfo =>
      .mkObj [("forallE", .mkObj [
        ("type", expressionJson domain),
        ("body", expressionJson body),
        ("bi", .str (binderInfoText binderInfo))
      ])]
  | .letE _ type value body nondependent =>
      .mkObj [("letE", .mkObj [
        ("type", expressionJson type),
        ("value", expressionJson value),
        ("body", expressionJson body),
        ("nondep", toJson nondependent)
      ])]
  | .lit literal => .mkObj [("lit", literalJson literal)]
  | .mdata _ expression => expressionJson expression
  | .proj typeName index value =>
      .mkObj [("proj", .mkObj [
        ("typeName", nameJson typeName),
        ("idx", toJson index),
        ("struct", expressionJson value)
      ])]

private partial def premisesJson (position : Nat) (type : Expr) : Array Json :=
  match type with
  | .forallE _ domain body binderInfo =>
      #[.mkObj [
        ("position", toJson position),
        ("binder_info", .str (binderInfoText binderInfo)),
        ("type", expressionJson domain)
      ]] ++ premisesJson (position + 1) body
  | _ => #[]

private def declarationKind : ConstantInfo → String
  | .defnInfo _ => "defn"
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

private def semanticBody? : ConstantInfo → Option Expr
  | .defnInfo value => some value.value
  | .opaqueInfo value => some value.value
  | _ => none

private def allBody? (information : ConstantInfo) : Option Expr :=
  information.value? (allowOpaque := true)

private def safetyJson (information : ConstantInfo) : Json :=
  match information with
  | .defnInfo value =>
      .str <| match value.safety with
        | .unsafe => "unsafe"
        | .safe => "safe"
        | .partial => "partial"
  | _ => .null

private def compilerLoweringOf? (environment : Environment) (name : Name) : Option Name := do
  if name == name.getPrefix.str "_impl" && Zcash.Meta.reviewedTag environment name.getPrefix then
    return name.getPrefix
  let source ← Lean.Compiler.isUnsafeRecName? name
  match environment.find? source with
  | some (.defnInfo definition) =>
      if definition.safety == .safe then some source else none
  | _ => none

private def violationJson (code detail : String) : Json :=
  .mkObj [("code", .str code), ("detail", .str detail)]

private def runtimeViolations
    (environment : Environment) (name : Name) (information : ConstantInfo) (axioms : Array Name) : Array Json :=
  Id.run do
    let mut violations := #[]
    if information.isUnsafe && Zcash.Meta.unreviewedRuntime environment name information then
      violations := violations.push <| violationJson "unsafe_declaration" name.toString
    if information.isPartial && (compilerLoweringOf? environment name).isNone then
      violations := violations.push <| violationJson "partial_declaration" name.toString
    if let some implementation := Lean.Compiler.getImplementedBy? environment name then
      unless Zcash.Meta.reviewedTag environment name do
        violations := violations.push <| violationJson "implemented_by" implementation.toString
    if (Lean.getExternAttrData? environment name).isSome then
      violations := violations.push <| violationJson "extern" name.toString
    if let some rule := (Lean.Compiler.CSimp.ext.getState environment).map.find? name then
      violations := violations.push <| violationJson "csimp" rule.thmName.toString
    if information.type.hasSorry || (allBody? information).any Expr.hasSorry then
      violations := violations.push <| violationJson "sorry_or_admit" name.toString
    if axioms.contains ``sorryAx then
      violations := violations.push <| violationJson "transitive_sorry_or_admit" name.toString
    violations

private def directDependencies (expression : Expr) : Array Name :=
  sortedDistinct expression.getUsedConstants

private def actualAxioms (environment : Environment) (name : Name) : IO (Array Name) := do
  let axioms ← Lean.Core.CoreM.toIO' (collectAxioms name)
    { fileName := "Zcash.Meta.IntegrityExport", fileMap := default }
    { env := environment }
  pure <| Array.qsort axioms Name.lt

private def visibility (name : Name) : String :=
  if isPrivateName name then "private"
  else if name.isInternalDetail || name.hasMacroScopes then "generated"
  else "public"

private def declarationJson
    (environment : Environment) (publicEnvironment : Option Environment)
    (args : Arguments) (name : Name) (information : ConstantInfo) : IO Json := do
  wellFormedExpression name "type" information.type
  if let some body := semanticBody? information then
    wellFormedExpression name "definition body" body
  if let some body := allBody? information then
    wellFormedExpression name "kernel body" body
  let axioms ← actualAxioms environment name
  let typeDependencies := directDependencies information.type
  let bodyDependencies := (semanticBody? information).map directDependencies |>.getD #[]
  let semanticDependencies := sortedDistinct (typeDependencies ++ bodyDependencies)
  let ownedDependencies := semanticDependencies.filter (isOwnedDeclaration environment args)
  let violations := runtimeViolations environment name information axioms
  let implementedBy := (Lean.Compiler.getImplementedBy? environment name).map (fun n => .str n.toString) |>.getD .null
  let loweringOf := (compilerLoweringOf? environment name).map (fun n => .str n.toString) |>.getD .null
  let body := (semanticBody? information).map expressionJson |>.getD .null
  let home := (homeModule? environment name).map (fun n => .str n.toString) |>.getD .null
  let moduleMode := (environment.getModuleIdxFor? name).bind
    (fun index => environment.header.moduleData[index]?.map (·.isModule)) |>.getD false
  let publicInfo := publicEnvironment.bind (·.find? name)
  let publicFields := if moduleMode then [
      ("exported", toJson publicInfo.isSome),
      ("exposed_body", toJson <| (publicInfo.bind (·.value? (allowOpaque := true))).isSome),
      ("meta", toJson <| Lean.isMarkedMeta environment name)
    ] ++ (match information with
      | .thmInfo proof => [
          -- A diagnostic structural hash, not an authenticator. The audit
          -- receipt binds the entire private artifact containing this term.
          ("proof_term_hash", toJson (toString (hash proof.value))),
          ("proof_dependencies", namesJson <| directDependencies proof.value)
        ]
      | _ => []) else []
  pure <| .mkObj <| [
    ("name", nameJson name),
    ("name_text", .str name.toString),
    ("kind", .str (declarationKind information)),
    ("home_module", home),
    ("visibility", .str (visibility name)),
    ("level_params", .arr <| information.levelParams.toArray.map nameJson),
    ("type", expressionJson information.type),
    ("premises", .arr <| premisesJson 0 information.type),
    ("body", body),
    ("dependencies", .mkObj [
      ("type", namesJson typeDependencies),
      ("body", namesJson bodyDependencies),
      ("semantic", namesJson semanticDependencies),
      ("owned", namesJson ownedDependencies)
    ]),
    ("axioms", namesJson axioms),
    ("compiler", .mkObj [
      ("unsafe", toJson information.isUnsafe),
      ("partial", toJson information.isPartial),
      ("safety", safetyJson information),
      ("implemented_by", implementedBy),
      ("extern", toJson (Lean.getExternAttrData? environment name).isSome),
      ("compiler_lowering_of", loweringOf)
    ]),
    ("integrity_violations", .arr violations)
  ] ++ publicFields

private def importJson (imported : Import) : Json :=
  .mkObj [
    ("module", .str imported.module.toString),
    ("import_all", toJson imported.importAll),
    ("exported", toJson imported.isExported),
    ("meta", toJson imported.isMeta)
  ]

private def modulesJson (environment : Environment) (arguments : Arguments) : Json := Id.run do
  let mut entries : Array (String × Json) := #[]
  for index in [0:environment.header.moduleNames.size] do
    let moduleName := environment.header.moduleNames[index]!
    if arguments.checkClosure || isOwnedModule arguments.ownedPrefixes moduleName then
      let imports := environment.header.moduleData[index]?.map (fun data => data.imports) |>.getD #[]
      let moduleMode := environment.header.moduleData[index]?.map (·.isModule) |>.getD false
      let modeFields := if moduleMode then [("is_module", toJson true)] else []
      entries := entries.push (moduleName.toString, .mkObj <| [
        ("module", .str moduleName.toString),
        ("imports", .arr <| imports.map importJson)
      ] ++ modeFields)
  .arr <| (entries.qsort fun left right => left.1 < right.1).map Prod.snd

private unsafe def loadEnvironment (modules : Array Name) : IO Environment := do
  Lean.enableInitializersExecution
  Lean.importModules (loadExts := true) (level := .private)
    (modules.map fun module => ({ module, importAll := true } : Import)) {}

/-- Graph roots can aggregate tests of independent executables defining
`main`. Read the actual compiled headers, without merging those unrelated
constant tables. Declaration-bearing exports still load the private kernel
environment and the separate public environment. -/
private def compiledGraph (roots : Array Name) : IO (Json × Json) := do
  let mut seen : NameSet := {}
  let mut pending := roots
  let mut rows : Array (String × Json) := #[]
  let mut artifacts := []
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let path ← Lean.findOLean name
    let (data, _) ← Lean.readModuleData path
    for edge in data.imports do pending := pending.push edge.module
    let mode := if data.isModule then [("is_module", Json.bool true)] else []
    rows := rows.push (name.toString, Json.mkObj <| [
      ("module", .str name.toString), ("imports", .arr (data.imports.map importJson))] ++ mode)
    artifacts := (name.toString, Json.str path.toString) :: artifacts
  return (.arr ((rows.qsort fun a b => a.1 < b.1).map Prod.snd), Json.mkObj artifacts)

private unsafe def exportInventory (arguments : Arguments) : IO Json := do
  let header := [
    ("schema", Json.str "zpoon.integrity.lean-export.v1"),
    ("toolchain", Json.mkObj [("lean", .str Lean.versionString)]),
    ("requested_modules", Json.arr <| arguments.modules.map (fun name => .str name.toString)),
    ("owned_prefixes", Json.arr <| arguments.ownedPrefixes.map .str),
    ("dependency_modules", Json.arr <| (arguments.dependencyModules.toArray.map Name.toString).qsort (· < ·) |>.map .str)]
  if arguments.graphOnly then
    let (graph, artifacts) ← compiledGraph arguments.modules
    let library ← Lean.realPathNormalized (← Lean.getLibDir (← Lean.getBuildDir))
    return Json.mkObj <| header ++ [
      ("modules", graph), ("resolved_artifacts", artifacts), ("toolchain_lib", .str library.toString),
      ("declarations", .arr #[]), ("axiom_modules", Json.mkObj []), ("integrity_violations", .arr #[])]
  let environment ← loadEnvironment arguments.modules
  -- Import each owned module's public interface independently of the privileged
  -- closure. A private name's spelling alone does not determine its visibility.
  let publicModules :=
    (Array.range environment.header.moduleNames.size).filterMap fun index => do
      let name ← environment.header.moduleNames[index]?
      let data ← environment.header.moduleData[index]?
      if data.isModule && inventoriesDeclarations arguments name then some name else none
  let publicEnvironment ← if publicModules.isEmpty then pure none else
    some <$> Lean.importModules (level := .exported)
      (publicModules.map fun module => ({ module, isExported := true } : Import)) {}
  let constants : Array (Name × ConstantInfo) :=
    (environment.toKernelEnv.constants.fold (init := #[]) fun selected name info =>
      if isOwnedDeclaration environment arguments name then selected.push (name, info) else selected
    ).qsort fun (left, _) (right, _) => Name.lt left right
  let declarations ← constants.mapM fun (name, information) =>
    declarationJson environment publicEnvironment arguments name information
  let mut violations := #[]
  let mut seenAxioms : NameSet := {}
  let mut axiomModules := []
  for declaration in declarations do
    for item in (declaration.getObjValD "axioms").getArr?.toOption.getD #[] do
      let .str text := item | continue
      let name := text.toName
      unless seenAxioms.contains name do
        seenAxioms := seenAxioms.insert name
        if let some home := homeModule? environment name then
          axiomModules := (text, Json.str home.toString) :: axiomModules
    let name := Json.getObjValD declaration "name_text"
    let entries := Json.getObjValD declaration "integrity_violations"
    for entry in (Json.getArr? entries).toOption.getD #[] do
      violations := violations.push <| .mkObj [
        ("declaration", name),
        ("violation", entry)
      ]
  let closureFields ← if arguments.checkClosure then do
    let library ← Lean.realPathNormalized (← Lean.getLibDir (← Lean.getBuildDir))
    let artifacts ← environment.header.moduleNames.mapM fun name => do
      let path ← Lean.findOLean name
      pure (name.toString, Json.str path.toString)
    pure [("toolchain_lib", Json.str library.toString), ("resolved_artifacts", Json.mkObj artifacts.toList)]
  else pure []
  pure <| .mkObj <| header ++ [
    ("modules", modulesJson environment arguments),
    ("declarations", .arr declarations),
    ("axiom_modules", Json.mkObj axiomModules),
    ("integrity_violations", .arr violations)
  ] ++ closureFields

unsafe def main (arguments : List String) : IO Unit := do
  let parsed ← match parseArguments arguments with
    | .ok parsed => pure parsed
    | .error message => throw <| IO.userError s!"INTEGRITY_ARGUMENT_ERROR: {message}"
  IO.println (← exportInventory parsed).compress

end Zcash.Meta.IntegrityExport

public unsafe def main (args : List String) : IO Unit := Zcash.Meta.IntegrityExport.main args
