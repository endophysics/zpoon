module

import Lean

/-!
This exporter reads the compiled Lean environment.  The Python inventory check
uses it instead of inferring fields or constructors from source text.
-/

open Lean

namespace Zcash.Meta.HistoricalPrimitiveInventory

private def historicalPrimitives : Name := `Zcash.Primitives.Historical.HistoricalPrimitives
private def jobKind : Name := `Zcash.Primitives.Historical.JobKind

private def namesJson (names : Array Name) : Json :=
  .arr <| names.map fun name => .str name.toString

private def requiredStructure (environment : Environment) (name : Name) : IO StructureInfo :=
  match getStructureInfo? environment name with
  | some information => pure information
  | none => throw <| IO.userError s!"HISTORICAL_PRIMITIVE_EXPORT_MISSING_STRUCTURE: {name}"

private def requiredInductiveConstructors (environment : Environment) (name : Name) : IO (Array Name) :=
  match environment.find? name with
  | some (.inductInfo information) => pure information.ctors.toArray
  | _ => throw <| IO.userError s!"HISTORICAL_PRIMITIVE_EXPORT_MISSING_INDUCTIVE: {name}"

private def requiredDeclarations (environment : Environment) (names : Array Name) : IO Unit :=
  for name in names do
    if environment.find? name |>.isNone then
      throw <| IO.userError s!"HISTORICAL_PRIMITIVE_EXPORT_MISSING_DECLARATION: {name}"

private unsafe def loadEnvironment : IO Environment := do
  Lean.enableInitializersExecution
  Lean.importModules (loadExts := true) #[
    { module := `Zcash.Primitives.Historical, importAll := true }
  ] {}

unsafe def main (_ : List String) : IO Unit := do
  let environment ← loadEnvironment
  let primitives ← requiredStructure environment historicalPrimitives
  let jobs ← requiredInductiveConstructors environment jobKind
  let meanings := #[
    `Zcash.Primitives.Historical.FaithfulBlockProjection,
    `Zcash.Primitives.Historical.SourceHeaderPrimitive,
    `Zcash.Primitives.Historical.SourceNativeJobBinding,
    `Zcash.Primitives.Historical.SourceOrchardVerification,
    `Zcash.Primitives.Historical.SourceIronwoodVerification,
    `Zcash.Primitives.Historical.SourceOrchardSignatures,
    `Zcash.Primitives.Historical.SourceIronwoodSignatures,
    `Zcash.Primitives.Historical.SourceNativeJob
  ]
  requiredDeclarations environment meanings
  IO.println <| Json.compress <| Json.mkObj [
    ("schema", .str "zpoon.historical-primitive-export.v1"),
    ("toolchain", .mkObj [("lean", .str Lean.versionString)]),
    ("historical_primitives", .mkObj [
      ("name", .str historicalPrimitives.toString),
      ("fields", namesJson primitives.fieldNames)
    ]),
    ("job_kind", .mkObj [
      ("name", .str jobKind.toString),
      ("constructors", namesJson jobs)
    ]),
    ("meaning_symbols", namesJson meanings)
  ]

end Zcash.Meta.HistoricalPrimitiveInventory

public unsafe def main (args : List String) : IO Unit :=
  Zcash.Meta.HistoricalPrimitiveInventory.main args
