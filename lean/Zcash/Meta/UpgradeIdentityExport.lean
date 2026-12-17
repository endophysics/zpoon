module

import Lean
import Zcash.Network.Public
meta import Zcash.Network.Public

/-!
This exporter discovers the constructors in the compiled `Zcash.Network.Upgrade`
inductive declaration.  It does not keep a parallel constructor list: each
catalog field is evaluated from the corresponding modeled constructor.
-/

open Lean

namespace Zcash.Meta.UpgradeIdentityExport

private structure Identity where
  constructor : String
  label : String
  code : Nat
  phase : String

private def unqualifiedConstructor (name : Name) : Except String String :=
  let constructorPrefix := "Zcash.Network.Upgrade."
  let text := name.toString
  if text.startsWith constructorPrefix then
    let result := (text.drop constructorPrefix.length).toString
    if result.isEmpty || result.contains '.' then
      .error s!"unexpected Upgrade constructor name: {text}"
    else
      .ok result
  else
    .error s!"constructor is outside Zcash.Network.Upgrade: {text}"

private def constructors (environment : Environment) : Except String (List Name) :=
  match environment.find? ``Zcash.Network.Upgrade with
  | some (.inductInfo information) => .ok information.ctors
  | some _ => .error "Zcash.Network.Upgrade is not an inductive declaration"
  | none => .error "missing Zcash.Network.Upgrade declaration"

private unsafe def evaluate {α : Type}
    (environment : Environment) (expectedType value : Expr) : IO α := do
  let (result, _, _) ← (Lean.Meta.evalExpr α expectedType value).toIO
    { fileName := "Zcash.Meta.UpgradeIdentityExport", fileMap := default }
    { env := environment }
  pure result

private unsafe def identity (environment : Environment) (constructor : Name) : IO Identity := do
  let constructor ← match unqualifiedConstructor constructor with
    | .ok value => pure value
    | .error message => throw <| IO.userError message
  let constructorName := ("Zcash.Network.Upgrade." ++ constructor).toName
  let value := mkConst constructorName
  let code : UInt32 ← evaluate environment (mkConst ``UInt32)
    (mkApp (mkConst ``Zcash.Network.Upgrade.code) value)
  let label : String ← evaluate environment (mkConst ``String)
    (mkApp (mkConst ``Zcash.Network.Upgrade.catalogLabel) value)
  let phase : String ← evaluate environment (mkConst ``String)
    (mkApp (mkConst ``Zcash.Network.Upgrade.catalogPhase) value)
  pure { constructor, label, code := code.toNat, phase }

private def validate (identities : Array Identity) : Except String Unit := do
  if identities.isEmpty then
    .error "Zcash.Network.Upgrade has no constructors"
  let mut constructors : List String := []
  let mut labels : List String := []
  let mut codes : List Nat := []
  for identity in identities do
    if identity.constructor.isEmpty || identity.label.isEmpty || identity.phase.isEmpty then
      .error "an Upgrade identity has an empty catalog field"
    if constructors.contains identity.constructor then
      .error s!"duplicate Upgrade constructor identity: {identity.constructor}"
    if labels.contains identity.label then
      .error s!"duplicate Upgrade catalog label: {identity.label}"
    if codes.contains identity.code then
      .error s!"duplicate Upgrade catalog code: {identity.code}"
    constructors := identity.constructor :: constructors
    labels := identity.label :: labels
    codes := identity.code :: codes

private def json (identity : Identity) : Json :=
  .mkObj [
    ("constructor", .str identity.constructor),
    ("label", .str identity.label),
    ("code", toJson identity.code),
    ("phase", .str identity.phase)
  ]

private unsafe def loadEnvironment : IO Environment := do
  Lean.enableInitializersExecution
  Lean.importModules (loadExts := true)
    #[{ module := `Zcash.Network.Public, importAll := true }] {}

private unsafe def exportIdentities : IO Json := do
  let environment ← loadEnvironment
  let constructorNames ← match constructors environment with
    | .ok values => pure values
    | .error message => throw <| IO.userError message
  let identities ← constructorNames.toArray.mapM (identity environment)
  let identities := identities.qsort fun left right => left.code < right.code
  match validate identities with
  | .ok () => pure <| .mkObj [
      ("schema", .str "zpoon.upgrade-identities.lean-export.v1"),
      ("declaration", .str "Zcash.Network.Upgrade"),
      ("rows", .arr <| identities.map json)
    ]
  | .error message => throw <| IO.userError message

unsafe def main (_ : List String) : IO Unit := do
  IO.println (← exportIdentities).compress

end Zcash.Meta.UpgradeIdentityExport

public unsafe def main (arguments : List String) : IO Unit :=
  Zcash.Meta.UpgradeIdentityExport.main arguments
