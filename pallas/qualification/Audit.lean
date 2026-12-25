module

import Lean
import Zcash.Meta.CompilerLowering
meta import Zcash.Meta.CompilerLowering

/-! Run with `lake env lean --run qualification/Audit.lean MODULE [EXTRA_ROOT ...]`.
Like the library integrity exporter, load private artifacts, never just the
public `.olean`. This program is not imported by the realization. -/

open Lean

private def home (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i]!

private def ours (moduleName : Name) : Bool :=
  [`ZpoonPallas, `ZpoonPallasNU8, `CompPoly, `CompElliptic, `Zcash].any (·.isPrefixOf moduleName)

private def roots := [
  `CompElliptic.Fields.Pasta.PALLAS_BASE_is_prime,
  `CompElliptic.Fields.Pasta.PALLAS_SCALAR_is_prime,
  `CompElliptic.Fields.Pasta.pallasBasePart, `CompElliptic.Fields.Pasta.pallasBase,
  `CompElliptic.Fields.TonelliShanks.sqrt?, `CompElliptic.Fields.TonelliShanks.sqrt?_mul_self,
  `CompElliptic.Fields.TonelliShanks.sqrt?_isSome_of_isSquare,
  `CompElliptic.Curves.Pasta.Pallas.curve, `CompElliptic.Curves.Pasta.Pallas.no_onCurve_x_zero,
  `CompElliptic.Curves.Pasta.Pallas.no_onCurve_y_zero, `CompElliptic.toBytes,
  `CompElliptic.CurveForms.ShortWeierstrass.add_assoc,
  `CompElliptic.CurveForms.ShortWeierstrass.coords_nsmul,
  `CompElliptic.CurveOrder.card_eq_of_prime_witness_of_card_lt_two_mul,
  `ZpoonPallas.pointEquiv, `ZpoonPallas.coordinates_fromSW, `ZpoonPallas.encode_eq,
  `ZpoonPallas.decode_iff, `ZpoonPallas.faithful, `ZpoonPallas.refused,
  `ZpoonPallas.decodeBytes_iff, `ZpoonPallas.decodeField_iff, `ZpoonPallas.card_eq,
  `ZpoonPallas.laws, `ZpoonPallas.toSW_scaleInt, `ZpoonPallas.toSW_scaleBits,
  `ZpoonPallas.protocolBases_iff, `ZpoonPallas.bindingKey_spec, `ZpoonPallas.bindingKey_perm,
  `ZpoonPallas.bindingKeyBytes_encode, `ZpoonPallas.realization, `ZpoonPallas.bindingKeyBytes,
  `ZpoonPallas.addBytes, `ZpoonPallas.scaleBytes]

private def checkAxioms (env : Environment) (n : Name) : IO Unit := do
  let some info := env.find? n | throw (IO.userError s!"missing root: {n}")
  let axs ← Core.CoreM.toIO' (collectAxioms n) { fileName := "Audit", fileMap := default } {env}
  for ax in axs do
    unless [``Classical.choice, ``propext, ``Quot.sound].contains ax do
      throw (IO.userError s!"unapproved axiom {ax} reached from {n}")
  IO.println s!"ROOT\t{n}\t{home env n}\t{info.type.hash}\t{axs.qsort Name.lt}"

/-- Conservative body reachability: inspect both original and substituted code,
    including erased arguments. Do not follow a theorem as executable code. -/
private def runtime (env : Environment) (entry : Name) (starts required : List Name) : IO Unit := do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut seen : NameSet := {}
  let mut pending := starts.toArray
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw (IO.userError s!"missing body dependency: {n}")
    let source := home env n
    let localDecl := ours source || source == entry
    let redirect := Compiler.getImplementedBy? env n
    let ext := (getExternAttrData? env n).isSome
    let simplification := csimp.find? n
    if localDecl && (Zcash.Meta.unreviewedRuntime env n info || simplification.isSome) then
      throw (IO.userError s!"unreviewed runtime override: {source}:{n}")
    if redirect.isSome || ext || simplification.isSome then
      IO.println s!"LOWERING\t{n}\t{source}\textern={ext}\timplemented_by={redirect}\tcsimp={simplification.map (·.toDeclName)}"
    if let some target := redirect then pending := pending.push target
    if let some rule := simplification then
      checkAxioms env rule.thmName
      pending := pending.push rule.toDeclName
    if info.isTheorem then continue
    if let some body := info.value? (allowOpaque := true) then
      if localDecl then
        if body.hasSorry then throw (IO.userError s!"admission in {n}")
        IO.println s!"BODY\t{n}\t{source}\t{info.type.hash}\t{body.hash}"
      pending := pending ++ body.getUsedConstants
  for n in required ++ [`ZpoonPallas.decode, `ZpoonPallas.group, `CompElliptic.Fields.TonelliShanks.sqrt?,
            `CompElliptic.CurveForms.ShortWeierstrass.add, `CompElliptic.binNsmul] do
    unless seen.contains n do throw (IO.userError s!"unreachable from {entry}: {n}")
  IO.println s!"DONE\t{entry}\t{seen.toArray.size}"

public unsafe def main (args : List String) : IO Unit := do
  let moduleName :: extra := args | throw (IO.userError "missing module")
  let entry := moduleName.toName
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private)
    #[{module := entry, importAll := true}] {}
  for m in env.header.moduleNames do
    if (`Tests).isPrefixOf m then throw (IO.userError s!"test dependency: {m}")
    IO.println s!"MODULE\t{m}"
  match extra with
  | "--worker" :: required =>
    -- A separate reachability walk: a library export cannot satisfy this check.
    runtime env entry [`main] (required.map String.toName)
  | _ =>
    let names := roots ++ extra.map String.toName
    for n in names do checkAxioms env n
    runtime env entry names []
