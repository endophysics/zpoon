module

import Lean
import Zcash.Meta.CompilerLowering
meta import Zcash.Meta.CompilerLowering

/-! Run `lake env python3 -B ../tools/pallas/inventory.py OUTPUT` from `lean/`
to audit the selected public entries and executable routes. Load private
artifacts, never just the public `.olean`. This exporter is not a library import. -/

open Lean

private def home (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i]!

private def ours (moduleName : Name) : Bool :=
  [`CompPoly, `CompElliptic, `Zcash].any (·.isPrefixOf moduleName)

private def primitiveRoots := [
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
  `Zcash.Primitives.Pallas.pointEquiv, `Zcash.Primitives.Pallas.coordinates_fromSW,
  `Zcash.Primitives.Pallas.encode, `Zcash.Primitives.Pallas.encode_eq,
  `Zcash.Primitives.Pallas.decode, `Zcash.Primitives.Pallas.decode_iff,
  `Zcash.Primitives.Pallas.decode_none_iff, `Zcash.Primitives.Pallas.decodeBytes,
  `Zcash.Primitives.Pallas.decodeBytes_iff, `Zcash.Primitives.Pallas.decodeBytes_encode,
  `Zcash.Primitives.Pallas.decodeField, `Zcash.Primitives.Pallas.decodeField_iff,
  `Zcash.Primitives.Pallas.card_eq, `Zcash.Primitives.Pallas.group, `Zcash.Primitives.Pallas.laws,
  `Zcash.Primitives.Pallas.toSW_scaleInt, `Zcash.Primitives.Pallas.toSW_scaleBits,
  `Zcash.Primitives.Pallas.protocolBases_iff, `Zcash.Primitives.Pallas.bindingKey,
  `Zcash.Primitives.Pallas.bindingKey_eq, `Zcash.Primitives.Pallas.bindingKey_spec,
  `Zcash.Primitives.Pallas.bindingKey_perm, `Zcash.Primitives.Pallas.bindingKeyBytes_encode,
  `Zcash.Primitives.Pallas.bindingKeyBytes, `Zcash.Primitives.Pallas.addBytes,
  `Zcash.Primitives.Pallas.scaleBytes]

private def realizationRoots := [
  `Zcash.Validation.Historical.Pallas.Realization, `Zcash.Validation.Historical.Pallas.decoder,
  `Zcash.Validation.Historical.Pallas.faithful, `Zcash.Validation.Historical.Pallas.refused,
  `Zcash.Validation.Historical.Pallas.realization]

private def runtimeRoots := [
  `Zcash.Primitives.Pallas.decode, `Zcash.Primitives.Pallas.group,
  `CompElliptic.Fields.TonelliShanks.sqrt?, `CompElliptic.CurveForms.ShortWeierstrass.add,
  `CompElliptic.binNsmul]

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
  let mut bodies : NameSet := {}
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
      IO.println s!"LOWERING\t{n}\t{source}\textern={ext}\timplemented_by={redirect}\tcsimp={simplification.map (·.toDeclName)}\tproof={simplification.map (·.thmName)}"
    if let some target := redirect then pending := pending.push target
    if let some rule := simplification then
      checkAxioms env rule.thmName
      pending := pending.push rule.toDeclName
    if info.isTheorem then continue
    if let some body := info.value? (allowOpaque := true) then
      if localDecl then
        if body.hasSorry then throw (IO.userError s!"admission in {n}")
        bodies := bodies.insert n
        IO.println s!"BODY\t{n}\t{source}\t{info.type.hash}\t{body.hash}"
      pending := pending ++ body.getUsedConstants
  -- The byte-to-point worker is not a point decoder or scalar multiplier.
  let generator := entry == `Zcash.Runtime.Pallas.GroupHash
  for n in required ++ (if generator then [] else runtimeRoots) do
    unless bodies.contains n do throw (IO.userError s!"unreachable body from {entry}: {n}")
  unless generator do
    let recover := mkPrivateNameCore `Zcash.Primitives.Pallas.Decode `Zcash.Primitives.Pallas.recover
    unless bodies.contains recover do
      throw (IO.userError s!"private decoder dependency missing from {entry}: {recover}")
  IO.println s!"DONE\t{entry}\t{seen.toArray.size}"

public unsafe def main (args : List String) : IO Unit := do
  let moduleName :: mode :: extra := args | throw (IO.userError "expected MODULE MODE [ROOT ...]")
  let entry := moduleName.toName
  unless mode == "--worker" || mode == "--public" || mode == "--primitives" ||
      (mode == "--chain" && !extra.isEmpty) ||
      (mode == "--refinement" &&
        [`Zcash.Runtime.NU8RedPallasProofs, `Zcash.Runtime.NU8ProtocolSinsemillaProofs].contains entry) do
    throw (IO.userError s!"invalid audit mode or roots: {mode}")
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private)
    #[{module := entry, importAll := true}] {}
  for m in env.header.moduleNames do
    if (`Tests).isPrefixOf m then throw (IO.userError s!"test dependency: {m}")
    if mode != "--worker" && mode != "--refinement" && (`Zcash.Runtime).isPrefixOf m then
      throw (IO.userError s!"public runtime dependency: {m}")
    if mode == "--primitives" && (`Zcash.Validation.Historical).isPrefixOf m then
      throw (IO.userError s!"primitive historical validation dependency: {m}")
    IO.println s!"MODULE\t{m}"
  if mode == "--worker" then
    -- A separate reachability walk: a library export cannot satisfy this check.
    runtime env entry [`main] (`main :: extra.map String.toName)
  else
    let names := primitiveRoots ++ (if mode == "--public" then realizationRoots else []) ++ extra.map String.toName
    for n in names do checkAxioms env n
    runtime env entry names []
