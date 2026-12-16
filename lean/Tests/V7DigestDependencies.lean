import Lean
import Lean.Util.CollectAxioms
import Zcash
import Zcash.Spec
import Zcash.Exec
import Zcash.Proofs
import Zcash.Transaction.Supported.Spec
import Zcash.Transaction.Supported.Exec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Transaction.Digest.V7.Proofs
import Zcash.Transaction.Digest.V7.ReconstructionProofs
import Zcash.Runtime.WireV7.DigestProbe

/-! This is an opt-in audit, not part of the stable Tests facade.  The import
closure and the kernel declaration closure are different checks: importing a
module is not evidence that a theorem actually uses its results. -/
namespace Tests.V7DigestDependencies
open Lean Elab Command

private def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do pending := pending.push dep
  return seen

private def home? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx]?

private def stableRoots : List Name := [
  `Zcash, `Zcash.Spec, `Zcash.Exec, `Zcash.Proofs,
  `Zcash.Transaction.Supported.Spec, `Zcash.Transaction.Supported.Exec,
  `Zcash.Validation.Historical.MixedBlockProjectionExec]

private def forbiddenStable : List Name := [
  `Zcash.Transaction.V7, `Zcash.Transaction.Digest.V7,
  `Zcash.Experimental, `Zcash.Runtime]

private def proofRoots : List Name := [
  `Zcash.Transaction.Digest.V7.construct_iff,
  `Zcash.Transaction.Digest.V7.concrete_iff,
  `Zcash.Transaction.Digest.V7.Ready.constructs,
  `Zcash.Transaction.Digest.V7.Computation.epoch,
  `Zcash.Transaction.Digest.V7.Computation.all_sites,
  `Zcash.Transaction.Digest.V7.Computation.resolved,
  `Zcash.Transaction.Digest.V7.Computation.authorization_change,
  `Zcash.Transaction.Digest.V7.CoinsMatch.changed_message,
  `Zcash.Transaction.Digest.V7.Meaning.request_injective,
  `Zcash.Transaction.Digest.V7.decode_iff,
  `Zcash.Transaction.Digest.V7.select_iff,
  `Zcash.Transaction.Digest.V7.select_all_inventory,
  `Zcash.Transaction.Digest.V7.transparent_inventory_source,
  `Zcash.Transaction.Digest.V7.sapling_inventory_source,
  `Zcash.Transaction.Digest.V7.protocol_inventory_source,
  `Zcash.Transaction.Digest.V7.Source.reconstruct,
  `Zcash.Transaction.Digest.V7.Source.effect_keys,
  `Zcash.Transaction.Digest.V7.Source.auth_keys,
  `Zcash.Transaction.Digest.V7.Staged.checked_association,
  `Zcash.Transaction.Digest.V7.Staged.checked_success_direct,
  `Zcash.Transaction.Digest.V7.runPlan_success_sound,
  `Zcash.Transaction.Digest.V7.construct_checked_sound,
  `Zcash.Transaction.Digest.V7.context_iff,
  `Zcash.Transaction.Digest.V7.runPlan_truthful,
  `Zcash.Transaction.Digest.V7.concretePlan_model,
  `Zcash.Primitives.Blake2b256.hash_eq_model]

private def executionRoots : List Name := [
  `Zcash.Runtime.WireV7.DigestProbe.run,
  `Zcash.Transaction.Digest.V7.construct,
  `Zcash.Transaction.Digest.V7.concrete,
  `Zcash.Transaction.Digest.V7.runPlan,
  `Zcash.Transaction.Digest.V7.Staged.checked,
  `Zcash.Transaction.Digest.V7.concreteExchange,
  `Zcash.Primitives.Blake2b256.Batch.check,
  `Zcash.Primitives.Blake2b256.hash]

private def forbiddenAuthority : List Name := [
  `Zcash.Validation, `Zcash.Chain, `Zcash.Network, `Zcash.Upgrades,
  `Zcash.Experimental.NU8.Fees]

private def forbiddenSpecModules : List Name := [
  `Zcash.Transaction.Digest.V7.Build, `Zcash.Transaction.Digest.V7.Staged,
  `Zcash.Transaction.Digest.V7.Exec, `Zcash.Primitives.Blake2b256.Exec,
  `Zcash.Primitives.Blake2b256.Batch.Exec]

private def requireClosure (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  unless (env.find? root).isSome do throwError "missing audit root {root}"
  let seen := closure env root
  for n in required do
    unless (env.find? n).isSome do throwError "missing required dependency {n}"
    unless seen.contains n do throwError "{root} omits dependency {n}"

private def auditAxioms (root : Name) : CommandElabM Unit := do
  for n in ← collectAxioms root do
    unless [``Classical.choice, ``propext, ``Quot.sound].contains n do
      throwError "{root} has unexpected axiom {n}"

run_cmd do
  let env ← getEnv
  -- Walk actual imported module edges separately from declaration usage.
  let mut indices : NameMap Nat := {}
  for i in [:env.header.moduleNames.size] do
    indices := indices.insert env.header.moduleNames[i]! i
  for root in stableRoots do
    let mut seen : NameSet := {}
    let mut pending := #[root]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      if forbiddenStable.any (fun ns => ns.isPrefixOf n) then
        throwError "stable module {root} imports protected module {n}"
      let some idx := indices.find? n | throwError "missing imported module {n}"
      let some data := env.header.moduleData[idx]? | throwError "missing import metadata for {n}"
      for edge in data.imports do pending := pending.push edge.module
    IO.println s!"digest-audit: stable {root}"

  for root in proofRoots do
    requireClosure env root []
    auditAxioms root
    IO.println s!"digest-audit: proof {root}"

  for root in executionRoots do
    requireClosure env root []
    auditAxioms root
    IO.println s!"digest-audit: executable {root}"

  -- These edges bind the public theorem to the source, selection, message
  -- refinement and concrete provider, not merely to similarly named modules.
  let endpoint := `Zcash.Transaction.Digest.V7.construct_iff
  for dep in [`Zcash.Transaction.Digest.V7.decode_iff,
      `Zcash.Transaction.Digest.V7.select_iff,
      `Zcash.Transaction.Digest.V7.Build.plan_fields,
      `Zcash.Transaction.Digest.V7.concretePlan_model] do
    requireClosure env endpoint [dep]
    IO.println s!"digest-audit: dependency {endpoint} -> {dep}"
  let fallible := `Zcash.Transaction.Digest.V7.construct_checked_sound
  for dep in [`Zcash.Transaction.Digest.V7.decode_iff,
      `Zcash.Transaction.Digest.V7.select_iff,
      `Zcash.Transaction.Digest.V7.Build.to_source,
      `Zcash.Transaction.Digest.V7.Meaning.Trees.realize,
      `Zcash.Transaction.Digest.V7.runPlan_success_sound,
      `Zcash.Transaction.Digest.V7.Staged.checked_success_direct,
      `Zcash.Transaction.Digest.V7.Staged.checked_association,
      `Zcash.Primitives.Blake2b256.Batch.check_truthful] do
    requireClosure env fallible [dep]
    IO.println s!"digest-audit: dependency {fallible} -> {dep}"
  let concrete := `Zcash.Transaction.Digest.V7.concrete_iff
  for dep in [`Zcash.Transaction.Digest.V7.construct_iff,
      `Zcash.Primitives.Blake2b256.ideal_hash_truthful,
      `Zcash.Primitives.Blake2b256.hash_eq_model] do
    requireClosure env concrete [dep]
    IO.println s!"digest-audit: dependency {concrete} -> {dep}"
  let construct := `Zcash.Transaction.Digest.V7.construct
  for dep in [`Zcash.Transaction.Digest.V7.decode,
      `Zcash.Transaction.Digest.V7.select,
      `Zcash.Transaction.Digest.V7.contextIndexed,
      `Zcash.Transaction.Digest.V7.Build.plan,
      `Zcash.Transaction.Digest.V7.runPlan,
      `Zcash.Transaction.Digest.V7.Staged.checked,
      `Zcash.Primitives.Blake2b256.Batch.check,
      `Zcash.Transaction.Digest.V7.concreteExchange,
      `Zcash.Primitives.Blake2b256.hash] do
    requireClosure env construct [dep]
    IO.println s!"digest-audit: dependency {construct} -> {dep}"
  let probe := `Zcash.Runtime.WireV7.DigestProbe.run
  requireClosure env probe [construct]
  IO.println s!"digest-audit: dependency {probe} -> {construct}"

  -- Protect the whole semantic module, including helpers and generated
  -- declarations, rather than a hand-picked subset of specification roots.
  let constants := env.toKernelEnv.constants.toList
  let mut specs := 0
  for (n, _) in constants do
    if home? env n == some `Zcash.Transaction.Digest.V7.Spec then
      specs := specs + 1
      for dep in (closure env n).toArray do
        if let some owner := home? env dep then
          if forbiddenSpecModules.contains owner then
            throwError "specification {n} reaches {dep} in {owner}"
  if specs == 0 then throwError "missing V7 specification declarations"
  IO.println "digest-audit: specification independence"

  -- These roots may consume the byte parsers and hash primitives, but must
  -- not acquire deployment, chain, validation or NU8 fee authority.
  for root in [construct, concrete, fallible] do
    for dep in (closure env root).toArray do
      if forbiddenAuthority.any (fun ns => ns.isPrefixOf dep) then
        throwError "{root} crosses authority boundary at {dep}"
    IO.println s!"digest-audit: authority {root}"

end Tests.V7DigestDependencies
