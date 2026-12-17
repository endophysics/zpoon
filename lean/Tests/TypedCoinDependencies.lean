import Lean
import Lean.Util.CollectAxioms
import Zcash.Experimental.NU8
import Zcash.Runtime.TypedCoinProbe

/-! Check actual kernel use, independently of the catalog's module import policy.
The ordinary stable facades are also checked in the preserved digest audit. -/
namespace Tests.TypedCoinDependencies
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
  for root in [
    `Zcash.Experimental.NU8.Coins.readFrame_iff,
    `Zcash.Experimental.NU8.Coins.digestPoint_wire,
    `Zcash.Experimental.NU8.Coins.Original.modern_epoch,
    `Zcash.Experimental.NU8.Coins.load_iff,
    `Zcash.Experimental.NU8.Coins.Imported.lookup,
    `Zcash.Experimental.NU8.Coins.Imported.valid,
    `Zcash.Experimental.NU8.Coins.consume_iff,
    `Zcash.Experimental.NU8.Coins.install_iff,
    `Zcash.Experimental.NU8.Coins.walk_iff,
    `Zcash.Experimental.NU8.Coins.creations_iff,
    `Zcash.Experimental.NU8.Coins.Aligned.index,
    `Zcash.Experimental.NU8.Coins.Consumption.wasLive,
    `Zcash.Experimental.NU8.Coins.Consumption.remaining,
    `Zcash.Experimental.NU8.Coins.Consumption.unique,
    `Zcash.Experimental.NU8.Coins.Installation.lookup,
    `Zcash.Experimental.NU8.Coins.Walk.inventory,
    `Zcash.Experimental.NU8.Coins.Walk.coverage,
    `Zcash.Experimental.NU8.Coins.aligned_coinsMatch,
    `Zcash.Experimental.NU8.Coins.signing_fidelity,
    `Zcash.Experimental.NU8.Coins.spent_partition_length,
    `Zcash.Experimental.NU8.Coins.sign_iff,
    `Zcash.Experimental.NU8.Coins.signed_original,
    `Zcash.Experimental.NU8.Coins.assess_iff,
    `Zcash.Experimental.NU8.Coins.legacy_readback_subset,
    `Zcash.Experimental.NU8.Coins.legacyResolved_subset_iff,
    `Zcash.Experimental.NU8.Coins.modern_equal_gross,
    `Zcash.Experimental.NU8.Coins.submit_iff,
    `Zcash.Experimental.NU8.Coins.submit_inventory,
    `Zcash.Experimental.NU8.Coins.submit_no_self,
    `Zcash.Experimental.NU8.Coins.submit_modern,
    `Zcash.Experimental.NU8.Coins.submit_legacy,
    `Zcash.Experimental.NU8.Coins.public_accounting,
    `Zcash.Experimental.NU8.Coins.compose,
    `Zcash.Experimental.NU8.Coins.failure_preserves,
    `Zcash.Experimental.NU8.Coins.embedLegacy_injective,
    `Zcash.Experimental.NU8.Coins.load_legacy,
    `Zcash.Experimental.NU8.Coins.load_certified,
    `Zcash.Experimental.NU8.Coins.CertifiedImport.original_entries,
    `Zcash.Experimental.NU8.Coins.submit_certified,
    `Zcash.Experimental.NU8.Coins.SourceResolvedInputs.toTyped,
    `Zcash.Runtime.TypedCoinProbe.run] do
    requireClosure env root []
    auditAxioms root
    IO.println s!"typed-coins: audited {root}"
  let edges : List (Name × List Name) := [
    (`Zcash.Experimental.NU8.Coins.load_legacy, [
    `Zcash.Experimental.NU8.Coins.load_iff,
    `Zcash.Experimental.NU8.Coins.Imported.lookup,
    `Zcash.Experimental.NU8.Coins.legacyEntries,
    `Zcash.Experimental.NU8.Coins.embedLegacy,
    `Zcash.Validation.Historical.SourceTransactionFormat,
    `Zcash.Upgrades.Historical.sourceEraAt,
    `Zcash.Validation.Historical.UtxoProvenance.CreatedBy]),
    (`Zcash.Experimental.NU8.Coins.load_certified, [
    `Zcash.Experimental.NU8.Coins.load_legacy,
    `Zcash.Validation.Historical.UtxoProvenance.CertifiedParent.original_inventory,
    `Zcash.Experimental.NU8.Coins.CertifiedImport]),
    (`Zcash.Experimental.NU8.Coins.submit_iff, [
    `Zcash.Experimental.NU8.Coins.walk_iff,
    `Zcash.Experimental.NU8.Coins.readFrame_iff,
    `Zcash.Experimental.NU8.Coins.load_iff,
    `Zcash.Experimental.NU8.Coins.signRows_iff,
    `Zcash.Experimental.NU8.Coins.assess_iff,
    `Zcash.Experimental.NU8.Fees.selectFunding_iff]),
    (`Zcash.Experimental.NU8.Coins.submit_inventory, [
    `Zcash.Experimental.NU8.Coins.Walk.inventory,
    `Zcash.Experimental.NU8.Coins.Installation.lookup,
    `Zcash.Experimental.NU8.Coins.Consumption.unique,
    `Zcash.Experimental.NU8.Coins.Consumption.wasLive]),
    (`Zcash.Experimental.NU8.Coins.submit_certified, [
    `Zcash.Experimental.NU8.Coins.submit_inventory,
    `Zcash.Experimental.NU8.Coins.CertifiedImport.original_entries]),
    (`Zcash.Experimental.NU8.Coins.submit_modern, [
    `Zcash.Experimental.NU8.Coins.signed_original,
    `Zcash.Experimental.NU8.Coins.aligned_coinsMatch,
    `Zcash.Experimental.NU8.Coins.signing_fidelity,
    `Zcash.Transaction.Digest.V7.Computation.resolved,
    `Zcash.Transaction.Digest.V7.concrete_iff,
    `Zcash.Experimental.NU8.Coins.EconomicReadback.transparent]),
    (`Zcash.Experimental.NU8.Coins.submit_legacy, [
    `Zcash.Experimental.NU8.Coins.Original.legacy,
    `Zcash.Experimental.NU8.Coins.previousCoins_iff,
    `Zcash.Experimental.NU8.Coins.EconomicReadback.transparent]),
    (`Zcash.Experimental.NU8.Coins.public_accounting, [
    `Zcash.Experimental.NU8.Coins.modern_balance,
    `Zcash.Experimental.NU8.Fees.LegacyAmounts.cancel,
    `Zcash.Experimental.NU8.Fees.ReserveSource.equations,
    `Zcash.Experimental.NU8.Coins.settlement_transfer]),
    (`Zcash.Experimental.NU8.Coins.compose, [
    `Zcash.Experimental.NU8.Coins.public_accounting,
    `Zcash.Experimental.NU8.Coins.EconomicPoolSteps.sum]),
    (`Zcash.Runtime.TypedCoinProbe.run, [
    `Zcash.Experimental.NU8.Coins.submit,
    `Zcash.Experimental.NU8.Coins.load,
    `Zcash.Experimental.NU8.Coins.LocalEntry,
    `Zcash.Experimental.NU8.Coins.walk,
    `Zcash.Experimental.NU8.Coins.consume,
    `Zcash.Experimental.NU8.Coins.install,
    `Zcash.Experimental.NU8.Coins.readFrame,
    `Zcash.Experimental.NU8.Coins.sign,
    `Zcash.Experimental.NU8.Coins.signCached,
    `Zcash.Experimental.NU8.Coins.assess,
    `Zcash.Experimental.NU8.Coins.legacyResolved,
    `Zcash.Experimental.NU8.Coins.modernFlows,
    `Zcash.Transaction.Identity.V5.digest,
    `Zcash.Transaction.Identity.V6.digest,
    `Zcash.Transaction.Digest.V7.concrete,
    `Zcash.Primitives.Blake2b256.hash])]
  for (root, required) in edges do
    requireClosure env root required
    for dep in required do IO.println s!"typed-coins: {root} -> {dep}"
  let excluded := [`Zcash.Experimental.NU8.Coins.Exec, `Zcash.Experimental.NU8.Coins.FrameExec,
    `Zcash.Experimental.NU8.Coins.InventoryExec, `Zcash.Experimental.NU8.Coins.SigningExec,
    `Zcash.Experimental.NU8.Coins.EconomicsExec, `Zcash.Runtime]
  for owner in [`Zcash.Experimental.NU8.Coins.FrameSpec, `Zcash.Experimental.NU8.Coins.InventorySpec,
      `Zcash.Experimental.NU8.Coins.EconomicsSpec] do
    let mut found := false
    for (name, _) in env.toKernelEnv.constants.toList do
      if home? env name != some owner then continue
      found := true
      for dep in (closure env name).toArray do
        if let some origin := home? env dep then
          if excluded.any (·.isPrefixOf origin) then throwError "{name} depends on {dep}"
    unless found do throwError "no declarations for {owner}"
    IO.println s!"typed-coins: independent {owner}"

end Tests.TypedCoinDependencies
