import Zcash.Meta.IronwoodAudit

open Lean

private def entry := `Zcash.Chain.Historical.Ironwood.LocalAcceptance

/-- Root the logical and executable inventories at the opt-in public
specialization. The private import level observes the actual `no_expose`
finisher and branch bodies. Provider calls remain abstract here; the linked
historical workers and their residual calls are exercised separately. -/
unsafe def main : IO Unit := do
  enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private)
    #[{module := entry, importAll := true}] {}
  Core.CoreM.toIO' (Zcash.Meta.IronwoodAudit.exportClosure entry #[
    `Zcash.Validation.Historical.Ironwood.LocalDecision.check_iff,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Inventory.atJob,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.original,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.inputs,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.supported,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.formal,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.SignedByResidual,
    `Zcash.Validation.Historical.Ironwood.Finished.Source.actionSignatures,
    `Zcash.Validation.Historical.RedPallas.verifyPlan_eq,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site.localVerification,
    `Zcash.Validation.Historical.Ironwood.Finished.Source.authorizedActions,
    `Zcash.Validation.Historical.Ironwood.Finished.Source.ledgerDelta,
    `Zcash.Chain.Historical.Branch.validateLocalProofsM_steps,
    `Zcash.Chain.Historical.Branch.validateLocalProofsM_source,
    `Zcash.Chain.Historical.Branch.validateWithLocalIronwoodM_source,
    `Zcash.Chain.Historical.Branch.validateWithLocalAuthorizationM_completed,
    `Zcash.Chain.Historical.Branch.switchLocalProofs_history,
    `Zcash.Chain.Historical.Branch.localProofs_healthyAfterFailure,
    `Zcash.Chain.Historical.Branch.RetainedProofs.history,
    `Zcash.Chain.Historical.Selection.publishLocalIronwood,
    `Zcash.Chain.Historical.Selection.publishLocalAuthorization,
    `Zcash.Chain.Historical.Ironwood.localAlternatives,
    `Zcash.Chain.Historical.Ironwood.openLocalBundle,
    `Zcash.Chain.Historical.Ironwood.openFinishedBundle,
    `Zcash.Chain.Historical.Ironwood.LocalOpened.actionAt,
    `Zcash.Chain.Historical.Ironwood.LocalOpened.lifecycle,
    `Zcash.Chain.Historical.Ironwood.LocalOpened.lifecycleBalance,
    `Zcash.Chain.Historical.Ironwood.LocalOpened.originOrFailure] #[
    `Zcash.Chain.Historical.Branch.validateWithLocalIronwoodM,
    `Zcash.Chain.Historical.Branch.validateWithLocalAuthorizationM] #[
    `Zcash.Chain.Historical.Branch.validateLocalProofsM,
    `Zcash.Validation.Historical.Ironwood.finishLocalProofsM,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.run,
    `Zcash.Validation.Historical.Ironwood.LocalAuthorization.checkOccurrence,
    `Zcash.Validation.Historical.RedPallas.verifyPlan,
    `Zcash.Primitives.RedPallas.verify,
    `Zcash.Validation.Historical.Ironwood.LocalDecision.check,
    `Zcash.Validation.Historical.Ironwood.Local.check,
    mkPrivateNameCore `Zcash.Validation.Historical.MixedBlockValidationExec
      `Zcash.Validation.Historical.MixedBlockValidation.finishBoundM])
    {fileName := "IronwoodLocalAdoptionAudit", fileMap := default} {env}
