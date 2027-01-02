module

public import Zcash.Runtime.Historical.LocalOriginalDecision
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Validation.Historical.LocalStateExec
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open WorkerReplay WorkerPreparation WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

/-- After normalization, only service and association stops are possible.
An IO exception is not a typed authorizer refusal. -/
inductive ResidualFault : Failure → Prop where
  | resource : ResidualFault .resource
  | provider : ResidualFault .provider
  | deployment : ResidualFault .signatureDeployment
  | script : ResidualFault scriptAssociation
  | receipt : ResidualFault (.finish (.completion .receipt))

private def Safe (act : Transport α) : Prop :=
  ∀ ⦃s t f⦄, act.run s = .ok (.error f) t → ResidualFault f

private theorem thenSafe {act : Transport α} {next : α → Transport β}
    (first : Safe act) (rest : ∀ a, Safe (next a)) : Safe (act >>= next) := by
  intro s t f bad
  change (act >>= next) s = _ at bad
  rw [transport_bind_raw] at bad
  cases h : act.run s with
  | error => simp [EST.bind, h] at bad
  | ok r u =>
    cases r with
    | error err =>
      simp only [EST.bind, h, ExceptT.bindCont] at bad
      cases bad
      exact first h
    | ok a =>
      simp only [EST.bind, h, ExceptT.bindCont] at bad
      exact rest a bad

private theorem safePure (a : α) : Safe (pure a) := by intro s t f bad; cases bad

private theorem mapSafe {act : Transport α} (g : α → β) (h : Safe act) : Safe (g <$> act) :=
  thenSafe h (fun _ => safePure _)

private theorem pureThen {a : α} {next : α → Transport β} (h : Safe (next a)) :
    Safe ((pure a : Transport α) >>= next) := h

private theorem safeLift (act : IO α) : Safe (liftM act) := by
  intro s t f bad
  change EST.bind act _ s = _ at bad
  cases h : act s <;> simp only [EST.bind, h] at bad <;> cases bad

private theorem safeThrow {f} (h : ResidualFault f) : Safe (throw f : Transport α) := by
  intro s t g bad
  cases bad
  exact h

private theorem safeCapture (p job scope rows jobs) : Safe (ExceptT.mk (captureAttempt p job scope rows jobs)) := by
  intro s t f bad
  change EST.tryCatch (EST.bind (selectedCapture p job scope rows jobs) _) _ s = _ at bad
  cases read : selectedCapture p job scope rows jobs s with
  | ok => simp only [EST.tryCatch, EST.bind, read] at bad; cases bad
  | error =>
    simp only [EST.tryCatch, EST.bind, read] at bad
    split at bad <;> cases bad
    exact .resource

private theorem coreSafe {p : Providers} {scope proof mode signed job blake}
    (challenge : p.scriptChallenge = none) (selected : p.joinSplitSignatures = some mode)
    (normalized : MixedBlockValidation.localSignatureReceipts mode scope proof
      (externalJobs p.state (p.receiptMode.jobs scope)) = .ok signed) :
    Safe (authorizeCore p job blake scope proof) := by
  have rows : ∃ bound, signatureRows p scope proof (externalJobs p.state (p.receiptMode.jobs scope)) = .ok bound := by
    unfold signatureRows
    split
    · exact ⟨_,rfl⟩
    · rename_i m hm
      cases Option.some.inj (selected.symm.trans hm)
      split
      · rename_i failed; rw [normalized] at failed; cases failed
      · exact ⟨_,rfl⟩
  obtain ⟨bound, checked⟩ := rows
  unfold authorizeCore
  simp only [checked, challenge]
  apply thenSafe (safePure bound)
  intro _
  apply thenSafe (safeLift _)
  rintro (_|note)
  · exact safeThrow .resource
  apply thenSafe (safeLift _)
  rintro (_|sapling)
  · exact safeThrow .resource
  dsimp only
  split
  · apply thenSafe (safeCapture ..)
    intro capture
    apply thenSafe (safePure _)
    intro checkedRows
    split
    · exact thenSafe (safeThrow .script) (fun _ => thenSafe (safeLift _) (fun _ => safePure _))
    · exact thenSafe (safeLift _) (fun _ => safePure _)
  · exact safeThrow .provider

private theorem weaveError {slots rows e} (bad : LocalState.weave slots rows = .error e) :
    e.validation = .completion .receipt := by
  induction slots generalizing rows with
  | nil => cases rows <;> cases bad; rfl
  | cons slot slots ih =>
    have step {rs} {row : Zcash.Primitives.Historical.Receipt}
        (h : ((row :: ·) <$> LocalState.weave slots rs) = .error e) : e.validation = .completion .receipt := by
      cases eq : LocalState.weave slots rs with
      | error => rw [eq] at h; cases h; exact ih eq
      | ok => rw [eq] at h; cases h
    cases selected : slot.localResult with
    | some =>
      simp only [LocalState.weave, selected] at bad
      exact step bad
    | none =>
      cases rows with
      | nil => simp only [LocalState.weave, selected] at bad; cases bad; rfl
      | cons row rest =>
        simp only [LocalState.weave, selected] at bad
        split at bad
        · split at bad
          · exact step bad
          · split at bad <;> cases bad; rfl
        · cases bad; rfl

private theorem safeMaterialize (plan : LocalState.Plan) (produced : LocalState.Produced plan) rows :
    Safe (ExceptT.mk (pure ((plan.materialize produced rows).mapError (Failure.finish ∘ LocalState.Error.validation)))) := by
  unfold LocalState.Plan.materialize
  cases eq : LocalState.weave produced.slots rows with
  | ok => apply safePure
  | error e =>
    apply safeThrow
    change ResidualFault (.finish e.validation)
    rw [weaveError eq]
    exact .receipt

/-- Invert the issued backend itself. In particular a bad residual packet
cannot be mistaken for a failing consensus receipt. -/
theorem residualFault {p : Providers} {scope f} (enabled : p.state.enabled = true)
    (config : p.config.isNone = false) (owner : p.proofRoute.enabled = true)
    (challenge : p.scriptChallenge = none) (stop : AuthorizerStop p scope [] .residual f) : ResidualFault f := by
  cases stop with
  | residual built proof mode signed issued actual =>
    obtain ⟨prod,produced⟩ := built
    obtain ⟨base,rfl,core⟩ := backend_core issued
    rw [configuredCall] at actual
    suffices h : Safe ((withSelectedState p (withSproutGroth16 p base)).authorize scope []) from h actual
    simp only [withSelectedState, config, withState, enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      withSproutGroth16, owner, produced, proof, Except.mapError, core]
    apply thenSafe
    · unfold Providers.checkEra
      split
      · exact safeThrow .deployment
      · exact safePure _
    intro _
    apply thenSafe (safePure prod)
    intro producedRows
    apply thenSafe
    · apply pureThen
      exact thenSafe (mapSafe _ (coreSafe challenge mode signed)) (fun _ => safePure _)
    intro calls
    exact thenSafe (safeMaterialize _ _ _) (fun _ => safePure _)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
