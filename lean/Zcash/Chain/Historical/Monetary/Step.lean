module

public import Zcash.Chain.Historical.Monetary.Cut
public import Zcash.Chain.Historical.Monetary.OpeningStep
import all Zcash.Network.Historical

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch
open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Validation.Historical

/-- The neutral edge has one ordered witness batch and one actual installed
result. Action/Sapling readback and occurrence-safe consumption are each
supplied by the opening adapters; a balance agreement is not a premise. -/
structure Step (edge : Edge) (inventory : Inventory) (batch : Batch) : Prop where
  installation : Installation edge
  era : ActionEra edge.result.prepared
  saplingDelta : edge.after.sapling.valueBalance = edge.before.sapling.valueBalance + batch.delta .sapling
  orchardDelta : edge.after.orchard.valueBalance = edge.before.orchard.valueBalance + batch.delta .orchard
  ironwoodDelta : edge.after.ironwood.valueBalance = edge.before.ironwood.valueBalance + batch.delta .ironwood
  consumption : inventory.Step batch
  tracked : InventoryTracked edge.after (inventory.advance batch)
  nullifiers : ParentNullifiers edge.after

theorem Step.agreement {edge inventory batch} (step : Step edge inventory batch)
    (prior : inventory.Valid) :
    PoolAgreement edge.before inventory edge.after (inventory.advance batch)
      (skippedOutputValue edge.result.commitments.projection.block) := by
  have h := step.installation
  have s := step.consumption.value_change prior .sapling
  have o := step.consumption.value_change prior .orchard
  have i := step.consumption.value_change prior .ironwood
  have hs := step.saplingDelta
  have ho := step.orchardDelta
  have hi := step.ironwoodDelta
  exact ⟨transparent_step h.binding h.fold h.fresh h.completed, by omega, by omega, by omega⟩

theorem Installation.frozen_ofNu7 {edge : Edge} (step : Installation edge)
    (era : edge.result.prepared.era = .nu7) :
    SproutFrozen edge.result.commitments.projection.block :=
  SproutFrozen.ofNu7 (era ▸ step.admission)

theorem Installation.frozenBalance {edge : Edge} (step : Installation edge)
    (frozen : SproutFrozen edge.result.commitments.projection.block) :
    edge.after.sprout.valueBalance = edge.before.sprout.valueBalance :=
  (frozen.installed step.binding.1 step.fold step.completed).1

/-- The public-reservoir projection includes the same stored reserve delta
and coinbase claim used by source accounting. The public Sprout delta is
counted once; the opened result replaces it with the note inventory. -/
theorem Step.conservation {edge inventory batch} (step : Step edge inventory batch)
    (prior : inventory.Valid) :
    assetValue edge.after (inventory.advance batch) +
      skippedOutputValue edge.result.commitments.projection.block + claimLoss edge =
      assetValue edge.before inventory + scheduledIssuance edge.before edge.after +
        seedCredit edge.before edge.after := by
  have deficit := (step.agreement prior).deficit
  have ledger := step.installation.ledger
  unfold ledgerDeficit at deficit
  omega

theorem Step.burn_nonneg {edge inventory batch} (step : Step edge inventory batch) :
    0 ≤ skippedOutputValue edge.result.commitments.projection.block :=
  skippedOutputValue_nonneg step.installation.transactions

/-- A source-selected NU6.3 or NU7 successor has already activated NU6.
This does not use a supplied exact-claim or zero-loss assumption. -/
theorem Step.nu6Active {edge inventory batch} (step : Step edge inventory batch) :
    sourceActiveAt edge.before.profile.consensus.activations.nu6 (edge.before.height + 1) = true := by
  let c := edge.before.profile.consensus
  let h := edge.before.height + 1
  have selected : sourceEraAt c h = some edge.result.prepared.era := step.installation.admission.eraSelected
  have valid : validActivations c.activations = true := by
    cases v : validActivations c.activations with
    | false => simp [sourceEraAt, v] at selected
    | true => rfl
  have selected63 : activeAt c.activations.nu6_3 h = true := by
    rcases step.era with e | e
    · exact eraAt_nu6_3_active c h (by rw [eraAt_matches_source, selected, e])
    · have nu7 : sourceActiveAt c.activations.nu7 h = true := by
        by_cases no8 : sourceActiveAt c.activations.nu8 h = true
        · simp [sourceEraAt, no8] at selected
        · have no8' : sourceActiveAt c.activations.nu8 h = false := Bool.eq_false_of_not_eq_true no8
          cases activate : sourceActiveAt c.activations.nu7 h with
          | true => rfl
          | false =>
            simp only [sourceEraAt, valid, no8', activate, e, Bool.not_true, Bool.false_eq_true,
              ite_false, List.foldr, Option.some.injEq] at selected
            repeat' (first | contradiction | split at selected)
      have nu7' : activeAt c.activations.nu7 h = true := by
        cases a : c.activations.nu7
        · simp [a, sourceActiveAt] at nu7
        · simpa [a, sourceActiveAt, activeAt] using nu7
      cases before : activeAt c.activations.nu6_3 h with
      | true => rfl
      | false => rw [notActiveNu7_of_notActiveNu63 _ _ valid before] at nu7'; contradiction
  have selected62 : activeAt c.activations.nu6_2 h = true := by
    cases before : activeAt c.activations.nu6_2 h with
    | true => rfl
    | false => rw [notActiveNu63_of_notActiveNu62 _ _ valid before] at selected63; contradiction
  cases cutoff : c.activations.nu6_2 with
  | none => simp [activeAt, cutoff] at selected62
  | some stop =>
    cases nu5 : c.activations.nu5 <;> cases nu6 : c.activations.nu6 <;>
      cases nu61 : c.activations.nu6_1 <;>
      simp [validActivations, cutoff, nu5, nu6, nu61] at valid
    simp [activeAt, cutoff] at selected62
    simp [sourceActiveAt]
    omega

theorem Step.loss_zero {edge inventory batch} (step : Step edge inventory batch) : claimLoss edge = 0 :=
  step.installation.issued.2.1 step.nu6Active

end Zcash.Chain.Historical.Monetary
