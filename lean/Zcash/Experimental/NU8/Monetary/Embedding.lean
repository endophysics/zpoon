module

public import Zcash.Experimental.NU8.Monetary.Transparent
public import Zcash.Chain.Historical.Monetary.Transparent

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary
open Zcash.Chain.Historical Zcash.Validation.Historical
open Zcash.Accounting.Historical

abbrev historicalCoinValue := Zcash.Chain.Historical.Monetary.utxoValue

/-- Canonical lift of arbitrary old UTXOs, including immature coins and coins
whose spending conditions are not currently satisfied. -/
theorem typedCoinValue_embed (old : State) : typedCoinValue (Acceptance.embed old) = historicalCoinValue old := by
  change typedEntriesValue (Coins.legacyEntries old.utxos) = utxoTableValue old.utxos
  rw [typedEntriesValue_eq_sum, utxoTableValue_eq_sum]
  simp only [Coins.legacyEntries, List.map_map]
  rfl

theorem embed_legacy_only (old : State) :
    ∀ e ∈ (Acceptance.embed old).entries, e.2.payload.kind = .legacy :=
  (Acceptance.embed_exact old).noPQ

theorem embed_entries (old : State) (k : Zcash.Types.OutPoint) (c : Coins.Coin) :
    (k,c) ∈ (Acceptance.embed old).entries ↔
      ∃ u, old.utxos[k]? = some u ∧ Coins.embedLegacy u = c :=
  (Acceptance.embed_exact old).entries k c

/-- The actual pool structures are carried unchanged, not only their
balances; all positions, frontiers and nullifiers follow by projection. -/
theorem embed_pools (old : State) :
    (Acceptance.embed old).sprout = old.sprout ∧
    (Acceptance.embed old).sapling = old.sapling ∧
    (Acceptance.embed old).orchard = old.orchard ∧
    (Acceptance.embed old).ironwood = old.ironwood :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem transparentDiscrepancy_embed (old : State) :
    transparentDiscrepancy (Acceptance.embed old) =
      Zcash.Chain.Historical.Monetary.transparentCutDiscrepancy old := by
  unfold transparentDiscrepancy Zcash.Chain.Historical.Monetary.transparentCutDiscrepancy
  rw [typedCoinValue_embed]; rfl

/-- Economics over the original historical object, even when decoding its
canonical UTXO entries builds a different representation of the same map. -/
structure EmbeddedActivation (old : State) : Prop where
  embedding : Acceptance.Embedding old (Acceptance.embed old)
  balances : (Acceptance.embed old).balances = Economics.historical old
  logicalReserve : (Acceptance.embed old).reserve = old.logicalNsmValueBalance
  storedReserve : old.logicalNsmValueBalance = old.nsmValueBalance
  issued : (Acceptance.embed old).balances.issued = trackedLedgerValue old
  noReseed : sourceNsmLogicalParentReserve old.profile.consensus (old.height + 1)
    old.nsmValueBalance = old.nsmValueBalance
  seedAlreadyStored : ∃ seed params,
    old.profile.consensus.activations.nu7 = some seed ∧ old.profile.consensus.nu7 = some params ∧
    1 < seed ∧ seed ≤ old.height ∧
    storedNsmSeedCredit old.profile.consensus old.height = params.initialNsmValueBalance
  seedCreditZero : ∀ h, old.height ≤ h →
    storedNsmSeedCredit old.profile.consensus h = storedNsmSeedCredit old.profile.consensus old.height

/-- At the admitted activation predecessor the historical logical opening
already is the stored reserve. NU8 opens only the separately zero FDLDF
coordinate, and the historical seed counter is constant on the active suffix. -/
theorem embed_activation {old : State} {plan : Economics.Plan}
    (schedule : Economics.Schedule (Acceptance.embed old) plan)
    (cut : Acceptance.ActivationCut (Acceptance.embed old))
    (configured : Acceptance.Configured (Acceptance.embed old)) : EmbeddedActivation old := by
  let before := Acceptance.embed old
  have atProjection : before.asState.profile.consensus.activations.nu8 = some (before.asState.height + 1) := cut
  obtain ⟨activation,_,stored,issued⟩ := schedule.activation rfl atProjection
  have storedEq : old.nsmValueBalance = old.logicalNsmValueBalance := stored
  obtain ⟨seed,params,hSeed,hParams,positive,prior⟩ := (cut.deployment configured).prerequisite
  change old.profile.consensus.activations.nu7 = some seed at hSeed
  change old.profile.consensus.nu7 = some params at hParams
  change seed < old.height + 1 at prior
  have seedStored (h : Nat) (after : old.height ≤ h) :
      storedNsmSeedCredit old.profile.consensus h = params.initialNsmValueBalance := by
    simp [storedNsmSeedCredit, hParams, hSeed, show 0 < seed by omega, show seed ≤ h by omega]
  have noReseed := schedule.no_reseed.2
  rw [schedule.no_reseed.1] at noReseed
  exact ⟨Acceptance.embed_exact old, activation.2.2.1, activation.2.2.2, storedEq.symm, issued,
    noReseed, ⟨seed,params,hSeed,hParams,positive,by omega,seedStored _ (Nat.le_refl _)⟩,
    fun h after => (seedStored h after).trans (seedStored _ (Nat.le_refl _)).symm⟩

/-- Public supply at the activation opening only under the existing historical
seed certificate. Hidden-asset users must separately bound their initial
asset/public discrepancy; embedding neither supplies nor consumes that deficit. -/
theorem EmbeddedActivation.public_supply {g old entries k} (lift : EmbeddedActivation old)
    (audit : Seed.Certificate g entries old k) :
    (Acceptance.embed old).balances.issued + (Acceptance.embed old).nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy old.profile.consensus) old.height := by
  rw [lift.issued]
  change trackedLedgerValue old + old.nsmValueBalance ≤ _
  rw [← lift.storedReserve]
  exact audit.logical_supply

end Zcash.Experimental.NU8.Monetary
