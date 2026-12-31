module

public import Zcash.Experimental.NU8.Monetary.Accounting
public import Zcash.Experimental.NU8.Monetary.Embedding
public import Zcash.Experimental.NU8.Acceptance.DomainProofs
public import Zcash.Chain.Historical.Monetary.Publication

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Network.Historical
open Zcash.Chain.Historical.Monetary (Inventory)

/-- Read the activation predecessor under the real deployment selector. No
state or inventory is recreated by changing the era marker. -/
def AtActivation (past : Branch.Path) : Prop :=
  Acceptance.Deployment.select past.state.profile (past.state.height + 1) = .ok (.modern (past.state.height + 1))

theorem AtActivation.configured {past} (h : AtActivation past) : Acceptance.Configured (Acceptance.embed past.state) := by
  obtain ⟨deployed,_,_⟩ := (Acceptance.Deployment.select_iff ..).mp h
  unfold Acceptance.Configured
  change Acceptance.Deployment.enabled past.state.profile (past.state.profile.consensus.activations.nu8.getD 0) = true
  rw [deployed.2.1.1]
  exact (Acceptance.Deployment.enabled_iff ..).mpr deployed

theorem AtActivation.cut {past} (h : AtActivation past) : Acceptance.ActivationCut (Acceptance.embed past.state) :=
  (Acceptance.Deployment.select_modern h).1

/-- NU7 stores its seed strictly before NU8. The logical boundary view may
differ from the stored reserve at other historical cuts. -/
theorem AtActivation.storedReserve {past} (h : AtActivation past) :
    past.state.logicalNsmValueBalance = past.state.nsmValueBalance :=
  h.cut.no_reseed h.configured

theorem AtActivation.seed_stable {past} (h : AtActivation past) {tip : Acceptance.State}
    (height : past.state.height ≤ tip.height) :
    storedNsmSeedCredit past.state.profile.consensus tip.height =
      storedNsmSeedCredit past.state.profile.consensus past.state.height := by
  obtain ⟨admissible,_,_⟩ := (Acceptance.Deployment.select_iff ..).mp h
  obtain ⟨seed,params,schedule,parameters,pos,early⟩ := admissible.prerequisite
  simp [storedNsmSeedCredit, parameters, schedule, show 0 < seed by omega,
    show seed ≤ past.state.height by omega, show seed ≤ tip.height by omega]

/-- In particular, the chronological three-pool inventory is copied neither
from public balances nor from tree leaves at activation. -/
theorem assetValue_embed (old : Zcash.Validation.Historical.State) (inventory : Inventory) :
    assetValue (Acceptance.embed old) inventory = Historical.Monetary.assetValue old inventory := by
  unfold assetValue Historical.Monetary.assetValue
  rw [typedCoinValue_embed]
  simp only [historicalCoinValue, Acceptance.embed, Int.add_zero]

theorem ledgerValue_embed (old : Zcash.Validation.Historical.State) :
    ledgerValue (Acceptance.embed old) = trackedLedgerValue old + old.nsmValueBalance := by
  simp [ledgerValue, Acceptance.State.balances, Acceptance.embed, Fees.Balances.issued,
    Zcash.Accounting.PoolEffects.Deltas.total, trackedLedgerValue]

theorem ledgerDeficit_embed (old : Zcash.Validation.Historical.State) (inventory : Inventory) :
    ledgerDeficit (Acceptance.embed old) inventory = Historical.Monetary.ledgerDeficit old inventory := by
  rw [ledgerDeficit, ledgerValue_embed, assetValue_embed, Historical.Monetary.ledgerDeficit]

theorem Agreement.ofHistorical {cut tip : Zcash.Validation.Historical.State} {initial live skipped}
    (h : Historical.Monetary.CutAgreement cut initial tip live skipped) :
    Agreement (Acceptance.embed cut) initial (Acceptance.embed tip) live skipped := by
  refine ⟨?_,h.sapling,h.orchard,h.ironwood,h.sprout⟩
  rw [typedCoinValue_embed,typedCoinValue_embed]
  exact h.transparent

/-- The selected source settlement schedule interprets the same canonical
lift; this is not a new activation or an independently supplied reserve. -/
theorem AtActivation.accounting {past plan} (h : AtActivation past)
    (schedule : Economics.Schedule (Acceptance.embed past.state) plan) :
    EmbeddedActivation past.state := embed_activation schedule h.cut h.configured

end Zcash.Experimental.NU8.Monetary
