module

public import Zcash.Chain.Historical.Monetary.Step

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch
open Zcash.Validation.Historical Zcash.Network.Historical

/-- Totals follow the actual chronological suffix, not a counter attached to
an observer or shared by competing branches. -/
def skippedValue (edges : List Edge) : Int :=
  (edges.map fun edge => skippedOutputValue edge.result.commitments.projection.block).sum

def permittedLoss (edges : List Edge) : Int := (edges.map claimLoss).sum

/-- The selected sequence has one persistent, coherent occurrence inventory.
Each update consumes from the very inventory produced by its predecessor. -/
inductive History (base : Path) (initial : Inventory) : Path → List Edge → Inventory → Prop where
  | here : History base initial base [] initial
  | next {parent edges inventory issued source result batch} :
      History base initial parent edges inventory →
      Step ⟨issued, source, parent.state, result⟩ inventory batch →
      History base initial ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩
        (edges ++ [⟨issued, source, parent.state, result⟩]) (inventory.advance batch)

theorem History.suffix {base initial tip edges live} (history : History base initial tip edges live) :
    Suffix base edges tip := by
  induction history with
  | here => exact .here
  | next _ _ ih => exact .next ih

theorem History.valid {base initial tip edges live} (history : History base initial tip edges live)
    (cut : initial.Valid) : live.Valid := by
  induction history with
  | here => exact cut
  | next _ step ih => exact step.consumption.valid ih

theorem History.tracked {base initial tip edges live} (history : History base initial tip edges live)
    (cut : InventoryTracked base.state initial) : InventoryTracked tip.state live := by
  cases history with
  | here => exact cut
  | next _ step => exact step.tracked

theorem History.parentNullifiers {base initial tip edges live} (history : History base initial tip edges live)
    (cut : ParentNullifiers base.state) : ParentNullifiers tip.state := by
  cases history with
  | here => exact cut
  | next _ step => exact step.nullifiers

theorem History.stateInvariant {base initial tip edges live} (history : History base initial tip edges live)
    (cut : StateInvariant base.state) : StateInvariant tip.state := by
  cases history with
  | here => exact cut
  | next _ step => exact step.installation.invariant

theorem History.profile {base initial tip edges live} (history : History base initial tip edges live) :
    tip.state.profile = base.state.profile := by
  induction history with
  | here => rfl
  | next _ step ih => exact step.installation.profile_height.1.trans ih

theorem History.agreement {base initial tip edges live} (history : History base initial tip edges live)
    (cut : initial.Valid) : PoolAgreement base.state initial tip.state live (skippedValue edges) := by
  induction history with
  | here => exact PoolAgreement.refl _ _
  | next prior step ih =>
    simpa [skippedValue, List.sum_append, Edge.after] using ih.add (step.agreement (prior.valid cut))

theorem History.frozenAgreement {base initial tip edges live}
    (history : History base initial tip edges live) (cut : initial.Valid)
    (frozen : ∀ edge ∈ edges, SproutFrozen edge.result.commitments.projection.block) :
    CutAgreement base.state initial tip.state live (skippedValue edges) := by
  refine ⟨history.agreement cut, ?_⟩
  induction history with
  | here => rfl
  | next _ step ih =>
    exact (step.installation.frozenBalance (frozen _ (List.mem_append_right _ (by simp)))).trans
      (ih fun edge mem => frozen edge (List.mem_append_left _ mem))

theorem History.skipped_nonneg {base initial tip edges live} (history : History base initial tip edges live) :
    0 ≤ skippedValue edges := by
  induction history with
  | here => decide
  | next _ step ih =>
    simpa [skippedValue, List.sum_append] using Int.add_nonneg ih step.burn_nonneg

/-- The ledger keeps the general source-loss equation, but admission in
this interval forces each independently measured loss to zero. -/
theorem History.loss_zero {base initial tip edges live} (history : History base initial tip edges live) :
    permittedLoss edges = 0 := by
  induction history with
  | here => rfl
  | next _ step ih => simpa [permittedLoss, List.sum_append, step.loss_zero] using ih

/-- Exact supply equation relative to an arbitrary, potentially nonzero,
starting inventory. The permitted loss and skipped outputs are distinct. -/
theorem History.conservation {base initial tip edges live} (history : History base initial tip edges live)
    (cut : initial.Valid) :
    assetValue tip.state live + skippedValue edges + permittedLoss edges =
      assetValue base.state initial + scheduledIssuance base.state tip.state + seedCredit base.state tip.state := by
  induction history with
  | here => simp [skippedValue, permittedLoss, scheduledIssuance, seedCredit]
  | @next parent edges inventory issued source result batch prior step ih =>
    have edge := step.conservation (prior.valid cut)
    change assetValue result.after (inventory.advance batch) +
      skippedOutputValue result.commitments.projection.block + claimLoss ⟨issued, source, parent.state, result⟩ =
      assetValue parent.state inventory + scheduledIssuance parent.state result.after + seedCredit parent.state result.after at edge
    simp only [skippedValue, permittedLoss, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Int.add_zero] at ih ⊢
    simp only [scheduledIssuance, seedCredit, prior.profile] at edge ih ⊢
    omega

/-- Relative noninflation uses a declared cut bound, not a genesis-wide
assertion about an old proof system or an assumption funding the NSM seed. -/
theorem History.noAdditionalInflation {base initial tip edges live bound}
    (history : History base initial tip edges live) (cut : initial.Valid)
    (initialBound : assetValue base.state initial ≤ bound) :
    assetValue tip.state live ≤ bound + scheduledIssuance base.state tip.state + seedCredit base.state tip.state := by
  have exactValue := history.conservation cut
  have burned := history.skipped_nonneg
  rw [history.loss_zero, Int.add_zero] at exactValue
  omega

/-- All source intermediate stages remain available at every original edge. -/
theorem History.installations {base initial tip edges live} (history : History base initial tip edges live) :
    ∀ edge ∈ edges, Installation edge := by
  induction history with
  | here => simp
  | next _ step ih =>
    intro edge member
    rcases List.mem_append.mp member with earlier | current
    · exact ih edge earlier
    · cases List.mem_singleton.mp current
      exact step.installation

/-- Concatenation keeps the common inventory and appends exactly the original
suffix, not a new walk through unrelated transactions with equal hashes. -/
theorem History.append {base initial common old atCut tip fresh live}
    (before : History base initial common old atCut) (after : History common atCut tip fresh live) :
    History base initial tip (old ++ fresh) live := by
  induction after with
  | here => simpa only [List.append_nil] using before
  | next _ step ih => simpa only [List.append_assoc] using History.next ih step

/-- A certified initial witness family realizes the abstract cut in the
original accepted path. In particular no per-pool equality at the cut is
silently postulated: the legacy discrepancies remain explicit. -/
theorem History.secureCut {p primitives base notes witnesses tip edges live}
    (cut : CertifiedCut p primitives base notes witnesses)
    (history : History base (Inventory.initial notes) tip edges live) :
    StateInvariant tip.state ∧ live.Valid ∧
      PoolAgreement base.state (Inventory.initial notes) tip.state live (skippedValue edges) ∧
      assetValue tip.state live + skippedValue edges + permittedLoss edges =
        assetValue base.state (Inventory.initial notes) + scheduledIssuance base.state tip.state +
          seedCredit base.state tip.state := by
  have valid := cut.openings.valid
  exact ⟨history.stateInvariant cut.stateInvariant, history.valid valid, history.agreement valid,
    history.conservation valid⟩

/-- All asset contributions are nonnegative if the inherited unopened
Sprout boundary is nonnegative. The cut may otherwise have any size and any
signed public-versus-opened discrepancies. -/
theorem History.assets_nonnegative {p primitives base notes witnesses tip edges live}
    (cut : CertifiedCut p primitives base notes witnesses)
    (history : History base (Inventory.initial notes) tip edges live)
    (frozen : ∀ edge ∈ edges, SproutFrozen edge.result.commitments.projection.block)
    (frozenBalance : 0 ≤ base.state.sprout.valueBalance) : 0 ≤ assetValue tip.state live :=
  assetValue_nonneg (history.stateInvariant cut.stateInvariant)
    ((history.frozenAgreement cut.openings.valid frozen).sprout.symm ▸ frozenBalance) live

private theorem sum_nonneg (values : List Int) (nonnegative : ∀ x ∈ values, 0 ≤ x) : 0 ≤ values.sum := by
  induction values with
  | nil => decide
  | cons hd tl ih =>
    exact Int.add_nonneg (nonnegative hd (by simp))
      (ih fun loss member => nonnegative loss (List.mem_cons_of_mem _ member))

theorem CertifiedCut.publicLedgerBound {p primitives base notes witnesses}
    (cut : CertifiedCut p primitives base notes witnesses) :
    trackedLedgerValue base.state + base.state.nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy base.state.profile.consensus) base.state.height +
        storedNsmSeedCredit base.state.profile.consensus base.state.height := by
  obtain ⟨losses, _, lossesNonnegative, publicHistory⟩ := cut.accepted.ledgerEpoch.2.2.1
  have nonnegative := sum_nonneg losses lossesNonnegative
  omega

/-- An absolute bound is a separate corollary when the inherited assets do
not exceed the public amount at the cut. In general the signed discrepancy
is explicit in `PoolAgreement.deficit` and may have either sign. -/
theorem History.absoluteBound {p primitives base notes witnesses tip edges live}
    (cut : CertifiedCut p primitives base notes witnesses)
    (history : History base (Inventory.initial notes) tip edges live)
    (noExcess : 0 ≤ ledgerDeficit base.state (Inventory.initial notes)) :
    assetValue tip.state live ≤
      scheduledTotal (sourceBlockSubsidy base.state.profile.consensus) tip.state.height +
        storedNsmSeedCredit base.state.profile.consensus tip.state.height := by
  have publicBound := cut.publicLedgerBound
  have value := history.noAdditionalInflation cut.openings.valid (Int.le_refl _)
  unfold ledgerDeficit at noExcess
  unfold scheduledIssuance seedCredit at value
  omega

end Zcash.Chain.Historical.Monetary
