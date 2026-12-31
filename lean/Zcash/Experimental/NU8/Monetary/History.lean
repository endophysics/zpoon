module

public import Zcash.Experimental.NU8.Monetary.Step
public import Zcash.Experimental.NU8.Monetary.InventoryHistory
public import Zcash.Experimental.NU8.Selection.Work

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory OpeningLookup)
open Zcash.Validation.Historical (sourceBlockSubsidy)
open Acceptance.SaplingLifecycle (SuffixOccurrence)

/-- Totals are read from the exact selected occurrences. Reissued or
abandoned preparations do not enter either chronological total. -/
def modernSkipped (recent : List SuffixOccurrence) : Int :=
  (recent.map fun e => skippedOutputValue e.rows).sum

theorem modernSkipped_cons (e : SuffixOccurrence) (rest : List SuffixOccurrence) :
    modernSkipped (e :: rest) = skippedOutputValue e.rows + modernSkipped rest := rfl

def scheduled (cut tip : Acceptance.State) : Int :=
  scheduledTotal (sourceBlockSubsidy cut.profile.consensus) tip.height -
    scheduledTotal (sourceBlockSubsidy cut.profile.consensus) cut.height

/-- The arithmetic folds the finite source-derived inventory history; no
state equality, measured loss or conservation law is supplied by its caller. -/
structure ModernAccounting (start : Acceptance.State) (initial : Inventory)
    (recent : List SuffixOccurrence) (tip : Acceptance.State) (live : Inventory) : Prop where
  valid : live.Valid
  agreement : Agreement start initial tip live (modernSkipped recent)
  skippedNonnegative : 0 ≤ modernSkipped recent
  issuance : assetValue tip live + modernSkipped recent = assetValue start initial + scheduled start tip
  profile : tip.profile = start.profile
  height : tip.height = start.height + recent.length
  lockbox : start.fdldf ≤ tip.fdldf

theorem InventoryHistory.accounting {m past initial p choice authority recent tip live}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    (h : InventoryHistory (p := p) m past initial choice authority (historic := historic) recent tip live) :
    ModernAccounting (Acceptance.embed past.state) initial recent tip live := by
  induction h with
  | origin start _ =>
    exact ⟨start.valid, .refl _ _, by decide, by simp [modernSkipped, scheduled],rfl,by simp,Int.le_refl _⟩
  | next prior t links ih =>
    have opened := InventoryHistory.step prior t links
    have agrees := transition_agreement t opened ih.valid
    have value := transition_conservation t opened ih.valid
    rw [transition_exact_claim t, Int.add_zero] at value
    refine ⟨opened.update.valid ih.valid, ?_, ?_, ?_, t.writes.profile.trans ih.profile, ?_, ?_⟩
    · rw [modernSkipped_cons, Int.add_comm]
      exact ih.agreement.add agrees
    · rw [modernSkipped_cons]
      exact Int.add_nonneg (transition_transparent t).2 ih.skippedNonnegative
    · simp only [modernSkipped_cons,SuffixOccurrence.ofTransition]
      have earlier := ih.issuance
      simp only [scheduled] at earlier ⊢
      rw [t.writes.height,Historical.Monetary.scheduledTotal_succ]
      rw [ih.profile] at value
      simp only [SuffixOccurrence.ofTransition] at value
      omega
    · rw [t.writes.height, ih.height, List.length_cons]
      omega
    · exact ih.lockbox.trans (transition_lockboxes t).2.2.2.2

/-- The first checked modern occurrence selects the schedule on the actual
historical predecessor. A later plan is not substituted at activation. -/
theorem InventoryHistory.activationSchedule {m p past initial choice authority first rest tip live}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    (h : InventoryHistory (p := p) m past initial choice authority (historic := historic) (first :: rest) tip live) :
    ∃ plan, Economics.Schedule (Acceptance.embed past.state) plan := by
  have reached {lookup : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} {recent state current}
      (history : InventoryHistory (p := p) m past initial choice authority
      (historic := lookup)
      recent state current) :
      (recent = [] ∧ state = Acceptance.embed past.state) ∨
        ∃ plan, Economics.Schedule (Acceptance.embed past.state) plan := by
    induction history with
    | origin => exact .inl ⟨rfl,rfl⟩
    | next _ t _ ih =>
      rcases ih with ⟨_,parent⟩ | selected
      · exact .inr ⟨_, parent ▸ t.economic.ready.schedule⟩
      · exact .inr selected
  exact (reached h).resolve_left (by simp)

/-- Historical ancestry and one opening family, specialized to a suffix
after the last active Sprout edge. This exclusion belongs to the NU8
consumer, not to the underlying historical monetary theorem. -/
structure Prefix (m : Acceptance.Meaning) (p : Zcash.Pools.Orchard.Statement.Primitives)
    (base : Branch.Path) (notes : List Historical.Monetary.Note)
    (witnesses subsequent : Historical.Monetary.Occurrence → Historical.Monetary.InitialWitness)
    (past : Branch.Path) (edges : List Branch.Edge) (live : Inventory) extends
    Historical.Monetary.ExtractedSuffix (Selection.primitives m) p
      (Historical.Monetary.cutAuthority notes witnesses subsequent) base (Inventory.initial notes) past edges live where
  frozen : ∀ edge ∈ edges, Historical.Monetary.SproutFrozen edge.result.commitments.projection.block

theorem Prefix.fidelity {m p base notes witnesses subsequent past edges live}
    (cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes witnesses)
    (historical : Prefix m p base notes witnesses subsequent past edges live) (activation : AtActivation past) :
    Acceptance.Fidelity m (Acceptance.embed past.state) := by
  have ancestry := historical.ancestry cut.accepted
  have profile := historical.history.profile
  have sapling := ancestry.saplingTree (profile.symm ▸ cut.saplingRoot)
  have orchard := (ancestry.modernTrees cut.modernRoot .orchard).1
  have ironwood := (ancestry.modernTrees cut.modernRoot .ironwood).1
  obtain ⟨s,_,hs⟩ := sapling
  obtain ⟨o,_,ho⟩ := orchard
  obtain ⟨i,_,hi⟩ := ironwood
  obtain ⟨_,window⟩ := activation.cut.historicalWindow activation.configured
  exact ⟨⟨s,o,i⟩,hs,ho,hi, Acceptance.History.historical_prefix_represented
    (s := Acceptance.embed past.state) (blocks := Branch.occurrences past)
    activation.cut (Nat.succ_pos _) (Nat.lt_succ_self _) (Nat.le_refl _) window ancestry.ledgerEpoch.2.1⟩

structure AccountingResult (cut : Acceptance.State) (initial : Inventory)
    (tip : Acceptance.State) (live : Inventory) (skipped loss seed : Int) : Prop where
  inventory : live.Valid
  coordinates : Agreement cut initial tip live skipped
  skippedNonnegative : 0 ≤ skipped
  lossZero : loss = 0
  profile : tip.profile = cut.profile
  exactAssets : assetValue tip live + skipped + loss = assetValue cut initial + scheduled cut tip + seed

theorem Prefix.accounting {m p base notes witnesses subsequent past edges live}
    (cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes witnesses)
    (historical : Prefix m p base notes witnesses subsequent past edges live) :
    AccountingResult (Acceptance.embed base.state) (Inventory.initial notes) (Acceptance.embed past.state) live
      (Historical.Monetary.skippedValue edges) (Historical.Monetary.permittedLoss edges)
      (Historical.Monetary.seedCredit base.state past.state) := by
  have h := historical.history
  have valid := cut.openings.valid
  refine ⟨h.valid valid, Agreement.ofHistorical (h.frozenAgreement valid historical.frozen),
    h.skipped_nonneg, h.loss_zero, h.profile, ?_⟩
  rw [assetValue_embed,assetValue_embed]
  exact h.conservation valid

/-- Covers any secure historical prefix, in particular a nonempty one
ending just before the admitted activation. NU8 adds no seed credit. -/
theorem crossActivation {m p base notes witnesses subsequent past edges atActivation choice recent tip live}
    (cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes witnesses)
    (historical : Prefix m p base notes witnesses subsequent past edges atActivation)
    (activation : AtActivation past)
    (modern : InventoryHistory (p := p) m past atActivation choice
      (Historical.Monetary.cutAuthority notes witnesses subsequent)
      (historic := historical.openingAt) recent tip live) :
    AccountingResult (Acceptance.embed base.state) (Inventory.initial notes) tip live
      (Historical.Monetary.skippedValue edges + modernSkipped recent) (Historical.Monetary.permittedLoss edges)
      (storedNsmSeedCredit base.state.profile.consensus tip.height -
        storedNsmSeedCredit base.state.profile.consensus base.state.height) := by
  have old := historical.accounting cut
  have new := modern.accounting
  have monotone : past.state.height ≤ tip.height := by
    have := new.height
    change tip.height = past.state.height + recent.length at this
    omega
  have seed := activation.seed_stable monotone
  have deployment := historical.history.profile
  rw [deployment] at seed
  rw [seed]
  have h := new.issuance
  have h' := old.exactAssets
  refine ⟨new.valid,old.coordinates.add new.agreement,Int.add_nonneg old.skippedNonnegative new.skippedNonnegative,
    old.lossZero,new.profile.trans old.profile,?_⟩
  simp only [scheduled,old.profile,Historical.Monetary.seedCredit] at h h' ⊢
  omega

end Zcash.Experimental.NU8.Monetary
