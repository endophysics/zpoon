import Zcash.Validator.Historical.MonetaryCut

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical.Monetary
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Network.Historical

local notation "Concrete" => WorkerLocalExecution.interpretations

/-- The accounting boundary is a fixed accepted cut and one private opening
family there. It does not assert completeness or nonnegative backing of
those initial holdings, nor extraction from earlier proof systems. -/
structure MonetaryBoundary where
  base : Path
  primitives : Zcash.Pools.Orchard.Statement.Primitives
  notes : List Note
  witnesses : Occurrence → InitialWitness
  subsequent : Occurrence → InitialWitness
  initialSprout : SproutInventory
  cutOpenings : SproutInventory.CutOpenings
  certified : CertifiedCut Concrete primitives base notes witnesses
  secure : MonetaryEraFrom base.state.profile.consensus (base.state.height + 1)

abbrev MonetaryBoundary.initial (boundary : MonetaryBoundary) := Inventory.initial boundary.notes

abbrev MonetaryBoundary.authority (boundary : MonetaryBoundary) :=
  cutAuthority boundary.notes boundary.witnesses boundary.subsequent

/-- A ghost certificate for a particular path. The continuation carries
these very inventories, assignments and ordered original records. -/
structure MonetaryHistory (boundary : MonetaryBoundary) (script : ScriptLocal.Profile)
    (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel) (tip : Path) where
  edges : List Edge
  live : Inventory
  liveSprout : SproutInventory
  source : ExtractedSuffix Concrete boundary.primitives boundary.authority
    boundary.base boundary.initial tip edges live
  authorized : ∀ block ∈ source.trace, ReplaySelected block.selected
  sproutContext : SproutInventoryContext Concrete script native circuit
    Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 tip
  sprout : SproutInventory.History sproutContext boundary.base boundary.initialSprout boundary.cutOpenings tip liveSprout

namespace MonetaryHistory

variable {boundary : MonetaryBoundary} {script native circuit tip}

/-- At the secure cut there are no post-cut assignments. The Sprout cut
certificate accounts for inherited holdings without extracting pre-cut rows. -/
def atCut (cut : SproutInventory.Cut Concrete script boundary.base boundary.initialSprout boundary.cutOpenings) :
    MonetaryHistory boundary script native circuit boundary.base :=
  let ctx : SproutInventoryContext Concrete script native circuit
      Zcash.Pools.Sprout.Statement.Ed25519.concreteSha512 boundary.base :=
    ⟨boundary.base.records.reverse.length, cut.history, fun _ _ inScope original => by
      exfalso
      obtain ⟨_, _, atBlock, _⟩ := original
      exact Nat.not_lt_of_ge inScope (List.getElem?_eq_some_iff.mp atBlock).1⟩
  ⟨[], boundary.initial, boundary.initialSprout, .here, fun _ mem => (List.not_mem_nil mem).elim, ctx,
    .cut cut ⟨[], .here⟩ (Nat.le_refl _)⟩

abbrev opened (history : MonetaryHistory boundary script native circuit tip) :
    OpenedHistory history.sproutContext boundary.base boundary.initial boundary.initialSprout boundary.cutOpenings
      history.edges history.live history.liveSprout := ⟨history.source.history, history.sprout⟩

abbrev assets (history : MonetaryHistory boundary script native circuit tip) :=
  openedAssetValue tip.state history.live history.liveSprout

theorem agreement (history : MonetaryHistory boundary script native circuit tip) :
    OpenedAgreement boundary.base.state boundary.initial boundary.initialSprout tip.state
      history.live history.liveSprout (skippedValue history.edges) :=
  history.opened.agreement boundary.certified.openings.valid

theorem loss_zero (history : MonetaryHistory boundary script native circuit tip) : permittedLoss history.edges = 0 :=
  history.source.history.loss_zero

theorem conservation (history : MonetaryHistory boundary script native circuit tip) :
    history.assets + skippedValue history.edges + permittedLoss history.edges =
      openedAssetValue boundary.base.state boundary.initial boundary.initialSprout +
        scheduledIssuance boundary.base.state tip.state + seedCredit boundary.base.state tip.state :=
  history.opened.conservation boundary.certified.openings.valid

theorem noAdditionalInflation (history : MonetaryHistory boundary script native circuit tip) :
    history.assets ≤ openedAssetValue boundary.base.state boundary.initial boundary.initialSprout +
      scheduledIssuance boundary.base.state tip.state + seedCredit boundary.base.state tip.state :=
  history.opened.noAdditionalInflation boundary.certified.openings.valid (Int.le_refl _)

/-- Bound the selected holdings, not all historical private assets. The
backing premise measures the opened Sprout holdings too. -/
theorem absoluteBound (history : MonetaryHistory boundary script native circuit tip)
    (backed : 0 ≤ openedLedgerDeficit boundary.base.state boundary.initial boundary.initialSprout) :
    history.assets ≤ scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) tip.state.height +
      storedNsmSeedCredit boundary.base.state.profile.consensus tip.state.height :=
  history.opened.selectedAbsoluteBound boundary.certified backed

/-- The public Sprout-reservoir projection has its own initial deficit;
it is not substituted for the backing premise of the opened Sprout law. -/
theorem publicSproutAbsoluteBound (history : MonetaryHistory boundary script native circuit tip)
    (backed : 0 ≤ ledgerDeficit boundary.base.state boundary.initial) :
    assetValue tip.state history.live ≤
      scheduledTotal (sourceBlockSubsidy boundary.base.state.profile.consensus) tip.state.height +
        storedNsmSeedCredit boundary.base.state.profile.consensus tip.state.height :=
  history.source.history.absoluteBound boundary.certified backed

/-- Reindex on exact path equality, never on a matching hash, value or
state alone. No replay or extraction is performed. -/
def reindex {other : Path} (history : MonetaryHistory boundary script native circuit tip) (same : tip = other) :
    MonetaryHistory boundary script native circuit other := same ▸ history

/-- The selected Script policy is fixed by startup, even when comparing
indices with different provider records. Cast only along its equality. -/
def reindexScript {other : ScriptLocal.Profile} (history : MonetaryHistory boundary script native circuit tip)
    (same : script = other) : MonetaryHistory boundary other native circuit tip := same ▸ history

theorem reindexScript_sameAssignments {other : ScriptLocal.Profile}
    (history : MonetaryHistory boundary script native circuit tip) (same : script = other) :
    let next := history.reindexScript same
    next.edges = history.edges ∧ next.live = history.live ∧ next.liveSprout = history.liveSprout ∧
      next.source.trace = history.source.trace ∧ HEq next.sproutContext.assignments history.sproutContext.assignments := by
  cases same
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩

theorem reindex_sameAssignments {other : Path}
    (history : MonetaryHistory boundary script native circuit tip) (same : tip = other) :
    let next := history.reindex same
    next.edges = history.edges ∧ next.live = history.live ∧ next.liveSprout = history.liveSprout ∧
      next.source.trace = history.source.trace ∧ HEq next.sproutContext.assignments history.sproutContext.assignments := by
  cases same
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩

end MonetaryHistory

end Zcash.Validator.Historical.Proofs
