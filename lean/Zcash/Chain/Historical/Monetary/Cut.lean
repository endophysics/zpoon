module

public import Zcash.Chain.Historical.Monetary.CutAncestry
public import Zcash.Chain.Historical.Monetary.Transparent
public import Zcash.Chain.Historical.Monetary.InventoryCut

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch PoolLedger
open Zcash.Validation.Historical

/-- The initial opening boundary supplied by the caller. The installed
prefix, pool inventories and checked trees come from the accepted path,
not from this witness family. -/
structure CutBoundary (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (base : Path) (notes : List Note) (witnesses : Occurrence → InitialWitness) : Prop where
  unique : (notes.map Note.occurrence).Nodup
  created : ∀ n ∈ notes, CreationAt (occurrences base) n
  opened : ∀ n ∈ notes, InitialOpening primitives n (witnesses n.occurrence) ∧
    (n.occurrence.pool.nullifiers base.state)[(witnesses n.occurrence).key primitives]? = none

/-- The accounting inventory is anchored to the actual accepted history,
including source/position provenance, opening values and the installed
nullifier boundary. Prefix proofs are not retroactively made secure. -/
structure CertifiedCut (p : Interpreters) (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (base : Path) (notes : List Note) (witnesses : Occurrence → InitialWitness) : Prop where
  ofAncestry ::
  accepted : CutAncestry p base
  saplingRoot : SaplingTreeValidation.InitialRootAgreement p.pedersen base.state.profile
  modernRoot : NoteTreeValidation.InitialRootAgreement p.sinsemilla
  boundary : CutBoundary primitives base notes witnesses

namespace CertifiedCut

variable {p : Interpreters} {primitives base notes witnesses}

theorem stateInvariant (cut : CertifiedCut p primitives base notes witnesses) : StateInvariant base.state :=
  cut.accepted.stateInvariant

/-- Derive the structural initial inventory and trees from the accepted path.
Only the prescribed initial-root agreements and selected note openings are supplied. -/
theorem openings (cut : CertifiedCut p primitives base notes witnesses) :
    InitialCut primitives p.pedersen p.sinsemilla (occurrences base) base.state notes witnesses :=
  have orchard := cut.accepted.modernTrees cut.modernRoot .orchard
  have ironwood := cut.accepted.modernTrees cut.modernRoot .ironwood
  ⟨cut.accepted.recorded, cut.accepted.saplingInventory cut.saplingRoot, orchard.2, ironwood.2,
    cut.accepted.saplingTree cut.saplingRoot, orchard.1, ironwood.1, cut.boundary.unique, cut.boundary.created,
    cut.boundary.opened⟩

/-- Use the native accepted prefix without assuming additional initial-tree or
inventory equalities beyond the prescribed root agreement. -/
theorem ofNative (accepted : Certified p base)
    (saplingRoot : SaplingTreeValidation.InitialRootAgreement p.pedersen base.state.profile)
    (modernRoot : NoteTreeValidation.InitialRootAgreement p.sinsemilla)
    (boundary : CutBoundary primitives base notes witnesses) : CertifiedCut p primitives base notes witnesses :=
  ofAncestry (CutAncestry.ofNative accepted) saplingRoot modernRoot boundary

/-- In particular, a pre-NU6.3 edge may already have local Sapling
authorization. No native verdict for its covered job is recreated. -/
theorem ofRetained {check mode keys} (accepted : RetainedProofs p check mode keys base)
    (saplingRoot : SaplingTreeValidation.InitialRootAgreement p.pedersen base.state.profile)
    (modernRoot : NoteTreeValidation.InitialRootAgreement p.sinsemilla)
    (boundary : CutBoundary primitives base notes witnesses) : CertifiedCut p primitives base notes witnesses :=
  ofAncestry (CutAncestry.ofRetained accepted) saplingRoot modernRoot boundary

end CertifiedCut

/-- Owned coins are not inferred. This is the value of the actual UTXO table,
three opened unconsumed accounting inventories, and the installed deferred
and stored NSM reserves. Sprout is a separately labelled frozen, unopened
boundary balance in this theorem, not an opened Sprout inventory. -/
def assetValue (state : State) (inventory : Inventory) : Int :=
  utxoValue state + state.sprout.valueBalance + (inventory.value .sapling : Int) +
    (inventory.value .orchard : Int) + (inventory.value .ironwood : Int) +
    state.deferredValueBalance + state.nsmValueBalance

/-- Pool-by-pool discrepancies are carried unchanged from the cut. For
transparent outputs this uses *source-counted* newly skipped output value,
not a deficit inferred by looking at the final UTXO table. -/
structure CutAgreement (cut : State) (initial : Inventory) (tip : State)
    (live : Inventory) (skipped : Int) : Prop where
  transparent : utxoValue tip + skipped - utxoValue cut = tip.transparentValueBalance - cut.transparentValueBalance
  sapling : (live.value .sapling : Int) - (initial.value .sapling : Int) =
    tip.sapling.valueBalance - cut.sapling.valueBalance
  orchard : (live.value .orchard : Int) - (initial.value .orchard : Int) =
    tip.orchard.valueBalance - cut.orchard.valueBalance
  ironwood : (live.value .ironwood : Int) - (initial.value .ironwood : Int) =
    tip.ironwood.valueBalance - cut.ironwood.valueBalance
  sprout : tip.sprout.valueBalance = cut.sprout.valueBalance

theorem CutAgreement.refl (cut : State) (inventory : Inventory) :
    CutAgreement cut inventory cut inventory 0 := by
  constructor <;> simp

theorem CutAgreement.add {cut middle tip : State} {initial before after : Inventory}
    {skipped burned : Int} (prior : CutAgreement cut initial middle before skipped)
    (next : CutAgreement middle before tip after burned) :
    CutAgreement cut initial tip after (skipped + burned) := by
  obtain ⟨t, s, o, i, z⟩ := prior
  obtain ⟨t', s', o', i', z'⟩ := next
  exact ⟨by omega, by omega, by omega, by omega, z'.trans z⟩

/-- Positive means the legacy public ledger exceeds the specified inventory.
A negative cut discrepancy is not silently cancelled or ruled out. -/
def ledgerDeficit (state : State) (inventory : Inventory) : Int :=
  trackedLedgerValue state + state.nsmValueBalance - assetValue state inventory

theorem CutAgreement.deficit {cut tip : State} {initial live : Inventory} {skipped : Int}
    (agreement : CutAgreement cut initial tip live skipped) :
    ledgerDeficit tip live = ledgerDeficit cut initial + skipped := by
  obtain ⟨t, s, o, i, z⟩ := agreement
  unfold ledgerDeficit trackedLedgerValue assetValue
  omega

/-- Nonnegative total accounting value provided the frozen inherited reservoir
is nonnegative. No assumption on the sign of a public/hidden cut discrepancy
is needed for the relative equality. -/
theorem assetValue_nonneg {tip : State} (valid : StateInvariant tip)
    (sprout : 0 ≤ tip.sprout.valueBalance) (live : Inventory) : 0 ≤ assetValue tip live := by
  have t := utxoValue_nonneg valid
  have d := valid.deferredMoney.1
  have r := valid.nsmMoney.1
  unfold assetValue
  omega

theorem CutAgreement.congr {cut tip actual : State} {initial live : Inventory} {skipped : Int}
    (h : CutAgreement cut initial tip live skipped) (same : ConsensusEq tip actual) :
    CutAgreement cut initial actual live skipped := by
  have coins := utxoValue_congr same
  obtain ⟨_, _, _, _, _, _, sprout, sapling, orchard, ironwood, _, transparent, _⟩ := same
  exact ⟨by simpa only [coins, transparent] using h.transparent,
    by simpa only [sapling.2.2.2.2] using h.sapling,
    by simpa only [orchard.2.2.2.2] using h.orchard,
    by simpa only [ironwood.2.2.2.2] using h.ironwood,
    sprout.2.2.2.symm.trans h.sprout⟩

/-- When matching a replay, the same finite ghost inventory retains its
value; map implementation representation is immaterial. This transports
values, not extraction choices from an unrelated path. -/
theorem assetValue_congr {actual expected : State} (same : ConsensusEq actual expected)
    (inventory : Inventory) : assetValue actual inventory = assetValue expected inventory := by
  have coins := utxoValue_congr same
  obtain ⟨_, _, _, _, _, _, sprout, _, _, _, _, _, deferred, reserve, _⟩ := same
  simp only [assetValue, coins, sprout.2.2.2, deferred, reserve]

end Zcash.Chain.Historical.Monetary
