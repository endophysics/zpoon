module

public import Zcash.Chain.Historical.Monetary.WitnessFamily

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open UtxoProvenance
open Zcash.Pools.Orchard.Statement (AuxiliaryInputs ActionRelation)
open Zcash.Pools.Sapling.Statement

/-- The selected witness is at the same original proof, transaction and
Spend ordinal as the wire key. `used` is read from the one block family. -/
structure SaplingSpendSource {e : Branch.Edge} (family : SaplingFamily e) (row : Spend)
    (inputs : SpendInputs) (w : SpendWitness) : Prop where
  selected : ∃ (ordinal index : Nat) (tx : Transaction) (physical : Zcash.Pools.Sapling.Spend)
      (ws : SaplingAuthorization.Witnesses),
    e.result.commitments.projection.block.transactions[ordinal]? = some tx ∧
    tx.saplingSpends[index]? = some physical ∧
    family.selected ordinal = some ws ∧
    ws.spends[index]? = some w ∧
    SpendMeaning Coordinates.group Concrete.primitives inputs w ∧
    Zcash.Pools.Sapling.Statement.decodeBase physical.anchor = some inputs.anchor ∧
    physical.nullifier = (Concrete.derive w).nullifier ∧
    row.nullifier = physical.nullifier
  pool : row.pool = .sapling
  value : row.value = w.value.toNat

/-- Join the wire Spend to the witness already counted by the block. The
constructed row needs no positive origin if this is a zero-value Spend. -/
theorem SaplingFamily.sourceSpend {e : Branch.Edge} (family : SaplingFamily e) {ordinal index : Nat} {tx : Transaction}
    {physical : Zcash.Pools.Sapling.Spend}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atSpend : tx.saplingSpends[index]? = some physical) (origin : Option Occurrence) :
    ∃ (i : SpendInputs) (w : SpendWitness),
      SaplingSpendSource family ⟨.sapling, physical.nullifier, w.value.toNat, origin⟩ i w := by
  have present : semanticHasSaplingBundle tx = true := by
    cases h : tx.saplingSpends with
    | nil => simp [h] at atSpend
    | cons => simp [semanticHasSaplingBundle, h]
  have chosen := family.valid atTx
  cases hit : family.selected ordinal with
  | none => simp [hit, present] at chosen
  | some ws =>
    rw [hit, present] at chosen
    obtain ⟨i, w, atWitness, relation, anchor, key⟩ := chosen.spendAt atSpend
    exact ⟨i, w, ⟨ordinal, index, tx, physical, ws, atTx, atSpend, hit, atWitness, relation, anchor, key, rfl⟩, rfl, rfl⟩

structure ActionSpendSource {e : Branch.Edge} {p hash}
    (family : ActionFamily e Zcash.Primitives.Pallas.group p hash) (pool : ActionAuthorization.Pool)
    (row : Spend) (revision : Zcash.Pools.Orchard.Historical.CircuitRevision)
    (inputs : Zcash.Pools.Orchard.Statement.PublicInputs) (w : AuxiliaryInputs) : Prop where
  selected : ∃ (ordinal index : Nat) (tx : Transaction) (bundle : Zcash.Pools.Orchard.Historical.Bundle)
      (action : Zcash.Pools.Orchard.Historical.Action) (source : ActionAuthorization.Occurrence)
      (plan : ActionAuthorization.Plan) (ws : List AuxiliaryInputs) (use : ActionAuthorization.ActionUse),
    e.result.commitments.projection.block.transactions[ordinal]? = some tx ∧
    pool.projected tx = some bundle ∧ bundle.actions[index]? = some action ∧
    family.selected pool ordinal = some (source, plan, ws) ∧
    plan.actions[index]? = some use ∧ use.inputs = inputs ∧ source.revision = revision ∧
    ws[index]? = some w ∧ ActionRelation Zcash.Primitives.Pallas.group p revision inputs w ∧
    Zcash.Pools.Orchard.Statement.decodeBase bundle.anchor = some inputs.anchor ∧
    Zcash.Pools.Orchard.Statement.decodeBase row.nullifier = some inputs.nullifier ∧
    row.nullifier = action.nullifier
  pool_eq : row.pool = actionPool pool
  value : row.value = w.oldValue.toNat

theorem ActionFamily.sourceSpend {e : Branch.Edge} {p sha hash}
    (family : ActionFamily e Zcash.Primitives.Pallas.group p hash) (pool : ActionAuthorization.Pool)
    (projection : MixedBlockProjection.Source sha hash ⟨e.source.raw, 0, e.source.raw.size⟩ e.result.commitments.projection)
    {ordinal index : Nat} {tx : Transaction} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (origin : Option Occurrence) :
    ∃ (rev : Zcash.Pools.Orchard.Historical.CircuitRevision) (i : Zcash.Pools.Orchard.Statement.PublicInputs)
      (w : AuxiliaryInputs),
      ActionSpendSource family pool ⟨actionPool pool, action.nullifier, w.oldValue.toNat, origin⟩ rev i w := by
  have chosen := family.valid (pool := pool) atTx
  cases hit : family.selected pool ordinal with
  | none => simp [present, hit] at chosen
  | some triple =>
    obtain ⟨source, plan, ws⟩ := triple
    rw [present, hit] at chosen
    obtain ⟨use, w, atUse, atWitness, relation, key, _, anchor, _, _⟩ := chosen.row projection atAction
    exact ⟨source.revision, use.inputs, w, ⟨ordinal, index, tx, bundle, action, source, plan, ws, use,
      atTx, present, atAction, hit, atUse, rfl, rfl, atWitness, relation, anchor, key, rfl⟩, rfl, rfl⟩

/-- A positive note must have been present at the eligible anchor of its
own Spend, not merely somewhere at the owning parent's latest tip. -/
def SaplingCreatorAtAnchor (parent : Branch.Path) (i : SpendInputs) (n : Note) : Prop :=
  ∃ (k : Nat) (anchor : Hash32),
    (SaplingHistory.anchorValues parent.state.profile (Branch.occurrences parent))[k]? = some anchor ∧
    Zcash.Pools.Sapling.Statement.decodeBase anchor = some i.anchor ∧
    CreationAt ((Branch.occurrences parent).take k) n

def ActionCreatorAtAnchor (parent : Branch.Path) (pool : ActionAuthorization.Pool)
    (i : Zcash.Pools.Orchard.Statement.PublicInputs) (n : Note) : Prop :=
  ∃ (k : Nat) (anchor : Hash32),
    Lifecycle.AnchorPolicy parent pool anchor k ∧
    Zcash.Pools.Orchard.Statement.decodeBase anchor = some i.anchor ∧
    CreationAt ((Branch.occurrences parent).take k) n

/-- For history before the secure cut, the caller provides `InitialCut` and
uses its one selected authority. For later creations, the two creator
adapters above associate this same authority with the actual Output or
Action opening. A missing pre-cut opening cannot be replaced by a balance. -/
inductive SourceOpenedConsumption {e : Branch.Edge} {p hash}
    (family : BlockOpenings e Zcash.Primitives.Pallas.group p hash) (parent : Branch.Path)
    (authority : Occurrence → InitialWitness) (s : Spend) (n : Note) : Prop where
  | sapling {i w o oldInputs old} :
      parent.state = e.before → SaplingCreatorAtAnchor parent i n →
      SaplingSpendSource family.sapling s i w →
      s.origin = some n.occurrence → w.path.position.toNat = n.occurrence.position →
      authority n.occurrence = .sapling o oldInputs old →
      InitialOpening p n (.sapling o oldInputs old) →
      SaplingOpening.Agrees o w → SaplingNullifier.KeyConsistent w old →
      SourceOpenedConsumption family parent authority s n
  | action {pool r i w opening nk cm} :
      parent.state = e.before → ActionCreatorAtAnchor parent pool i n →
      ActionSpendSource family.actions pool s r i w →
      n.occurrence.pool = actionPool pool → s.origin = some n.occurrence →
      w.path.position.toNat = n.occurrence.position →
      authority n.occurrence = .action opening nk cm → InitialOpening p n (.action opening nk cm) →
      Lifecycle.old w = opening → w.oldCommitment p ≠ none → w.nk = nk →
      SourceOpenedConsumption family parent authority s n

/-- The nullifier and amount are consequences of the selected statements and
opening/authority agreement. They are not fields in the typed premise. -/
theorem SourceOpenedConsumption.opened {e : Branch.Edge} {p hash}
    {family : BlockOpenings e Zcash.Primitives.Pallas.group p hash} {parent authority s n}
    (linked : SourceOpenedConsumption family parent authority s n) :
    OpenedConsumption (fun id => (authority id).key p) s n := by
  cases linked with
  | sapling _ _ source origin position selected certified agrees key =>
    obtain ⟨_, _, _, physical, _, _, _, _, _, _, _, nf, wire⟩ := source.selected
    obtain ⟨pool, value, nf⟩ := SaplingMatch.initial certified agrees position key (wire.trans nf)
    exact ⟨⟨origin, source.pool.trans pool.symm, source.value.trans value⟩, by simpa only [selected] using nf⟩
  | action _ _ source pool origin _ selected certified agrees defined key =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, statement, _, wire, _⟩ := source.selected
    obtain ⟨value, nf⟩ := ActionMatch.initial certified statement wire agrees defined key
    exact ⟨⟨origin, source.pool_eq.trans pool.symm, source.value.trans value⟩, by simpa only [selected] using nf⟩

end Zcash.Chain.Historical.Monetary
