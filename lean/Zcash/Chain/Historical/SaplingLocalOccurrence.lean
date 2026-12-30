module

public import Zcash.Chain.Historical.SaplingLocalHistory
public import Zcash.Validation.Historical.SaplingGroth16.LocalProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Chain.Historical SaplingHistory
open SaplingAuthorization (Occurrence verifyJob)
open ActionAuthorization (TxView)

/-- The selected proof/signature inventory belongs to this returned edge,
projection and exact ordinal, not merely to a bundle with matching values. -/
structure AcceptedSite {keys : Keys} (accepted : LocalAccepted keys) (raw : ByteArray)
    (ordinal : Nat) (tx : Transaction) (site : LocalSite keys) : Prop where
  recorded : ∃ (slot : Nat), accepted.authorization.sites[slot]? = some site
  atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx
  view : accepted.result.commitments.projection.view.transactions[ordinal]? = some site.view
  owner : site.job.txIndex = ordinal
  original : site.Original accepted.result.checked.scope raw
  balance : tx.saplingBalance = site.balance

variable {sha hash p before raw time keys} {accepted : LocalAccepted keys}

/-- Select the actual V5/V6 site from the receipt-independent inventory.
The prepared previous-output vector is derived by the original source fold,
regardless of which residual jobs the finisher dispatched. -/
theorem AcceptedSite.modern_of_preparation
    (prep : MixedBlockValidation.PreparedSource sha hash before ⟨raw, 0, raw.size⟩ time accepted.result.checked.scope)
    (prepared : prepareBlock before accepted.result.commitments.projection.block time = .ok accepted.result.prepared)
    (parent : StateInvariant before) {ordinal : Nat} {tx : Transaction} {transaction : TxView}
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (checked : Computed keys source),
      source.transaction = transaction ∧ AcceptedSite accepted raw ordinal tx (.modern source checked) := by
  have fold := (prepareBlock_success_foldInvariant _ _ _ _ parent prepared).1
  have sameBlock : accepted.result.prepared.block = accepted.result.commitments.projection.block := prep.binding.2.1
  have sourceTx := prepareBlock_success_transactions _ _ _ _ prepared
  rw [sameBlock] at sourceTx
  obtain ⟨_, _, branch, _⟩ := sourceTx tx (List.mem_of_getElem? atTx)
  obtain ⟨source, origin, same, owner, balance, _, member⟩ := SaplingAuthorization.original_of_prepared
    prep.commitments.projection prep.binding fold atTx indexed branch present
  obtain ⟨slot, actual, found, selected⟩ := accepted.authorization.atJob member origin.kind
  cases actual with
  | v4 v4 checked =>
    have ⟨eqJob, v4Orig⟩ := SaplingV4.select_iff.mp selected
    have v4Indexed : accepted.result.commitments.projection.view.transactions[v4.job.txIndex]? =
        some (.v4 v4.transaction) := v4Orig.indexed
    rw [eqJob, owner, indexed] at v4Indexed
    cases transaction <;> cases v4Indexed
  | modern src checked =>
    have eq := Option.some.inj (selected.symm.trans origin.selected)
    subst src
    exact ⟨source, checked, same, ⟨⟨slot, found⟩, atTx, owner ▸ origin.original, owner, origin, balance⟩⟩

theorem LocalStep.modernSite (step : LocalStep sha hash p before raw time accepted)
    (parent : StateInvariant before) {ordinal : Nat} {tx : Transaction} {transaction : TxView}
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (checked : Computed keys source),
      source.transaction = transaction ∧ AcceptedSite accepted raw ordinal tx (.modern source checked) :=
  AcceptedSite.modern_of_preparation step.source.preparation step.source.prepareBlock parent atTx indexed present

/-- V4 selects its legacy/canonical deployment and each physical Spend row.
No common-anchor or modern digest assumption enters this selection. -/
theorem LocalStep.v4Site (step : LocalStep sha hash p before raw time accepted)
    (parent : StateInvariant before) {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V4.View}
    (atTx : accepted.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : SaplingV4.Occurrence) (checked : V4Inventory keys source),
      source.transaction = view ∧ AcceptedSite accepted raw ordinal tx (.v4 source checked) := by
  let result := accepted.result
  let job := verifyJob result.prepared.before result.prepared.block ordinal []
  have prep := step.source.preparation
  have sourceProjection := prep.commitments.projection
  obtain ⟨version, _, balance⟩ := UtxoProvenance.v4Fields sourceProjection atTx indexed
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ result.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨_, _, wire, _, _, assembled⟩ := sourceProjection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  have wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next := (framed.transaction_at indexed).1
  have format := wire.2.2.2.choose_spec.2.1
  have nonmodern : ¬ SourceModernAuthorization tx := by
    simp [SourceModernAuthorization, version, format.2.1]
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt (step.fold parent) atTx
  have sameBlock : result.prepared.block = result.commitments.projection.block := prep.binding.2.1
  have preparedAt : result.prepared.block.transactions[ordinal]? = some tx := by rwa [sameBlock]
  have member : job ∈ result.prepared.jobs := by
    have member := SaplingAuthorization.saplingJob_member prep.binding.2.2.2 preparedAt context present
    rw [ite_eq_right nonmodern] at member
    exact member
  obtain ⟨slot, site, found, selected⟩ := accepted.authorization.atJob member (show job.kind = .sapling from rfl)
  cases site with
  | modern _ _ =>
    change SaplingAuthorization.select result.commitments.projection job = some _ at selected
    have atView : result.commitments.projection.view.transactions[job.txIndex]? = some (.v4 view) := indexed
    have kind : job.kind = .sapling := rfl
    simp [SaplingAuthorization.select, SaplingAuthorization.modern, atView, kind, guard, bind, Option.bind,
      pure] at selected
  | v4 source checked =>
    have ⟨jobEq, chosen⟩ := SaplingV4.select_iff.mp selected
    have owner : source.job.txIndex = ordinal := congrArg Job.txIndex jobEq
    have siteView : result.commitments.projection.view.transactions[ordinal]? = some (.v4 source.transaction) :=
      owner ▸ chosen.indexed
    have same : source.transaction = view := Zcash.Transaction.Supported.View.v4.inj
      (Option.some.inj (siteView.symm.trans indexed))
    exact ⟨source, checked, same, ⟨⟨slot, found⟩, atTx, siteView, owner, chosen.original framed,
      balance.trans (congrArg Zcash.Transaction.V4.View.saplingBalance same.symm)⟩⟩

namespace AcceptedSite

variable {ordinal : Nat} {tx : Transaction} {site : LocalSite keys}

/-- Rejoin a physical Spend to its own statement, retaining the per-Spend
anchor in V4 and the one physical bundle anchor in V5/V6. -/
theorem spendAt (selected : AcceptedSite accepted raw ordinal tx site)
    (step : LocalStep sha hash p before raw time accepted)
    {index : Nat} {spend : Spend} (atSpend : tx.saplingSpends[index]? = some spend) :
    ∃ i, site.plan.spends[index]? = some i ∧ decodeBase spend.anchor = some i.anchor ∧
      i.nullifier = spend.nullifier ∧ i.Admitted Coordinates.group := by
  have src := step.source.preparation.commitments.projection
  cases site with
  | v4 source checked =>
    have readback := (transactionReadback src selected.atTx selected.view).1
    rw [readback] at atSpend
    simp only [sourceSpends, LocalSite.view, List.getElem?_map] at atSpend
    cases rowAt : source.transaction.spends[index]? with
    | none => simp [rowAt] at atSpend
    | some row =>
      have eq : (⟨row.anchor, row.nullifier⟩ : Spend) = spend := by simpa [rowAt] using atSpend
      subst spend
      obtain ⟨i, atInput, rel⟩ := checked.fields.spends.atLeft rowAt
      exact ⟨i, atInput, rel.anchor, rel.nullifier, rel.cv.external, rel.rk.external⟩
  | modern source checked =>
    obtain ⟨row, span, rowAt, anchor, nullifier⟩ := modernSpendAt src selected.atTx selected.view atSpend
    obtain ⟨i, atInput, rel⟩ := checked.signatures.fields.spends.atLeft rowAt
    have agrees := rel.shared
    change (source.component.anchor.map Prod.fst).bind decodeBase = some i.anchor at agrees
    rw [show source.component.anchor = some (spend.anchor, span) from anchor] at agrees
    exact ⟨i, atInput, agrees, rel.nullifier.trans nullifier, rel.cv.external, rel.rk.external⟩

/-- Join an original Output row to the statement at the same physical index.
This lookup does not use a receipt or require a particular receipt schedule. -/
theorem outputAt_original (selected : AcceptedSite accepted raw ordinal tx site)
    (src : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ accepted.result.commitments.projection)
    {index : Nat} {cmu : Hash32} (atOutput : tx.saplingCommitments[index]? = some cmu) :
    ∃ i, site.plan.outputs[index]? = some i ∧ decodeBase cmu = some i.cmu ∧ i.Admitted Coordinates.group := by
  cases site with
  | v4 source checked =>
    have readback := (transactionReadback src selected.atTx selected.view).2
    rw [readback] at atOutput
    simp only [sourceCommitments, SaplingTreeOccurrences.outputs, LocalSite.view, List.map_map,
      Function.comp_def, List.getElem?_map] at atOutput
    cases rowAt : source.transaction.saplingOutputs[index]? with
    | none => simp [rowAt] at atOutput
    | some row =>
      have eq : row.cmu = cmu := by simpa [rowAt] using atOutput
      obtain ⟨i, atInput, rel⟩ := checked.fields.outputs.atLeft rowAt
      exact ⟨i, atInput, eq ▸ rel.cmu, rel.cv.external, rel.ephemeral.external⟩
  | modern source checked =>
    obtain ⟨row, rowAt, eq⟩ := modernOutputAt src selected.atTx selected.view atOutput
    obtain ⟨i, atInput, rel⟩ := checked.signatures.fields.outputs.atLeft rowAt
    exact ⟨i, atInput, eq ▸ rel.cmu, rel.cv.external, rel.ephemeral.external⟩

theorem outputAt (selected : AcceptedSite accepted raw ordinal tx site)
    (step : LocalStep sha hash p before raw time accepted)
    {index : Nat} {cmu : Hash32} (atOutput : tx.saplingCommitments[index]? = some cmu) :
    ∃ i, site.plan.outputs[index]? = some i ∧ decodeBase cmu = some i.cmu ∧ i.Admitted Coordinates.group :=
  selected.outputAt_original step.source.preparation.commitments.projection atOutput

end AcceptedSite
end Zcash.Validation.Historical.SaplingGroth16
