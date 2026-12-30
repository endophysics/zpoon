module

public import Zcash.Chain.Historical.Monetary.Sapling
public import Zcash.Chain.Historical.Ironwood.JointSapling

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Validation.Historical.SaplingGroth16
open SaplingCircuit SaplingEquationCircuit
open SaplingAuthorization (Witnesses)

/-- The selected Groth16 setup and extraction assumptions are on the joint
finisher's own Sapling site. The state's original row coordinates are
preserved through the assignment projection; no native receipt is needed. -/
theorem saplingOpened_of_fullLocal {check keys sha hash sinsemilla pedersen e} {out : Finished check}
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) {ordinal tx artifact parameters} {view : ActionAuthorization.TxView}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : e.result.commitments.projection.view.transactions[ordinal]? = some view.supported)
    (present : semanticHasSaplingBundle tx = true)
    (matrices : checkSystems artifact = true) (certs : Certificates keys artifact parameters)
    {r : BalanceReturns LocalTranscript}
    (events : ∀ site : LocalSite keys, site.BalanceSecurity (selected matrices) r)
    (extract : ∀ site : LocalSite keys, ProofExtraction (selection keys artifact)
      r.assignments site.transcript site.plan site.proofBytes) :
    ∃ ws, SaplingOpened e ordinal tx ws := by
  obtain ⟨inventory, source, checked, returned, _, chosen⟩ := done.saplingModernSite parent
    (same.symm ▸ atTx) (same.symm ▸ indexed) present
  let site : LocalSite keys := .modern source checked
  obtain ⟨a, opened⟩ := chosen.openSelected matrices certs (events site) (extract site)
  exact ⟨_, saplingOpened_of_local same done.source.preparation.commitments.projection opened⟩

/-- Setup for the selected local keys, and extraction/binding conditions on
the exact original site, not on a projected list of anchors or commitments. -/
def JointSaplingSecurity (keys : Keys) (e : Branch.Edge) : Prop :=
  ∃ artifact parameters, ∃ matrices : checkSystems artifact = true, Certificates keys artifact parameters ∧
    ∃ r : BalanceReturns LocalTranscript, ∀ site : LocalSite keys,
      site.Original e.result.checked.scope e.source.raw →
      site.BalanceSecurity (selected matrices) r ∧
      ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes

/-- The accounting witnesses are the projection of the assignment returned for
the recorded verification site, on the matching original proof and inputs. -/
inductive JointSaplingSite {check} (out : Finished check) (keys : Keys) (e : Branch.Edge)
    (i : Nat) (tx : Transaction) (ws : Witnesses) : Prop
  | recorded {inventory site artifact c r a} :
    out.result = e.result →
    out.sapling = some ⟨keys, inventory⟩ →
    (opening : OpenedBundle (⟨out.result, inventory⟩ : LocalAccepted keys)
      e.source.raw i tx site (artifact := artifact) c r a) →
    ws = c.project a → JointSaplingSite out keys e i tx ws

private theorem saplingV4Site {check keys sha hash sinsemilla pedersen} {e : Branch.Edge}
    {out : Finished check}
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V4.View}
    (atTx : out.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : out.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (inventory : LocalChecked keys out.result.checked.scope) (site : LocalSite keys),
      out.sapling = some ⟨keys, inventory⟩ ∧ AcceptedSite ⟨out.result, inventory⟩ e.source.raw ordinal tx site := by
  let result := out.result
  let job := SaplingAuthorization.verifyJob result.prepared.before result.prepared.block ordinal []
  have prep := done.source.preparation
  have sourceProjection := prep.commitments.projection
  obtain ⟨version, _, balance⟩ := UtxoProvenance.v4Fields sourceProjection atTx indexed
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨e.source.raw, 0, e.source.raw.size⟩ result.commitments.projection.view
      ⟨e.source.raw, e.source.raw.size, e.source.raw.size⟩ := by
    obtain ⟨_, _, wire, _, _, assembled⟩ := sourceProjection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  have wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next := (framed.transaction_at indexed).1
  have format := wire.2.2.2.choose_spec.2.1
  have nonmodern : ¬ SourceModernAuthorization tx := by
    simp [SourceModernAuthorization, version, format.2.1]
  obtain ⟨previous, context⟩ := SaplingAuthorization.contextAt (done.source.fold parent) atTx
  have sameBlock : result.prepared.block = result.commitments.projection.block := prep.binding.2.1
  have preparedAt : result.prepared.block.transactions[ordinal]? = some tx := sameBlock.symm ▸ atTx
  have member : job ∈ result.prepared.jobs := by
    have scheduled := SaplingAuthorization.saplingJob_member prep.binding.2.2.2 preparedAt context present
    rw [ite_eq_right nonmodern] at scheduled
    exact scheduled
  obtain ⟨inventory, returned, _⟩ := done.source.sapling
  obtain ⟨slot, site, found, selected⟩ := inventory.atJob member (show job.kind = .sapling from rfl)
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
    have equalView := Zcash.Transaction.Supported.View.v4.inj (Option.some.inj (siteView.symm.trans indexed))
    exact ⟨inventory, .v4 source checked, returned, ⟨⟨slot, found⟩, atTx, siteView, owner, chosen.original framed,
      balance.trans (congrArg Zcash.Transaction.V4.View.saplingBalance equalView.symm)⟩⟩

/-- Open either physical Sapling format from the returned joint inventory,
using only the local proof equations and the certified setup for its keys. -/
theorem saplingSite_of_fullLocal {check keys sha hash sinsemilla pedersen} {e : Branch.Edge} {out : Finished check}
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) (security : JointSaplingSecurity keys e)
    {ordinal : Nat} {tx : Transaction}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : semanticHasSaplingBundle tx = true)
    (indexed : (∃ v : Zcash.Transaction.V4.View,
      e.result.commitments.projection.view.transactions[ordinal]? = some (.v4 v)) ∨
      ∃ v : ActionAuthorization.TxView, e.result.commitments.projection.view.transactions[ordinal]? = some v.supported) :
    ∃ ws, SaplingOpened e ordinal tx ws ∧ JointSaplingSite out keys e ordinal tx ws := by
  obtain ⟨artifact, parameters, matrices, certs, r, events⟩ := security
  have choose (inventory : LocalChecked keys out.result.checked.scope) (site : LocalSite keys)
      (returned : out.sapling = some ⟨keys, inventory⟩)
      (chosen : AcceptedSite ⟨out.result, inventory⟩ e.source.raw ordinal tx site) :
      ∃ ws, SaplingOpened e ordinal tx ws ∧ JointSaplingSite out keys e ordinal tx ws := by
    have ⟨binding, extract⟩ := events site (same ▸ chosen.original)
    obtain ⟨a, opened⟩ := chosen.openSelected matrices certs binding extract
    exact ⟨_, saplingOpened_of_local same done.source.preparation.commitments.projection opened,
      .recorded same returned opened rfl⟩
  rcases indexed with ⟨view, found⟩ | ⟨view, found⟩
  · obtain ⟨inventory, site, returned, chosen⟩ :=
      saplingV4Site (e := e) done parent (same.symm ▸ atTx) (same.symm ▸ found) present
    exact choose inventory site returned chosen
  · obtain ⟨inventory, source, checked, returned, _, chosen⟩ :=
      done.saplingModernSite parent (same.symm ▸ atTx) (same.symm ▸ found) present
    exact choose inventory (.modern source checked) returned chosen

-- A change to a Spend's value commitment need not change its projected
-- anchor or nullifier. The same locally checked site and assignment cannot
-- be used at such a mutated physical occurrence.
example {keys} {accepted : LocalAccepted keys} {raw ordinal tx source checked artifact c r a}
    {view : ActionAuthorization.TxView} {j : Nat}
    (indexed : accepted.result.commitments.projection.view.transactions[ordinal]? = some view.supported)
    (changedCV : ((SaplingAuthorization.componentOf view).spends[j]?).map (·.cv) ≠
      (source.component.spends[j]?).map (·.cv)) :
    ¬ OpenedBundle accepted raw ordinal tx (.modern source checked) (artifact := artifact) c r a := by
  intro reused
  have injective : Function.Injective ActionAuthorization.TxView.supported := by
    intro a b h
    cases a <;> cases b <;> simp_all [ActionAuthorization.TxView.supported]
  have atSite : accepted.result.commitments.projection.view.transactions[ordinal]? =
      some source.transaction.supported := reused.selected.view
  have same := injective (Option.some.inj (indexed.symm.trans atSite))
  apply changedCV
  rw [same]
  rfl

end Zcash.Chain.Historical.Monetary
