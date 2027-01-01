module

public import Zcash.Chain.Historical.Monetary.Sapling
public import Zcash.Chain.Historical.Ironwood.JointSapling

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Validation.Historical.SaplingGroth16
open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit
open SaplingCircuit SaplingEquationCircuit
open SaplingAuthorization (Witnesses)

/-- The exact site at a slot of the successful local Sapling check.
Original-byte association alone does not establish that the job was scheduled
or that the site was returned. -/
def ReturnedSaplingAt {keys : Keys} (scope : MixedBlockValidation.Prepared)
    (slot : Nat) (site : LocalSite keys) : Prop :=
  ∃ inventory, checkLocal keys scope = .ok inventory ∧ inventory.sites[slot]? = some site

private theorem saplingRun_of_returned {check keys} {out : Finished check}
    {inventory : LocalChecked keys out.result.checked.scope}
    (checked : out.SaplingChecked (some keys)) (returned : out.sapling = some ⟨keys, inventory⟩) :
    checkLocal keys out.result.checked.scope = .ok inventory := by
  obtain ⟨actual, found, ran⟩ := checked
  cases Option.some.inj (found.symm.trans returned)
  exact ran

private theorem reachedSaplingSlot {keys} {result : MixedBlockValidation.Accepted} {e : Branch.Edge}
    {inventory : LocalChecked keys result.checked.scope} {site : LocalSite keys}
    (same : result = e.result) (ran : checkLocal keys result.checked.scope = .ok inventory)
    (recorded : ∃ slot : Nat, inventory.sites[slot]? = some site) :
    ∃ slot, ReturnedSaplingAt e.result.checked.scope slot site := by
  obtain ⟨slot, found⟩ := recorded
  have reached : ReturnedSaplingAt result.checked.scope slot site := ⟨inventory, ran, found⟩
  exact ⟨slot, same ▸ reached⟩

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
    (events : ∀ (slot : Nat) (site : LocalSite keys),
      ReturnedSaplingAt e.result.checked.scope slot site →
      site.BalanceSecurity (selected matrices) r ∧
        ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes) :
    ∃ ws, SaplingOpened e ordinal tx ws := by
  obtain ⟨_, source, checked, returned, _, chosen⟩ := done.saplingModernSite parent
    (same.symm ▸ atTx) (same.symm ▸ indexed) present
  obtain ⟨slot, reached⟩ :=
    reachedSaplingSlot same (saplingRun_of_returned done.source.sapling returned) chosen.recorded
  obtain ⟨binding, extract⟩ := events slot (.modern source checked) reached
  obtain ⟨a, opened⟩ := chosen.openSelected matrices certs binding extract
  exact ⟨_, saplingOpened_of_local same done.source.preparation.commitments.projection opened⟩

/-- Select the local setup and extractor before selecting accounting witnesses.
Extraction and binding are required only at slots of the successful local
Sapling inventory for this edge. -/
structure JointSaplingSecurity (keys : Keys) (e : Branch.Edge) where
  artifact : (k : SaplingCircuitKind) → Artifact.Validated k
  parameters : SaplingCircuitKind → ByteArray
  matrices : checkSystems artifact = true
  certs : Certificates keys artifact parameters
  returns : BalanceReturns LocalTranscript
  events : ∀ (slot : Nat) (site : LocalSite keys),
    ReturnedSaplingAt e.result.checked.scope slot site →
    site.BalanceSecurity (selected matrices) returns ∧
      ProofExtraction (selection keys artifact) returns.assignments site.transcript site.plan site.proofBytes

/-- The accounting witnesses can only come from the designated extractor's
assignment on the recorded original site, projected by the checked matrices. -/
inductive JointSaplingSite {check} (out : Finished check) (keys : Keys) (e : Branch.Edge)
    (security : JointSaplingSecurity keys e) (i : Nat) (tx : Transaction) (ws : Witnesses) : Prop
  | recorded {inventory site a} :
    out.result = e.result →
    out.sapling = some ⟨keys, inventory⟩ →
    checkLocal keys out.result.checked.scope = .ok inventory →
    OpenedBundle (⟨out.result, inventory⟩ : LocalAccepted keys)
      e.source.raw i tx site (selected security.matrices) security.returns a →
    ws = (selected security.matrices).project a → JointSaplingSite out keys e security i tx ws

/-- Read back the designated assignment, its projection, and the binding
return paired with it, all on the same recorded verification site. -/
theorem JointSaplingSite.certified {check keys e security i tx ws} {out : Finished check}
    (used : JointSaplingSite out keys e security i tx ws) :
    ∃ (inventory : LocalChecked keys out.result.checked.scope) (site : LocalSite keys) (a : Assignments),
      out.result = e.result ∧ out.sapling = some ⟨keys, inventory⟩ ∧
      OpenedBundle (⟨out.result, inventory⟩ : LocalAccepted keys)
        e.source.raw i tx site (selected security.matrices) security.returns a ∧
      security.returns.proofs (selected security.matrices) site.transcript = some ws ∧
      ∃ k, security.returns.binding site.transcript = some k ∧ security.returns.paired site.transcript ws k := by
  cases used with
  | @recorded inventory site a same returned ran opened projected =>
    obtain ⟨slot, reached⟩ := reachedSaplingSlot same ran opened.selected.recorded
    have binding := (security.events slot site reached).1
    obtain ⟨k, atK, _⟩ := binding.binding site.bindingValid
    exact ⟨inventory, site, a, same, returned, opened, projected.symm ▸ BalanceReturns.projected opened.returned,
      k, atK, projected.symm ▸ binding.pair a k opened.returned atK⟩

private theorem saplingV4Site {check keys sha hash sinsemilla pedersen} {e : Branch.Edge}
    {out : Finished check}
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) {ordinal : Nat} {tx : Transaction} {view : Zcash.Transaction.V4.View}
    (atTx : out.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : out.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (inventory : LocalChecked keys out.result.checked.scope) (source : SaplingV4.Occurrence)
        (checked : V4Inventory keys source),
      out.sapling = some ⟨keys, inventory⟩ ∧
      AcceptedSite ⟨out.result, inventory⟩ e.source.raw ordinal tx (.v4 source checked) := by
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
    exact ⟨inventory, source, checked, returned, ⟨⟨slot, found⟩, atTx, siteView, owner, chosen.original framed,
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
    ∃ ws, SaplingOpened e ordinal tx ws ∧ JointSaplingSite out keys e security ordinal tx ws := by
  have choose (inventory : LocalChecked keys out.result.checked.scope) (site : LocalSite keys)
      (returned : out.sapling = some ⟨keys, inventory⟩)
      (chosen : AcceptedSite ⟨out.result, inventory⟩ e.source.raw ordinal tx site) :
      ∃ ws, SaplingOpened e ordinal tx ws ∧ JointSaplingSite out keys e security ordinal tx ws := by
    have ran := saplingRun_of_returned done.source.sapling returned
    obtain ⟨slot, reached⟩ := reachedSaplingSlot same ran chosen.recorded
    have ⟨binding, extract⟩ := security.events slot site reached
    obtain ⟨a, opened⟩ := chosen.openSelected security.matrices security.certs binding extract
    exact ⟨_, saplingOpened_of_local same done.source.preparation.commitments.projection opened,
      .recorded same returned ran opened rfl⟩
  rcases indexed with ⟨view, found⟩ | ⟨view, found⟩
  · obtain ⟨inventory, source, checked, returned, chosen⟩ :=
      saplingV4Site (e := e) done parent (same.symm ▸ atTx) (same.symm ▸ found) present
    exact choose inventory (.v4 source checked) returned chosen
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

-- Matching the ordered statements and net is not enough: reject rows
-- from a different projection or assignment, and returns missing Binding.
example {check keys e i tx alternative} {out : Finished check} {security : JointSaplingSecurity keys e}
    {inventory : LocalChecked keys out.result.checked.scope} {site : LocalSite keys}
    (recorded : out.sapling = some ⟨keys, inventory⟩)
    (only : inventory.sites = [site])
    (substituted : (∃ a, security.returns.assignments site.transcript = some a ∧
        alternative ≠ (selected security.matrices).project a) ∨
      security.returns.binding site.transcript = none) :
    ¬ JointSaplingSite out keys e security i tx alternative := by
  intro used
  obtain ⟨actualInventory, actualSite, _, _, returned, opened, projected, binding⟩ := used.certified
  have h := Option.some.inj (recorded.symm.trans returned)
  cases h
  obtain ⟨slot, found⟩ := opened.selected.recorded
  have atSite := List.mem_of_getElem? found
  rw [only] at atSite
  cases List.mem_singleton.mp atSite
  rcases substituted with ⟨a, atA, different⟩ | missing
  · exact different (Option.some.inj (projected.symm.trans (BalanceReturns.projected atA)))
  · obtain ⟨k, atK, _⟩ := binding
    rw [missing] at atK
    contradiction

-- Both wire formats expose the selected projection and a Binding return
-- on the very verification site at the original ordinal.
example {check keys sha hash sinsemilla pedersen e i tx} {out : Finished check}
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) (security : JointSaplingSecurity keys e)
    (atTx : e.result.commitments.projection.block.transactions[i]? = some tx)
    (present : semanticHasSaplingBundle tx = true) {view : Zcash.Transaction.Supported.View}
    (indexed : e.result.commitments.projection.view.transactions[i]? = some view)
    (format : (∃ v : Zcash.Transaction.V4.View, view = .v4 v) ∨
      ∃ v : ActionAuthorization.TxView, view = v.supported) :
    ∃ ws, SaplingOpened e i tx ws ∧ ∃ site : LocalSite keys,
      site.view = view ∧ security.returns.proofs (selected security.matrices) site.transcript = some ws ∧
      ∃ k, security.returns.binding site.transcript = some k ∧ security.returns.paired site.transcript ws k := by
  have supported :
      (∃ v : Zcash.Transaction.V4.View,
        e.result.commitments.projection.view.transactions[i]? = some (.v4 v)) ∨
      ∃ v : ActionAuthorization.TxView, e.result.commitments.projection.view.transactions[i]? = some v.supported := by
    rcases format with ⟨v, eq⟩ | ⟨v, eq⟩
    · exact .inl ⟨v, eq ▸ indexed⟩
    · exact .inr ⟨v, eq ▸ indexed⟩
  obtain ⟨ws, opened, used⟩ := saplingSite_of_fullLocal same done parent security atTx present supported
  obtain ⟨_, site, _, _, _, localOpened, returned, binding⟩ := used.certified
  have atSite : e.result.commitments.projection.view.transactions[i]? = some site.view :=
    same ▸ localOpened.selected.view
  exact ⟨ws, opened, site, Option.some.inj (atSite.symm.trans indexed), returned, binding⟩

end Zcash.Chain.Historical.Monetary
