module

public import Zcash.Chain.Historical.Monetary.WitnessFamily
public import Zcash.Chain.Historical.BranchProofs
import all Zcash.Chain.Historical.SaplingV4Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Branch UtxoProvenance SaplingHistory
open SaplingAuthorization (Witnesses BalanceModel)
open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Orchard.Statement (AuxiliaryInputs ZeroOpening residualOpening)
open ActionAuthorization (Pool)

/-- A present Sapling bundle has a physical V4, V5 or V6 view at this
ordinal. Older views have neither of its projected row streams. -/
theorem saplingViewAt {sha hash cursor projection} {ordinal : Nat} {tx : Transaction}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (present : semanticHasSaplingBundle tx = true) :
    (∃ v : Zcash.Transaction.V4.View, projection.view.transactions[ordinal]? = some (.v4 v)) ∨
    ∃ v : ActionAuthorization.TxView, projection.view.transactions[ordinal]? = some v.supported := by
  have size := source.occurrence_lengths
  have within : ordinal < projection.view.transactions.length := by
    rw [size]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  obtain ⟨view, indexed⟩ : ∃ view, projection.view.transactions[ordinal]? = some view :=
    ⟨_, List.getElem?_eq_getElem within⟩
  have read := transactionReadback source atTx indexed
  cases view with
  | legacy v => simp [sourceSpends, sourceCommitments, SaplingTreeOccurrences.outputs,
      semanticHasSaplingBundle, read.1, read.2] at present
  | v3 v => simp [sourceSpends, sourceCommitments, SaplingTreeOccurrences.outputs,
      semanticHasSaplingBundle, read.1, read.2] at present
  | v4 v => exact .inl ⟨v, indexed⟩
  | v5 v => exact .inr ⟨.v5 v, indexed⟩
  | v6 v => exact .inr ⟨.v6 v, indexed⟩

/-- Store the authorization provenance alongside the accounting projection.
The selected witness term carries the provenance proof, rather than choosing
one witness list for accounting and another list for authentication. -/
structure AuthorizedFamily (e : Edge) (g : Zcash.Pools.Orchard.Statement.GroupOps)
    (primitives : Zcash.Pools.Orchard.Statement.Primitives) (hash : Blake2b256.Interpretation)
    (Site : Nat → Transaction → Witnesses → Prop)
    (ActionSite : Pool → Nat → ActionAuthorization.Occurrence → ActionAuthorization.Plan → List AuxiliaryInputs → Prop) where
  openings : BlockOpenings e g primitives hash
  saplingSite : ∀ {i tx}, e.result.commitments.projection.block.transactions[i]? = some tx →
    semanticHasSaplingBundle tx = true →
    ∃ ws, openings.sapling.selected i = some ws ∧ Site i tx ws
  actionSite : ∀ {pool i tx bundle}, e.result.commitments.projection.block.transactions[i]? = some tx →
    pool.projected tx = some bundle →
    ∃ source plan ws, openings.actions.selected pool i = some (source, plan, ws) ∧ ActionSite pool i source plan ws

noncomputable def AuthorizedFamily.ofSites {e g primitives hash Site ActionSite}
    (sapling : ∀ i tx, e.result.commitments.projection.block.transactions[i]? = some tx →
      semanticHasSaplingBundle tx = true → ∃ ws, SaplingOpened e i tx ws ∧ Site i tx ws)
    (action : ∀ (pool : Pool) i tx bundle, e.result.commitments.projection.block.transactions[i]? = some tx →
      pool.projected tx = some bundle → ∃ source plan ws,
        ActionOpened g primitives hash e pool i tx bundle source plan ws ∧ ActionSite pool i source plan ws) :
    AuthorizedFamily e g primitives hash Site ActionSite := by
  classical
  let get := fun i =>
    if hit : ∃ tx, e.result.commitments.projection.block.transactions[i]? = some tx ∧
        semanticHasSaplingBundle tx = true then
      some (sapling i hit.choose hit.choose_spec.1 hit.choose_spec.2).choose
    else none
  have chosen {i tx} (hit : e.result.commitments.projection.block.transactions[i]? = some tx)
      (present : semanticHasSaplingBundle tx = true) :
      ∃ ws, get i = some ws ∧ SaplingOpened e i tx ws ∧ Site i tx ws := by
    have existsTx : ∃ actual, e.result.commitments.projection.block.transactions[i]? = some actual ∧
        semanticHasSaplingBundle actual = true := ⟨tx, hit, present⟩
    let extraction := sapling i existsTx.choose existsTx.choose_spec.1 existsTx.choose_spec.2
    have same := Option.some.inj (existsTx.choose_spec.1.symm.trans hit)
    exact ⟨extraction.choose, by simp only [get, dite_eq_left existsTx], same ▸ extraction.choose_spec⟩
  let getAction := fun (pool : Pool) i =>
    if hit : ∃ tx bundle, e.result.commitments.projection.block.transactions[i]? = some tx ∧
        pool.projected tx = some bundle then
      let tx := hit.choose
      let bundle := hit.choose_spec.choose
      let opening := action pool i tx bundle hit.choose_spec.choose_spec.1 hit.choose_spec.choose_spec.2
      some (opening.choose, opening.choose_spec.choose, opening.choose_spec.choose_spec.choose)
    else none
  have chosenAction {pool i tx bundle} (hit : e.result.commitments.projection.block.transactions[i]? = some tx)
      (present : pool.projected tx = some bundle) :
      ∃ source plan ws, getAction pool i = some (source, plan, ws) ∧
        ActionOpened g primitives hash e pool i tx bundle source plan ws ∧ ActionSite pool i source plan ws := by
    have existsBundle : ∃ actual b, e.result.commitments.projection.block.transactions[i]? = some actual ∧
        pool.projected actual = some b := ⟨tx, bundle, hit, present⟩
    let opening := action pool i existsBundle.choose existsBundle.choose_spec.choose
      existsBundle.choose_spec.choose_spec.1 existsBundle.choose_spec.choose_spec.2
    have same := Option.some.inj (existsBundle.choose_spec.choose_spec.1.symm.trans hit)
    have selected : pool.projected tx = some existsBundle.choose_spec.choose := by
      rw [← same]
      exact existsBundle.choose_spec.choose_spec.2
    have sameBundle := Option.some.inj (selected.symm.trans present)
    exact ⟨opening.choose, opening.choose_spec.choose, opening.choose_spec.choose_spec.choose,
      by simp only [getAction, dite_eq_left existsBundle],
      same ▸ sameBundle ▸ opening.choose_spec.choose_spec.choose_spec⟩
  refine ⟨⟨⟨get, ?_⟩, ⟨getAction, ?_⟩⟩, ?_, ?_⟩
  · intro i tx hit
    cases present : semanticHasSaplingBundle tx with
    | false =>
      have absent : ¬ ∃ actual, e.result.commitments.projection.block.transactions[i]? = some actual ∧
          semanticHasSaplingBundle actual = true := by
        rintro ⟨actual, atActual, has⟩
        cases Option.some.inj (atActual.symm.trans hit)
        rw [present] at has
        contradiction
      simp only [get, dite_eq_right absent]
    | true =>
      obtain ⟨ws, atWs, opened, _⟩ := chosen hit present
      simpa only [present, atWs] using opened
  · intro pool i tx hit
    cases present : pool.projected tx with
    | none =>
      have absent : ¬ ∃ actual b, e.result.commitments.projection.block.transactions[i]? = some actual ∧
          pool.projected actual = some b := by
        rintro ⟨actual, b, atActual, found⟩
        cases Option.some.inj (atActual.symm.trans hit)
        rw [present] at found
        contradiction
      simp only [getAction, dite_eq_right absent]
    | some bundle =>
      obtain ⟨source, plan, ws, selected, opened, _⟩ := chosenAction hit present
      rw [selected]
      exact opened
  · intro i tx hit present
    obtain ⟨ws, atWs, _, site⟩ := chosen hit present
    exact ⟨ws, atWs, site⟩
  · intro pool i tx bundle hit present
    obtain ⟨source, plan, ws, selected, _, site⟩ := chosenAction hit present
    exact ⟨source, plan, ws, selected, site⟩

/-- The native Action meaning and checked plan refer to the same original
receipt at the prepared job's slot. -/
structure NativeActionUse (p : Interpreters) (e : Edge) (native : HistoricalPrimitives)
    (algorithms : ActionAuthorization.Algorithms) (source : ActionAuthorization.Occurrence)
    (plan : ActionAuthorization.Plan) (slot : Nat) (receipt : Receipt) : Prop where
  atReceipt : (e.result.prepared.jobs.zip e.result.receipts)[slot]? = some (source.job, receipt)
  shape : SourceReceiptShape e.result.prepared source.job receipt
  meaning : SourceNativeJob native
    (nextNativeContext e.source.raw e.before e.result.commitments.projection.block e.result.prepared.era)
    source.job receipt
  accepted : ActionAuthorization.AcceptedUse Zcash.Primitives.Pallas.group
    Zcash.Validation.Historical.Pallas.decoder p.blake algorithms source e.result.prepared
      e.result.commitments.projection e.source.raw e.result.receipts plan

structure NativeActionSecurity (p : Interpreters) (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (e : Edge) where
  native : HistoricalPrimitives
  algorithms : ActionAuthorization.Algorithms
  provider : HistoricalProviderContract native e.source.raw e.before e.result.commitments.projection.block
    e.result.prepared e.result.receipts
  adapter : ActionAuthorization.AdapterMeaning Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
    p.blake algorithms native e.before e.source.raw e.result.prepared e.result.commitments.projection
  Transcript : Type
  extract : ∀ {source plan slot receipt}, NativeActionUse p e native algorithms source plan slot receipt →
    Σ t : Transcript, ActionAuthorization.FiniteExtraction Zcash.Primitives.Pallas.group primitives algorithms source plan t

structure NativeSaplingSecurity (p : Interpreters) (e : Edge) where
  modern : BalanceModel
  v4 : SaplingV4.BalanceModel
  algorithms : SaplingAuthorization.Algorithms
  red : RedJubjubPrimitives
  concrete : modern.primitives = Concrete.primitives
  protocol : modern.Protocol Coordinates.group
  events : ∀ i, SaplingEventsAt modern p.blake e.result e.source.raw i
  legacy : ∀ i tx view, SaplingV4EventsAt v4 algorithms red p.sha p.blake e.before
    e.source.raw e.source.receivedAt e.result i tx view

/-- The designated native extraction context for this edge. Models and
extractors are data, not existential proof premises that a site can reopen. -/
structure NativeOpeningSecurity (p : Interpreters) (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (e : Edge) where
  action : NativeActionSecurity p primitives e
  sapling : NativeSaplingSecurity p e

/-- Both Sapling formats retain proof and binding returns of the designated
model on the original occurrence, receipt and plan. -/
inductive NativeSaplingSite (p : Interpreters) (e : Edge) {primitives}
    (security : NativeOpeningSecurity p primitives e) (i : Nat) (tx : Transaction) (ws : Witnesses) : Prop
  | modern {source : SaplingAuthorization.Occurrence} {receipt plan} :
    e.result.commitments.projection.block.transactions[i]? = some tx →
    source.job.txIndex = i →
    SaplingAuthorization.AcceptedUse p.blake e.result e.source.raw source receipt plan →
    SaplingAuthorization.HiddenBalance security.sapling.modern e.source.raw source receipt plan ws →
    NativeSaplingSite p e security i tx ws
  | v4 {view source receipt plan} :
    AcceptedV4SaplingUse p.sha p.blake e.before e.source.raw e.source.receivedAt e.result i tx view source receipt plan →
    SaplingV4.HiddenBalance security.sapling.v4 security.sapling.algorithms security.sapling.red
      ⟨source, receipt, plan⟩ ws →
    NativeSaplingSite p e security i tx ws

private theorem modernView_injective : Function.Injective ActionAuthorization.TxView.supported := by
  intro a b h
  cases a <;> cases b <;> simp_all [ActionAuthorization.TxView.supported]

/-- At a physical V5/V6 view, read back the designated model's original
checked batch and its proof and binding returns. -/
theorem NativeSaplingSite.modernAt {p e primitives} {security : NativeOpeningSecurity p primitives e}
    {i tx ws} {view : ActionAuthorization.TxView}
    (site : NativeSaplingSite p e security i tx ws)
    (indexed : e.result.commitments.projection.view.transactions[i]? = some view.supported) :
    ∃ source receipt plan,
      source.transaction = view ∧ source.job.txIndex = i ∧
      SaplingAuthorization.AcceptedUse p.blake e.result e.source.raw source receipt plan ∧
      SaplingAuthorization.HiddenBalance security.sapling.modern e.source.raw source receipt plan ws := by
  cases site with
  | modern _ owner use hidden =>
    have actual := use.original.original
    rw [owner] at actual
    exact ⟨_, _, _, modernView_injective (Option.some.inj (actual.symm.trans indexed)), owner, use, hidden⟩
  | v4 use _ =>
    have actual := use.original.indexed
    rw [use.owner, indexed] at actual
    cases view <;> simp [ActionAuthorization.TxView.supported] at actual

/-- At a physical V4 view, read back its original authorization and the
designated V4 model's proof and binding returns. -/
theorem NativeSaplingSite.v4At {p e primitives} {security : NativeOpeningSecurity p primitives e}
    {i tx ws} {view : Zcash.Transaction.V4.View}
    (site : NativeSaplingSite p e security i tx ws)
    (indexed : e.result.commitments.projection.view.transactions[i]? = some (.v4 view)) :
    ∃ source receipt plan,
      AcceptedV4SaplingUse p.sha p.blake e.before e.source.raw e.source.receivedAt e.result i tx view source receipt plan ∧
      SaplingV4.HiddenBalance security.sapling.v4 security.sapling.algorithms security.sapling.red
        ⟨source, receipt, plan⟩ ws := by
  cases site with
  | @modern source _ _ _ owner use _ =>
    have actual := use.original.original
    rw [owner, indexed] at actual
    cases h : source.transaction <;> simp [h, ActionAuthorization.TxView.supported] at actual
  | v4 use hidden =>
    have actual := use.original.indexed
    rw [use.owner, use.transaction] at actual
    cases Option.some.inj (actual.symm.trans indexed)
    exact ⟨_, _, _, use, hidden⟩

/-- Aggregate and binding returns must come from the same designated
extraction, selected by the original Action use including its receipt. -/
inductive NativeActionSite (p : Interpreters) (e : Edge) (primitives : Zcash.Pools.Orchard.Statement.Primitives)
    (security : NativeOpeningSecurity p primitives e) (pool : Pool) (i : Nat)
    (source : ActionAuthorization.Occurrence) (plan : ActionAuthorization.Plan) (ws : List AuxiliaryInputs) : Prop
  | recorded {slot receipt} (use : NativeActionUse p e security.action.native security.action.algorithms
      source plan slot receipt) {zero : ZeroOpening Zcash.Primitives.Pallas.group plan.bindingKey} :
    source.pool = pool → source.job.txIndex = i →
    (security.action.extract use).2.actionReturned ws →
    (security.action.extract use).2.bindingReturned zero →
    NativeActionSite p e primitives security pool i source plan ws

theorem NativeActionSite.returns {p e primitives security pool i source plan ws}
    (site : NativeActionSite p e primitives security pool i source plan ws) :
    source.pool = pool ∧ source.job.txIndex = i ∧
    ∃ slot receipt, ∃ use : NativeActionUse p e security.action.native security.action.algorithms
      source plan slot receipt, ∃ zero,
      let extraction := security.action.extract use
      extraction.2.actionReturned ws ∧ extraction.2.bindingReturned zero ∧
        extraction.2.paired extraction.1 plan.bindingKey
          (Zcash.Types.Hash32.ofWireBytes32 plan.message.val plan.message.property)
          (residualOpening ws source.tail.balance) zero.opening := by
  cases site with
  | recorded use poolEq owner returned bound =>
    exact ⟨poolEq, owner, _, _, use, _, returned, bound, (security.action.extract use).2.associate _ _ returned bound⟩

private theorem nativeCompositionOfInvariant {p : Interpreters} {e : Edge}
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen e) (parent : StateInvariant e.before) :
    PoolLedger.SourceMixedPoolComposition p.sha p.blake e.before e.source.raw e.source.receivedAt e.result ∧
      SourceLedgerDelta e.before e.result.commitments.projection.block e.result.prepared.feeTotal e.after := by
  obtain ⟨source, prepared, finalized⟩ := seen.note.observation.source
  have installed := CheckedHistory.finalize_refines finalized
  have binding := prepareBlock_success_binding _ _ _ _ prepared
  have admission := prepareBlock_success_admission _ _ _ _ prepared
  have vacancy := prepareBlock_success_vacant _ _ _ _ prepared
  obtain ⟨folded, _, _, fees⟩ := prepareBlock_success_foldInvariant _ _ _ _ parent prepared
  have step : SourcePreparedStep e.before e.result.commitments.projection.block e.source.receivedAt
      e.result.prepared e.result.receipts e.after := by
    refine ⟨binding, admission, vacancy,
      sourcePreparedFold_no_output_overwrite _ _ _ folded vacancy admission.shape.2.2.2,
      ?_, folded, fees, finalizePrepared_success_exact_shapes _ _ _ installed,
      finalizePrepared_success_completion _ _ _ installed⟩
    simpa only [binding.2.1] using prepareBlock_success_transactions _ _ _ _ prepared
  have invariant := acceptedStep_preserves_stateInvariant _ _ _ _ _ _ parent prepared installed
  exact ⟨⟨source, step, step.poolComposition.1, invariant⟩, step.ledgerDelta⟩

private theorem nativeV4Use {p : Interpreters} {e : Edge} {ordinal : Nat} {tx : Transaction}
    {view : Zcash.Transaction.V4.View}
    (observed : MixedStepObservation p.sha p.blake e.before e.source.raw e.source.receivedAt e.result)
    (composition : PoolLedger.SourceMixedPoolComposition p.sha p.blake e.before e.source.raw e.source.receivedAt e.result)
    (ledger : SourceLedgerDelta e.before e.result.commitments.projection.block e.result.prepared.feeTotal e.after)
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : e.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true) :
    ∃ source receipt plan, AcceptedV4SaplingUse p.sha p.blake e.before e.source.raw e.source.receivedAt e.result
      ordinal tx view source receipt plan := by
  obtain ⟨source, receipt, own, transaction, ordinalEq, paired, shape, balance, within⟩ :=
    v4ReceiptOwner composition atTx indexed present
  have selection := own.toSelected.selected
  rw [← shape.1.1] at selection
  obtain ⟨_, _, _, _, _, finished⟩ := observed.noteCompletion
  have checked := SaplingV4.check_member (MixedBlockValidation.finish_saplingV4Inputs finished) (List.of_mem_zip paired).2
  obtain ⟨plan, inputs, batch, built⟩ := SaplingV4.checkOne_plan own selection checked
  exact ⟨source, receipt, plan, own, transaction, ordinalEq, atTx, paired, shape, inputs, batch, built,
    balance, within, composition, ledger⟩

open Zcash.Types Zcash.Pools.Orchard.Statement ActionAuthorization in
private theorem nativeActionSite {p : Interpreters} {e : Edge} {primitives : Zcash.Pools.Orchard.Statement.Primitives}
    {pool : Pool} {i : Nat} {tx : Transaction} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (composition : PoolLedger.SourceMixedPoolComposition p.sha p.blake e.before e.source.raw e.source.receivedAt e.result)
    (security : NativeOpeningSecurity p primitives e)
    (atTx : e.result.commitments.projection.block.transactions[i]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ source plan ws, ActionOpened Zcash.Primitives.Pallas.group primitives p.blake e pool i tx bundle source plan ws ∧
      NativeActionSite p e primitives security pool i source plan ws := by
  obtain ⟨source, receipt, original, poolEq, owner, serialized, _, paired, shape⟩ :=
    ActionAuthorization.owner_of_composition composition atTx present
  have membership := List.of_mem_zip paired
  have meaning := security.action.provider source.job receipt membership.1 membership.2 shape.1
  obtain ⟨plan, accepted⟩ :=
    accepted_use_of_receipt original paired shape meaning security.action.adapter
  obtain ⟨slot, atReceipt⟩ := List.getElem?_of_mem paired
  have use : NativeActionUse p e security.action.native security.action.algorithms source plan slot receipt :=
    ⟨atReceipt, shape, meaning, accepted⟩
  let chosen := security.action.extract use
  let extraction := chosen.2
  obtain ⟨ws, returned, ordered⟩ := extraction.actionProof accepted.verifies.aggregate
  obtain ⟨zero, bound⟩ := extraction.bindingSignature accepted.verifies.binding
  have openings : BundleOpenings Zcash.Primitives.Pallas.group plan.commitments ws := by
    simpa [Plan.commitments, List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  have count : plan.commitments.length < 2 ^ 16 := by
    simpa [Plan.commitments, accepted.inputs.actionCount] using original.selected.size.2
  let message := Hash32.ofWireBytes32 plan.message.val plan.message.property
  have reduce (key : Zcash.Pools.Orchard.Statement.Point)
      (derived : key = Zcash.Primitives.Pallas.group.bindingKey plan.commitments source.tail.balance)
      (opening : ZeroOpening Zcash.Primitives.Pallas.group key)
      (pair : extraction.paired chosen.1 key message (residualOpening ws source.tail.balance) opening.opening)
      (secure : TranscriptNoEquivocation Zcash.Primitives.Pallas.group extraction.paired chosen.1 key message) :
      source.tail.balance = totalNet ws := by
    subst key
    exact conditionalBalance Zcash.Primitives.Pallas.laws openings source.tail.balance count
      original.signed_and_signatures.1 opening pair secure
  have balance := reduce plan.bindingKey accepted.inputs.bindingKey zero
    (extraction.associate ws zero returned bound) extraction.commitmentSecurity
  exact ⟨source, plan, ws, ⟨atTx, present, poolEq, owner, original, accepted.inputs, ordered, serialized.trans balance⟩,
    .recorded use poolEq owner returned bound⟩

/-- Source-exact native batch opening without requiring native authorization
receipts for the parent history, or a second witness selection for accounting. -/
theorem authorizedFamily_of_native {p primitives e}
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen e) (parent : StateInvariant e.before)
    (security : NativeOpeningSecurity p primitives e) :
    Nonempty (AuthorizedFamily e Zcash.Primitives.Pallas.group primitives p.blake
      (NativeSaplingSite p e security) (NativeActionSite p e primitives security)) := by
  obtain ⟨composition, ledger⟩ := nativeCompositionOfInvariant seen parent
  have observed := seen.note.observation
  have projection := composition.original.1.commitments.projection
  refine ⟨AuthorizedFamily.ofSites (fun i tx atTx present => ?_)
    (fun _ _ _ _ atTx present => nativeActionSite composition security atTx present)⟩
  rcases saplingViewAt projection atTx present with ⟨view, indexed⟩ | ⟨view, indexed⟩
  · obtain ⟨source, receipt, plan, use⟩ := nativeV4Use observed composition ledger atTx indexed present
    obtain ⟨ws, hidden⟩ := use.hiddenBalance (security.sapling.legacy i tx view ⟨source, receipt, plan⟩ use)
    exact ⟨ws, saplingOpened_v4 projection atTx (use.transaction.symm ▸ indexed) use.inputs.toSourceFields
      hidden.ordered (use.balance.trans hidden.balance), .v4 use hidden⟩
  · obtain ⟨source, receipt, original, same, owner, balance, _, paired, shape⟩ :=
      SaplingAuthorization.owner_of_composition composition atTx indexed present
    obtain ⟨plan, use⟩ := observed.saplingUse original paired shape
    obtain ⟨ws, hidden⟩ := use.hiddenBalance security.sapling.protocol
      (security.sapling.events i source receipt plan owner use)
    exact ⟨ws, saplingOpened_modern projection atTx (same.symm ▸ indexed) original use.inputs.toSourceFields
      (security.sapling.concrete ▸ hidden.ordered) (balance.trans hidden.balance), .modern atTx owner use hidden⟩

/-- Native monetary replay uses the same witness family as the exact
source-authorized selection, with no second choice of accounting rows. -/
theorem blockOpenings_of_native {p primitives e}
    (seen : Observed p.sha p.blake p.sinsemilla p.pedersen e) (parent : StateInvariant e.before)
    (security : NativeOpeningSecurity p primitives e) :
    Nonempty (BlockOpenings e Zcash.Primitives.Pallas.group primitives p.blake) :=
  (authorizedFamily_of_native seen parent security).map (·.openings)

section
variable {p e primitives} {security : NativeOpeningSecurity p primitives e} {i : Nat} {tx : Transaction}
  (family : AuthorizedFamily e Zcash.Primitives.Pallas.group primitives p.blake
    (NativeSaplingSite p e security) (NativeActionSite p e primitives security))
  (atTx : e.result.commitments.projection.block.transactions[i]? = some tx)
  (present : semanticHasSaplingBundle tx = true)

include atTx present

-- The modern selection still exposes both returns of the designated extractor.
example {view : ActionAuthorization.TxView}
    (indexed : e.result.commitments.projection.view.transactions[i]? = some view.supported) :
    ∃ ws source receipt plan k,
      family.openings.sapling.selected i = some ws ∧ source.transaction = view ∧ source.job.txIndex = i ∧
      SaplingAuthorization.AcceptedUse p.blake e.result e.source.raw source receipt plan ∧
      SaplingAuthorization.Returned security.sapling.modern.extraction
        (SaplingAuthorization.transcript source receipt plan) ws k := by
  obtain ⟨ws, chosen, site⟩ := family.saplingSite atTx present
  obtain ⟨source, receipt, plan, same, owner, use, hidden⟩ := site.modernAt indexed
  obtain ⟨k, returned, _⟩ := hidden.extracted
  exact ⟨ws, source, receipt, plan, k, chosen, same, owner, use, returned⟩

-- Specified V4 proof rows cannot be replaced. The selected rows also have
-- the designated binding return for their own original authorization.
example {view : Zcash.Transaction.V4.View} {expected : Witnesses}
    (indexed : e.result.commitments.projection.view.transactions[i]? = some (.v4 view))
    (designated : ∀ source receipt plan,
      AcceptedV4SaplingUse p.sha p.blake e.before e.source.raw e.source.receivedAt e.result i tx view source receipt plan →
      security.sapling.v4.proofs ⟨source, receipt, plan⟩ = some expected) :
    family.openings.sapling.selected i = some expected ∧
      ∃ source receipt plan k,
        AcceptedV4SaplingUse p.sha p.blake e.before e.source.raw e.source.receivedAt e.result i tx view source receipt plan ∧
        security.sapling.v4.binding ⟨source, receipt, plan⟩ = some k ∧
        security.sapling.v4.paired ⟨source, receipt, plan⟩ expected k := by
  obtain ⟨ws, chosen, site⟩ := family.saplingSite atTx present
  obtain ⟨source, receipt, plan, use, hidden⟩ := site.v4At indexed
  have same := Option.some.inj (hidden.extracted.symm.trans (designated source receipt plan use))
  obtain ⟨k, binding, paired, _⟩ := hidden.bindingReturn
  exact ⟨chosen.trans (congrArg some same), source, receipt, plan, k, use, binding, same ▸ paired⟩

end

-- The smaller accounting projection can coincide even when a physical
-- Spend proof changes. Reusing the original authorized transcript then
-- fails; extracting again at the new site is a separate obligation.
example {p : Interpreters} {left right : Edge} {i j : Nat} {leftTx rightTx : Transaction}
    {ws : Witnesses} {source : SaplingAuthorization.Occurrence} {receipt plan}
    {view : ActionAuthorization.TxView}
    (opened : SaplingOpened left i leftTx ws)
    (owner : source.job.txIndex = i)
    (selected : SaplingAuthorization.AcceptedUse p.blake left.result left.source.raw source receipt plan)
    (sameSpends : rightTx.saplingSpends = leftTx.saplingSpends)
    (sameOutputs : rightTx.saplingCommitments = leftTx.saplingCommitments)
    (sameBalance : rightTx.saplingBalance = leftTx.saplingBalance)
    (atTx : right.result.commitments.projection.block.transactions[i]? = some rightTx)
    (atView : right.result.commitments.projection.view.transactions[i]? = some view.supported)
    (changedProof : ((SaplingAuthorization.componentOf view).spendProofs[j]?).map (·.extract right.source.raw) ≠
      (source.component.spendProofs[j]?).map (·.extract left.source.raw)) :
    SaplingOpened right i rightTx ws ∧
      ¬ SaplingAuthorization.AcceptedUse p.blake right.result right.source.raw source receipt plan := by
  refine ⟨⟨atTx, sameSpends ▸ opened.spendCount, sameOutputs ▸ opened.outputCount,
    fun hit => opened.spendAt (sameSpends ▸ hit), fun hit => opened.outputAt (sameOutputs ▸ hit),
    sameBalance.trans opened.balance⟩, ?_⟩
  intro reused
  have viewEq := modernView_injective (Option.some.inj (reused.original.original.symm.trans (owner.symm ▸ atView)))
  have rawEq := selected.original.bytes.symm.trans reused.original.bytes
  apply changedProof
  rw [← viewEq, ← rawEq]
  rfl

end Zcash.Chain.Historical.Monetary
