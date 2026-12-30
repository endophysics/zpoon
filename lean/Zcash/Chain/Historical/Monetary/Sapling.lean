module

public import Zcash.Chain.Historical.Monetary.Witness
public import Zcash.Chain.Historical.BranchSpec
public import Zcash.Chain.Historical.SaplingLifecycle.V4Accepted
public import Zcash.Chain.Historical.SaplingLocalSelected

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
local notation "SaplingSpend" => Zcash.Pools.Sapling.Spend
open Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Pedersen.Protocol (tree)
open SaplingAuthorization SaplingHistory UtxoProvenance
open ActionAuthorization (TxView)

/-- The projections keep separate Spend and Output orders, including
output-only coinbase. Every statement uses the very list counted by the net. -/
structure SaplingOpened (e : Branch.Edge) (ordinal : Nat) (tx : Transaction) (ws : Witnesses) : Prop where
  atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx
  spendCount : tx.saplingSpends.length = ws.spends.length
  outputCount : tx.saplingCommitments.length = ws.outputs.length
  spendAt : ∀ {i : Nat} {spend : SaplingSpend}, tx.saplingSpends[i]? = some spend →
    ∃ inputs w, ws.spends[i]? = some w ∧ SpendMeaning Coordinates.group Concrete.primitives inputs w ∧
      decodeBase spend.anchor = some inputs.anchor ∧ spend.nullifier = (Concrete.derive w).nullifier
  outputAt : ∀ {i : Nat} {cmu : Hash32}, tx.saplingCommitments[i]? = some cmu →
    ∃ inputs w, ws.outputs[i]? = some w ∧ OutputMeaning Coordinates.group Concrete.primitives inputs w ∧
      decodeBase cmu = some inputs.cmu
  balance : tx.saplingBalance = ws.net

/-- Preserve all wire entries in the transaction's two original streams. -/
def saplingValues (tx : Transaction) (ws : Witnesses) : PoolValues :=
  ⟨List.zip (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) (ws.spends.map (·.value.toNat)),
    List.zip tx.saplingCommitments (ws.outputs.map (·.value.toNat))⟩

variable {e : Branch.Edge} {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
  {ordinal : Nat} {tx : Transaction} {ws : Witnesses} {plan : Plan}

theorem SaplingOpened.values (opened : SaplingOpened e ordinal tx ws) :
    (saplingValues tx ws).Readback (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier)
      tx.saplingCommitments tx.saplingBalance := by
  have spends : (tx.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier).length =
      (ws.spends.map (·.value.toNat)).length := by
    simpa only [List.length_map] using opened.spendCount
  have outputs : tx.saplingCommitments.length = (ws.outputs.map (·.value.toNat)).length := by
    simpa only [List.length_map] using opened.outputCount
  refine ⟨(exactZip spends).1, (exactZip outputs).1, ?_⟩
  rw [opened.balance, PoolValues.net, PoolValues.spendValue, PoolValues.outputValue, saplingValues]
  dsimp only
  rw [exactZip_values spends, exactZip_values outputs]
  simp only [Witnesses.net, totalNet, spendValues, outputValues, List.map_map, Function.comp_def] <;> rfl

private theorem spendKey {i : SpendInputs} {w : SpendWitness} {spend : SaplingSpend}
    (meaning : SpendMeaning Coordinates.group Concrete.primitives i w) (key : i.nullifier = spend.nullifier) :
    spend.nullifier = (Concrete.derive w).nullifier := key.symm.trans (Concrete.spendEquations meaning).nullifier

/-- Common normalization for a modern plan already opened from its exact
native transcript or from the local Groth16 proof equations and setup. -/
theorem saplingOpened_modern {source : SaplingAuthorization.Occurrence}
    (projection : MixedBlockProjection.Source sha hash ⟨e.source.raw, 0, e.source.raw.size⟩
      e.result.commitments.projection)
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atView : e.result.commitments.projection.view.transactions[ordinal]? = some source.transaction.supported)
    (original : source.Original e.result.prepared e.result.commitments.projection e.source.raw)
    (fields : SourceFields Coordinates.group source plan.toFields)
    (order : Ordered Coordinates.group Concrete.primitives plan ws)
    (balance : tx.saplingBalance = ws.net) : SaplingOpened e ordinal tx ws := by
  have readback := modernReadback projection atTx atView
  have spendCount : tx.saplingSpends.length = source.component.spends.length := by
    rw [readback.1]
    change (Occurrence.projectedSpends source.component).length = _
    cases h : source.component.anchor with
    | none => simp [Occurrence.projectedSpends, h,
        (SaplingAuthorization.Occurrence.anchor_absent_iff_no_spends original).mp h]
    | some anchor => simp [Occurrence.projectedSpends, h]
  have outputCount : tx.saplingCommitments.length = source.component.outputs.length := by
    rw [readback.2, List.length_map]; rfl
  refine ⟨atTx, spendCount.trans (fields.spends.lengths.trans order.spends.lengths),
    outputCount.trans (fields.outputs.lengths.trans order.outputs.lengths), ?_, ?_, balance⟩
  · intro j spend atSpend
    obtain ⟨row, span, hit, anchor, nullifier⟩ := modernSpendAt projection atTx atView atSpend
    obtain ⟨i, atInput, input⟩ := fields.spends.atLeft hit
    obtain ⟨w, chosen, meaning⟩ := order.spends.atLeft atInput
    have decoded := input.shared
    change source.component.anchor = some (spend.anchor, span) at anchor
    rw [anchor] at decoded
    exact ⟨i, w, chosen, meaning, decoded, spendKey meaning (input.nullifier.trans nullifier)⟩
  · intro j cmu atOutput
    obtain ⟨row, hit, key⟩ := modernOutputAt projection atTx atView atOutput
    obtain ⟨i, atInput, input⟩ := fields.outputs.atLeft hit
    obtain ⟨w, chosen, meaning⟩ := order.outputs.atLeft atInput
    exact ⟨i, w, chosen, meaning, key ▸ input.cmu⟩

/-- V4 retains the original per-Spend anchor instead of using the modern
shared-anchor rule. No V4 extraction is inferred from NU6.3 activation. -/
theorem saplingOpened_v4 {source : SaplingV4.Occurrence}
    (projection : MixedBlockProjection.Source sha hash ⟨e.source.raw, 0, e.source.raw.size⟩
      e.result.commitments.projection)
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atView : e.result.commitments.projection.view.transactions[ordinal]? = some (.v4 source.transaction))
    (fields : SaplingV4.SourceFields Coordinates.group source plan.toFields)
    (order : Ordered Coordinates.group Concrete.primitives plan ws)
    (balance : tx.saplingBalance = ws.net) : SaplingOpened e ordinal tx ws := by
  obtain ⟨spends, outputs⟩ := transactionReadback projection atTx atView
  change tx.saplingSpends = source.transaction.spends.map (fun x => ⟨x.anchor, x.nullifier⟩) at spends
  have outputs' : tx.saplingCommitments = source.transaction.saplingOutputs.map (·.cmu) := by
    simpa [sourceCommitments, SaplingTreeOccurrences.outputs, List.map_map, Function.comp_def] using outputs
  refine ⟨atTx, ?_, ?_, ?_, ?_, balance⟩
  · rw [spends, List.length_map]; exact fields.spends.lengths.trans order.spends.lengths
  · rw [outputs', List.length_map]; exact fields.outputs.lengths.trans order.outputs.lengths
  · intro j spend atSpend
    rw [spends, List.getElem?_map] at atSpend
    obtain ⟨row, hit, eq⟩ := Option.map_eq_some_iff.mp atSpend
    obtain ⟨i, atInput, input⟩ := fields.spends.atLeft hit
    obtain ⟨w, chosen, meaning⟩ := order.spends.atLeft atInput
    subst spend
    exact ⟨i, w, chosen, meaning, input.anchor, spendKey meaning input.nullifier⟩
  · intro j cmu atOutput
    rw [outputs', List.getElem?_map] at atOutput
    obtain ⟨row, hit, eq⟩ := Option.map_eq_some_iff.mp atOutput
    obtain ⟨i, atInput, input⟩ := fields.outputs.atLeft hit
    obtain ⟨w, chosen, meaning⟩ := order.outputs.atLeft atInput
    exact ⟨i, w, chosen, meaning, eq ▸ input.cmu⟩

/-- One batch extraction over the original transaction, including an
output-only transaction. No selection by a Spend is required. -/
theorem saplingOpened_of_native {blocks : List CheckedHistory.AcceptedOccurrence} {view : TxView}
    {model : BalanceModel}
    (history : FixedSaplingHistory sha hash tree blocks e.before)
    (observed : FixedSaplingStep sha hash tree e.before e.source.raw e.source.receivedAt e.result)
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atView : e.result.commitments.projection.view.transactions[ordinal]? = some view.supported)
    (present : semanticHasSaplingBundle tx = true) (concrete : model.primitives = Concrete.primitives)
    (protocol : model.Protocol Coordinates.group) (events : SaplingEventsAt model hash e.result e.source.raw ordinal) :
    ∃ ws, SaplingOpened e ordinal tx ws := by
  obtain ⟨source, receipt, plan, checked⟩ := observed.accounted history atTx atView present
  obtain ⟨ws, hidden⟩ := checked.use.hiddenBalance protocol (events _ _ _ checked.owner checked.use)
  exact ⟨ws, saplingOpened_modern checked.composition.original.1.commitments.projection atTx
    (checked.same.symm ▸ atView) checked.use.original checked.use.inputs.toSourceFields
    (concrete ▸ hidden.ordered) (checked.balance.trans hidden.balance)⟩

theorem saplingOpened_of_nativeV4 {blocks : List CheckedHistory.AcceptedOccurrence}
    {view : Zcash.Transaction.V4.View} {model : SaplingV4.BalanceModel} {alg : Algorithms} {red : RedJubjubPrimitives}
    (history : FixedSaplingHistory sha hash tree blocks e.before)
    (observed : FixedSaplingStep sha hash tree e.before e.source.raw e.source.receivedAt e.result)
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (atView : e.result.commitments.projection.view.transactions[ordinal]? = some (.v4 view))
    (present : semanticHasSaplingBundle tx = true)
    (events : SaplingV4EventsAt model alg red sha hash e.before e.source.raw e.source.receivedAt e.result ordinal tx view) :
    ∃ ws, SaplingOpened e ordinal tx ws := by
  obtain ⟨src, receipt, plan, checked⟩ := observed.observation.saplingV4Use history.mixed.poolHistory.1 atTx atView present
  obtain ⟨ws, hidden⟩ := checked.hiddenBalance (events ⟨src, receipt, plan⟩ checked)
  exact ⟨ws, saplingOpened_v4 checked.composition.original.1.commitments.projection atTx
    (checked.transaction.symm ▸ atView) checked.inputs.toSourceFields hidden.ordered (checked.balance.trans hidden.balance)⟩

/-- The local returned assignment is projected once, not re-extracted from
native receipts. The site selection can come from the joint full-local route. -/
theorem saplingOpened_of_local {keys artifact c r a} {accepted : SaplingGroth16.LocalAccepted keys}
    {site : SaplingGroth16.LocalSite keys} (same : accepted.result = e.result)
    (projection : MixedBlockProjection.Source sha hash ⟨e.source.raw, 0, e.source.raw.size⟩
      accepted.result.commitments.projection)
    (opened : SaplingGroth16.OpenedBundle accepted e.source.raw ordinal tx site (artifact := artifact) c r a) :
    SaplingOpened e ordinal tx (c.project a) := by
  cases site with
  | modern src checked =>
    exact saplingOpened_modern (same ▸ projection) (same ▸ opened.selected.atTx)
      (same ▸ opened.selected.view) (same ▸ opened.selected.original) checked.signatures.fields
      opened.ordered opened.balance
  | v4 src checked =>
    exact saplingOpened_v4 (same ▸ projection) (same ▸ opened.selected.atTx)
      (same ▸ opened.selected.view) checked.fields opened.ordered opened.balance

end Zcash.Chain.Historical.Monetary
