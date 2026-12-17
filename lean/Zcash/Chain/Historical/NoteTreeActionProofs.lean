module

public import Zcash.Chain.Historical.NoteTreeProofs
public import Zcash.Validation.Historical.ActionAuthorizationProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Pools.Orchard.NoteTree
open Zcash.Chain.Historical (AcceptedHistory)

/-- The two roles are selected independently, but identify the same physical
bundle for a fixed original transaction. -/
def ActionAuthorization.Pool.notePool : ActionAuthorization.Pool → NoteTreeOccurrences.Pool
  | .orchard => .orchard
  | .ironwood => .ironwood

private theorem noteRegion (pool : ActionAuthorization.Pool) (tx : ActionAuthorization.TxView) :
    NoteTreeOccurrences.component pool.notePool tx.supported = tx.region pool := by
  cases pool <;> cases tx <;> rfl

/-- Reuse the owning statement receipt under the checked installation's
residual contract, not the compatibility premise for all native operations. -/
theorem UtxoProvenance.MixedStepObservation.actionAuthorizationFromNonTree
    {group : Zcash.Pools.Orchard.Statement.GroupOps} {decoder : ActionAuthorization.PointDecoder}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : ActionAuthorization.Algorithms}
    {primitives : HistoricalPrimitives} {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {pool : ActionAuthorization.Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : UtxoProvenance.MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before)
    (native : NoteTreeValidation.ExactNonTreeNativeMeanings primitives
      (nextNativeContext raw before result.commitments.projection.block result.prepared.era)
        result.prepared result.prepared.jobs result.receipts)
    (adapter : ActionAuthorization.AdapterMeaning group decoder hash algorithms primitives before raw result.prepared
      result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : ActionAuthorization.Occurrence) (plan : ActionAuthorization.Plan),
      source.pool = pool ∧ source.job.txIndex = ordinal ∧
      ActionAuthorization.AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection
        raw result.receipts plan := by
  obtain ⟨source, receipt, original, owner, index, _, _, paired, shape⟩ :=
    observed.actionAuthorizationOwner parent atTx present
  have verification : source.job.kind = .orchardVerify ∨ source.job.kind = .ironwoodVerify := by
    rw [original.selected.kind]
    cases source.pool <;> simp [ActionAuthorization.Pool.jobKind]
  have meaning := native.2 source.job receipt paired
    (by rcases verification with h | h <;> simp [h]) (by rcases verification with h | h <;> simp [h])
    (by rcases verification with h | h <;> simp [h]) (by rcases verification with h | h <;> simp [h])
  obtain ⟨plan, accepted⟩ := ActionAuthorization.accepted_use_of_receipt original paired shape meaning adapter
  exact ⟨source, plan, owner, index, accepted⟩

/-- Recover the installed node at the verified Action's exact original
transaction and Action ordinals. Equal `cmx` values cannot substitute for
a different pool or occurrence. This uses no extraction premise. -/
theorem MixedBlockValidation.SourceTreeExtension.verified_action_at
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {sinsemilla : Sinsemilla}
    {pool : NoteTreeOccurrences.Pool} {projection : MixedBlockProjection.Projection}
    {before after : TreeState} {earlier : List Node} {raw : ByteArray}
    {group decoder algorithms source prepared receipts plan} {use : ActionAuthorization.ActionUse}
    {index : Nat}
    (extension : MixedBlockValidation.SourceTreeExtension sinsemilla pool projection before after earlier)
    (bound : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (authorized : ActionAuthorization.AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan)
    (samePool : source.pool.notePool = pool) (selected : plan.actions[index]? = some use) :
    ∃ offset occurrence appended,
      (NoteTreeOccurrences.fromOriginal pool before.leafCount projection)[offset]? = some occurrence ∧
      occurrence.transactionIndex = source.job.txIndex ∧ occurrence.actionIndex = index ∧
      NoteTreeValidation.TreeRepresents sinsemilla (earlier ++ appended) after ∧
      (earlier ++ appended)[occurrence.position]? = some use.inputs.cmx ∧
      occurrence.position = before.leafCount + offset ∧
      occurrence.cmxSpan.extract raw = nodeBytes use.inputs.cmx := by
  have region : NoteTreeOccurrences.component pool source.transaction.supported = some source.component := by
    rw [← samePool, noteRegion]
    exact authorized.original.selected.region
  have chosen : NoteTreeOccurrences.selected pool source.transaction.supported = some (source.component, source.tail) := by
    simp [NoteTreeOccurrences.selected, region, authorized.original.selected.tail]
  obtain ⟨action, _, atAction, _, input, _, _⟩ := authorized.verifiedActionAt selected
  have site : NoteTreeOccurrences.OriginalSite pool projection.view source.job.txIndex index source.tail action :=
    ⟨source.transaction.supported, source.component, authorized.original.original, chosen, atAction⟩
  obtain ⟨offset, occurrence, found, tx, ordinal, _, value, _⟩ :=
    NoteTreeOccurrences.fromOriginal_complete before.leafCount (projection := projection) site
  obtain ⟨appended, node, tree, located, position, _, canonical, _, bytes⟩ := extension.original_at bound found
  rw [value, input.cmx] at canonical
  cases Option.some.inj canonical
  exact ⟨offset, occurrence, appended, found, tx, ordinal, tree, located, position, bytes⟩

end Zcash.Validation.Historical
