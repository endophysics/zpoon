module

public import Zcash.Chain.Historical.NoteTreeActionProofs

public section

namespace Downstream.NoteTrees

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open NoteTreeValidation (TreeRepresents)
open NoteTreeOccurrences (Pool Occurrence fromOriginal)

/-- Recover any particular original Action commitment after real mixed
completion. Its transaction and Action ordinals are checked against the
original transaction's prepared event, while the parent sequence is an
explicit proof witness for the selected pool alone. -/
theorem installedOccurrence {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation}
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {before : State} {raw : ByteArray} {receivedAt : Nat}
    {scope : MixedBlockValidation.Prepared} {result : Accepted} {receipts : List Receipt}
    (prepared : prepare sha blake before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) (reachable : AcceptedHistory before)
    (pool : Pool) (active : NoteTreeValidation.Pool.active pool scope.prepared = true)
    (earlier : List Node)
    (parent : TreeRepresents sinsemilla earlier (NoteTreeValidation.Pool.parent pool scope.prepared.before).current)
    (offset : Nat) (occurrence : Occurrence)
    (found : (fromOriginal pool (NoteTreeValidation.Pool.parent pool scope.prepared.before).current.leafCount
      scope.commitments.projection)[offset]? = some occurrence) :
    ∃ appended node event,
      TreeRepresents sinsemilla (earlier ++ appended) (NoteTreeValidation.Pool.parent pool result.after).current ∧
      (earlier ++ appended)[occurrence.position]? = some node ∧
      occurrence.position = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current.leafCount + offset ∧
      occurrence.cmxSpan.extract raw = nodeBytes node ∧
      event.transactionIndex = occurrence.transactionIndex ∧
      (NoteTreeOccurrences.eventCommitments pool event)[occurrence.actionIndex]? = some occurrence.value := by
  have extension := finish_preserves_noteTree pool accepted active parent
  have source := (prepare_success_source sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope prepared).commitments.projection
  obtain ⟨appended, node, tree, placed, position, _, _, _, bytes⟩ := extension.original_at source found
  have composition := (UtxoProvenance.MixedStepObservation.pure prepared accepted).poolComposition reachable
  have binding := (finish_success_steps blake scope receipts result accepted).2.1
  have readback : (fromOriginal pool (NoteTreeValidation.Pool.parent pool scope.prepared.before).current.leafCount
      result.commitments.projection)[offset]? = some occurrence := by
    simpa only [Accepted.commitments, binding] using found
  obtain ⟨_, event, _, _, ordinal, commitment⟩ := NoteTreeOccurrences.fromOriginal_eventAt composition.1 readback
  exact ⟨appended, node, event, tree, placed, position, bytes, ordinal, commitment⟩

/-- Join the verified instance and the installed node at the same original
site from a successful step. Neither case needs Action witness extraction. -/
theorem installedVerifiedAction {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation}
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen} {before : State} {raw : ByteArray} {receivedAt : Nat}
    {scope : MixedBlockValidation.Prepared} {result : Accepted} {receipts : List Receipt}
    {group decoder algorithms source plan} {action : ActionAuthorization.ActionUse}
    (prepared : prepare sha blake before ⟨raw, 0, raw.size⟩ receivedAt = .ok scope)
    (installed : finish blake sinsemilla pedersen scope receipts = .ok result)
    (verified : ActionAuthorization.AcceptedUse group decoder blake algorithms source scope.prepared
      scope.commitments.projection raw receipts plan)
    (active : NoteTreeValidation.Pool.active source.pool.notePool scope.prepared = true)
    (earlier : List Node)
    (parent : TreeRepresents sinsemilla earlier
      (NoteTreeValidation.Pool.parent source.pool.notePool scope.prepared.before).current)
    {index : Nat} (selected : plan.actions[index]? = some action) :
    ∃ offset occurrence appended,
      (fromOriginal source.pool.notePool (NoteTreeValidation.Pool.parent source.pool.notePool scope.prepared.before).current.leafCount
        scope.commitments.projection)[offset]? = some occurrence ∧
      occurrence.transactionIndex = source.job.txIndex ∧ occurrence.actionIndex = index ∧
      TreeRepresents sinsemilla (earlier ++ appended)
        (NoteTreeValidation.Pool.parent source.pool.notePool result.after).current ∧
      (earlier ++ appended)[occurrence.position]? = some action.inputs.cmx ∧
      occurrence.position = (NoteTreeValidation.Pool.parent source.pool.notePool scope.prepared.before).current.leafCount + offset ∧
      occurrence.cmxSpan.extract raw = nodeBytes action.inputs.cmx := by
  have extension := finish_preserves_noteTree source.pool.notePool installed active parent
  have bound := (prepare_success_source sha blake before ⟨raw, 0, raw.size⟩ receivedAt scope prepared).commitments.projection
  exact extension.verified_action_at bound verified rfl selected

/-- At a joint active step the two different parent representations extend
independently. The MMR consumer names the same completion's root inputs. -/
theorem bothPools {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : MixedBlockValidation.Prepared} {result : Accepted} {receipts : List Receipt}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result)
    (orchardActive : scope.prepared.era.hasOrchard = true) (ironwoodActive : scope.prepared.era.hasIronwood = true)
    (oldOrchard oldIronwood : List Node)
    (orchard : TreeRepresents sinsemilla oldOrchard scope.prepared.before.orchard.current)
    (ironwood : TreeRepresents sinsemilla oldIronwood scope.prepared.before.ironwood.current) :
    SourceTreeExtension sinsemilla .orchard scope.commitments.projection
      scope.prepared.before.orchard.current result.after.orchard.current oldOrchard ∧
    SourceTreeExtension sinsemilla .ironwood scope.commitments.projection
      scope.prepared.before.ironwood.current result.after.ironwood.current oldIronwood ∧
    ∃ (selection : CheckedHistory.Selection), ∃ candidate,
      CheckedHistory.candidateLeaf scope.prepared result.completion selection.next = .ok candidate ∧
      ∀ window leaf, selection.next = some window → candidate = some (window, leaf) →
        Zcash.Commitments.History.SourceLeaf window.epoch.format
          (CheckedHistory.sourceLeafFields window.epoch.format (scope.prepared.before.height + 1)
            scope.prepared.block (CheckedHistory.PoolRoots.ofState result.after)) leaf := by
  obtain ⟨selection, candidate, _, formed, handoff⟩ := finish_leaf_matches_installed accepted
  exact ⟨finish_preserves_noteTree .orchard accepted orchardActive orchard,
    finish_preserves_noteTree .ironwood accepted ironwoodActive ironwood, selection, candidate, formed,
    fun window leaf chosen found => handoff window leaf chosen found (fun _ => orchardActive) (fun _ => ironwoodActive)⟩

end Downstream.NoteTrees
