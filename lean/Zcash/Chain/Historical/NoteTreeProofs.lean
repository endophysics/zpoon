module

public import Zcash.Chain.Historical.PoolCompositionProofs
public import Zcash.Chain.Historical.NoteTreeSpec
public import Zcash.Validation.Historical.NoteTreeOccurrenceProofs
public import Zcash.Validation.Historical.NoteTreeNativeSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (decodeBase encodeBase decodeBase_encodeBase encodeBase_value)
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open NoteTreeOccurrences (Pool Occurrence fromOriginal)
open NoteTreeValidation (TreeRepresents)

private theorem finish_installs_compared {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    acceptPrepared scope.prepared result.completion = .ok result.after := by
  obtain ⟨_, _, _, read, _, finalized⟩ := finish_success_steps blake scope receipts result accepted
  obtain ⟨_, compared, installed⟩ := CheckedHistory.finalize_success_completion finalized
  have same := Except.ok.inj (compared.symm.trans read)
  simpa only [same] using installed

/-- Both pool instances use their own checked parent, ordered raw stream,
compared cache, and installed slice. Receipt truth for either native
whole-tree append (or the native MMR append) is not a premise. -/
theorem finish_preserves_noteTree {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : Prepared} {receipts : List Receipt} {result : Accepted} (pool : Pool)
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result)
    (active : NoteTreeValidation.Pool.active pool scope.prepared = true)
    (parent : TreeRepresents sinsemilla earlier (NoteTreeValidation.Pool.parent pool scope.prepared.before).current) :
    SourceTreeExtension sinsemilla pool scope.commitments.projection
      (NoteTreeValidation.Pool.parent pool scope.prepared.before).current
      (NoteTreeValidation.Pool.parent pool result.after).current earlier := by
  obtain ⟨notes, _, _, _, _, _, planned, built, _, _, _⟩ := finish_success_plans blake scope receipts result accepted
  obtain ⟨aPrepared, iPrepared⟩ := NoteTreeValidation.prepare_pools (planNotes_success planned).2.1
  obtain ⟨_, aBuilt, iBuilt⟩ := NoteTreeValidation.plan_success built
  have installed := finish_installs_compared accepted
  have derives (candidate : Option NoteTreeValidation.Input) (tree : TreeState)
      (ready : NoteTreeValidation.preparePool pool scope.prepared scope.commitments.projection = .ok candidate)
      (computed : ∀ input, candidate = some input →
        Plan.eval (combine sinsemilla)
          (NoteTreeValidation.buildPool (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots) input) = .ok tree) :
      SourceTreeExtension sinsemilla pool scope.commitments.projection
        (NoteTreeValidation.Pool.parent pool scope.prepared.before).current tree earlier := by
    obtain ⟨input, selected, exactSource⟩ := NoteTreeValidation.preparePool_active ready active
    have before := exactSource.parent.symm ▸ parent
    have kept := NoteTreeValidation.buildPool_represents before
      (Codec.decode_iff.mpr exactSource.format) (computed input selected)
    refine ⟨input.leaves, ?_, kept, ?_⟩
    · simpa only [exactSource.parent] using exactSource.commitments
    · obtain ⟨_, _, oldCount, _⟩ := parent
      obtain ⟨_, _, nextCount, _⟩ := kept
      simp [nextCount, oldCount]
  cases pool with
  | orchard =>
    have effect := (acceptPrepared_success_orchard _ _ _ installed).1.2.2
    simp only [NoteTreeValidation.Pool.active] at active
    simp only [active, ↓reduceIte] at effect
    simpa only [NoteTreeValidation.Pool.parent, effect.2.1] using
      derives notes.inputs.orchard result.completion.orchard aPrepared aBuilt
  | ironwood =>
    have effect := (acceptPrepared_success_ironwood _ _ _ installed).1.2.2
    simp only [NoteTreeValidation.Pool.active] at active
    simp only [active, ↓reduceIte] at effect
    simpa only [NoteTreeValidation.Pool.parent, effect.2.1] using
      derives notes.inputs.ironwood result.completion.ironwood iPrepared iBuilt

/-- The selected MMR candidate leaf came from that completion. The previous
root/header commitment is checked by the existing retained-parent consumer. -/
theorem finish_noteTree_history {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    SourceHeaderCommitment scope.prepared result.completion.sapling.root result.completion.blockCommitment ∧
    ∃ selected candidate,
      CheckedHistory.selectWindows scope.prepared = .ok selected ∧
      CheckedHistory.candidateLeaf scope.prepared result.completion selected.next = .ok candidate ∧
      ∀ window leaf, selected.next = some window → candidate = some (window, leaf) →
        Zcash.Commitments.History.SourceLeaf window.epoch.format
          (CheckedHistory.sourceLeafFields window.epoch.format (scope.prepared.before.height + 1)
            scope.prepared.block (CheckedHistory.PoolRoots.ofCompletion result.completion)) leaf := by
  have installed := finish_installs_compared accepted
  obtain ⟨_, _, _, exactFold, _, finalized⟩ := finish_success_steps blake scope receipts result accepted
  obtain ⟨selected, completion, _, candidate, _, _, policy, folded, _, _, leaf, _, _, _⟩ :=
    CheckedHistory.finalize_success_stages finalized
  have same : completion = result.completion :=
    Except.ok.inj ((CheckedHistory.readCompletion_ok folded).2.symm.trans exactFold)
  subst completion
  refine ⟨acceptPrepared_success_header_commitment _ _ _ installed, selected, candidate,
    policy, leaf, ?_⟩
  intro window node selection present
  rw [selection, present] at leaf
  exact CheckedHistory.candidateLeaf_sound leaf

/-- Every field committed by the selected leaf is read from the installed
state in that format, including both modern roots in a v3 leaf. -/
theorem finish_leaf_matches_installed {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    ∃ selection candidate,
      CheckedHistory.selectWindows scope.prepared = .ok selection ∧
      CheckedHistory.candidateLeaf scope.prepared result.completion selection.next = .ok candidate ∧
      ∀ window leaf, selection.next = some window → candidate = some (window, leaf) →
        (window.epoch.format ≠ .v1 → scope.prepared.era.hasOrchard = true) →
        (window.epoch.format = .v3 → scope.prepared.era.hasIronwood = true) →
        Zcash.Commitments.History.SourceLeaf window.epoch.format
          (CheckedHistory.sourceLeafFields window.epoch.format (scope.prepared.before.height + 1)
            scope.prepared.block (CheckedHistory.PoolRoots.ofState result.after)) leaf := by
  obtain ⟨_, selection, candidate, chosen, formed, source⟩ := finish_noteTree_history accepted
  refine ⟨selection, candidate, chosen, formed, ?_⟩
  intro window leaf selected found orchard ironwood
  rw [← CheckedHistory.accepted_leaf_roots (finish_installs_compared accepted) orchard ironwood]
  exact source window leaf selected found

/-- The native verification and other-pool meanings still apply to the exact
accepted schedule. The four compared append operations only need coverage
and shape; their mathematical meaning is supplied by the checked builds. -/
theorem finish_nonTreeNativeMeanings {blake : Blake2b256.Interpretation} {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (native : ∀ job receipt, (job, receipt) ∈ scope.prepared.jobs.zip receipts →
      job.kind ≠ .historyAppend → job.kind ≠ .orchardAppend → job.kind ≠ .ironwoodAppend → job.kind ≠ .saplingAppend →
      SourceNativeJob primitives
        (nextNativeContext raw scope.prepared.before scope.prepared.block scope.prepared.era) job receipt) :
    NoteTreeValidation.ExactNonTreeNativeMeanings primitives
      (nextNativeContext raw scope.prepared.before scope.prepared.block scope.prepared.era)
      scope.prepared scope.prepared.jobs receipts := by
  obtain ⟨_, _, _, _, _, finalized⟩ := finish_success_steps blake scope receipts result accepted
  exact ⟨finalizePrepared_success_exact_shapes _ _ _ (CheckedHistory.finalize_refines finalized), native⟩

/-- Rebind a local append index to its exact original `cmx` and the final
leaf position, even when another occurrence has exactly the same bytes. -/
theorem SourceTreeExtension.original_at {sinsemilla : Sinsemilla} {pool : Pool}
    {projection : MixedBlockProjection.Projection} {before after : TreeState} {earlier : List Node}
    {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation} {cursor : Zcash.Encoding.Fields.Cursor}
    (extension : SourceTreeExtension sinsemilla pool projection before after earlier)
    (source : MixedBlockProjection.Source sha blake cursor projection)
    {offset : Nat} {occurrence : Occurrence}
    (found : (fromOriginal pool before.leafCount projection)[offset]? = some occurrence) :
    ∃ appended node,
      TreeRepresents sinsemilla (earlier ++ appended) after ∧
      (earlier ++ appended)[occurrence.position]? = some node ∧
      occurrence.position = before.leafCount + offset ∧ occurrence.pool = pool ∧
      decodeBase occurrence.value = some node ∧
      occurrence.cmxSpan.ValidFor cursor.bytes ∧ occurrence.cmxSpan.extract cursor.bytes = nodeBytes node := by
  obtain ⟨appended, committed, represented, advancedCount⟩ := extension
  rw [← NoteTreeOccurrences.fromOriginal_ordered pool before.leafCount projection] at committed
  obtain ⟨_, _, _, owner, position, _, _, _⟩ := NoteTreeOccurrences.fromOriginal_at found
  obtain ⟨valid, raw⟩ := NoteTreeOccurrences.fromOriginal_wire source found
  have readback := congrArg (fun (values : List Hash32) => values[offset]?) committed
  rw [List.getElem?_map, List.getElem?_map, found] at readback
  cases nodeEq : appended[offset]? with
  | none => simp [nodeEq] at readback
  | some node =>
    have value : encodeBase node = occurrence.value := by simpa [nodeEq] using readback
    refine ⟨appended, node, represented, ?_, position, owner, ?_, valid, ?_⟩
    · have length : before.leafCount = earlier.length := by
        obtain ⟨_, _, nextCount, _⟩ := represented
        simp only [List.length_append] at nextCount
        omega
      rw [position, length, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa using nodeEq
    · rw [← value, decodeBase_encodeBase]
    · have numeric : (encodeBase node).toNat = node.val := encodeBase_value node
      rw [raw, ← value, Zcash.Types.Hash32.toWireBytes, Zcash.Types.Hash32.appendWireBytes, numeric]
      rfl

end Zcash.Validation.Historical.MixedBlockValidation
