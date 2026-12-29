module

public import Zcash.Chain.Historical.SaplingTreeSpec
public import Zcash.Chain.Historical.NoteTreeProofs
public import Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
public import Zcash.Validation.Historical.SaplingTreeValidationProofs
public import Zcash.Pools.Sapling.NoteTree.CompressionProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Sapling.Statement (encodeBase decodeBase decodeBase_encodeBase encodeBase_value)
open Zcash.Pools.Orchard.NoteTree (Plan Sinsemilla)
open SaplingTreeValidation (TreeRepresents)
open SaplingTreeOccurrences (Occurrence fromOriginal)

/-- An installed step retains its actual computation as well as independent
source, state and header rules. The parent representation is needed only for
the final extension, not for checking the cache or establishing installation. -/
structure SaplingInstallation (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (pedersen : Pedersen) (before : State) (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (result : Accepted) : Prop where
  source : Source sha blake before cursor receivedAt result
  installed : result.after.sapling.current = result.completion.sapling
  computed : Plan.eval (combine pedersen)
    (SaplingTreeValidation.plan result.prepared result.commitments.projection) = .ok result.after.sapling.current
  header : SourceHeaderCommitment result.prepared result.after.sapling.current.root result.completion.blockCommitment
  history : ∃ selection candidate,
    CheckedHistory.selectWindows result.prepared = .ok selection ∧
    CheckedHistory.candidateLeaf result.prepared result.completion selection.next = .ok candidate ∧
    ∀ window leaf, selection.next = some window → candidate = some (window, leaf) →
      Zcash.Commitments.History.SourceLeaf window.epoch.format
        (CheckedHistory.sourceLeafFields window.epoch.format (before.height + 1)
          result.commitments.projection.block
          { CheckedHistory.PoolRoots.ofCompletion result.completion with sapling := result.after.sapling.current.root }) leaf

/-- The completed receipt fold is an equality check. The parent and next
history plans both see the computed tree, with no native-meaning hypothesis. -/
theorem finish_saplingInstallation {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation}
    {sinsemilla : Sinsemilla} {pedersen : Pedersen} {before : State} {cursor : Zcash.Encoding.Fields.Cursor}
    {receivedAt : Nat} {scope : Prepared} {receipts : List Receipt} {result : Accepted}
    (prepared : PreparedSource sha blake before cursor receivedAt scope)
    (accepted : finish blake sinsemilla pedersen scope receipts = .ok result) :
    SaplingInstallation sha blake pedersen before cursor receivedAt result := by
  have src := finish_success_source sha blake before cursor receivedAt scope receipts result prepared accepted
  obtain ⟨_, _, _, _, binding, _, _, _, _, _, _, tree⟩ := finish_success_plans blake scope receipts result accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := src.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, installed, _⟩ := effects
  obtain ⟨header, selection, candidate, chosen, formed, leaf⟩ := finish_noteTree_history accepted
  refine ⟨src, installed, ?_, ?_, selection, candidate, ?_, ?_, ?_⟩
  · simpa only [Accepted.prepared, Accepted.commitments, binding, installed] using tree
  · simpa only [Accepted.prepared, binding, installed] using header
  · simpa only [Accepted.prepared, binding] using chosen
  · simpa only [Accepted.prepared, binding] using formed
  · intro window node selected present
    simpa only [Accepted.commitments, binding, installed, prepared.binding.1,
      prepared.binding.2.1, CheckedHistory.PoolRoots.ofCompletion] using leaf window node selected present

variable {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation} {pedersen : Pedersen}
  {before : State} {cursor : Zcash.Encoding.Fields.Cursor} {receivedAt : Nat} {result : Accepted}

/-- Syntax, local geometry, the exact source inventory and two independent
root checks follow even for a supplied state without known ancestors. -/
theorem computedSapling_cache
    (binding : result.prepared.before = before)
    (computed : Plan.eval (combine pedersen)
      (SaplingTreeValidation.plan result.prepared result.commitments.projection) = .ok result.after.sapling.current) :
    ∃ input, SaplingTreeValidation.InputSource result.prepared result.commitments.projection input ∧
      input.parent = before.sapling.current ∧
      input.leaves.length ≤ SaplingTreeStaged.maxCommitments ∧
      encodeBase (Plan.eval (combine pedersen) SaplingTreeValidation.emptyRoots).root = input.initialRoot ∧
      encodeBase (Plan.eval (combine pedersen) (input.frontier.root
        (SaplingTreeStaged.Site.parent (input.frontier.count - 1))
        (Plan.eval (combine pedersen) SaplingTreeValidation.emptyRoots))) =
          input.parent.root ∧
      Plan.eval (combine pedersen) (SaplingTreeValidation.build input) = .ok result.after.sapling.current := by
  have built := computed
  unfold SaplingTreeValidation.plan at built
  cases ready : SaplingTreeValidation.prepare result.prepared result.commitments.projection with
  | error e => rw [ready] at built; cases built
  | ok input =>
    rw [ready] at built
    obtain ⟨source, bound⟩ := SaplingTreeValidation.prepare_sound ready
    obtain ⟨initial, parent⟩ := SaplingTreeValidation.build_checkedRoot built
    exact ⟨input, source, source.parent.trans (congrArg (·.sapling.current) binding), bound, initial, parent, built⟩

theorem SaplingInstallation.cache
    (step : SaplingInstallation sha blake pedersen before cursor receivedAt result) :
    ∃ input, SaplingTreeValidation.InputSource result.prepared result.commitments.projection input ∧
      input.parent = before.sapling.current ∧
      input.leaves.length ≤ SaplingTreeStaged.maxCommitments ∧
      encodeBase (Plan.eval (combine pedersen) SaplingTreeValidation.emptyRoots).root = input.initialRoot ∧
      encodeBase (Plan.eval (combine pedersen) (input.frontier.root
        (SaplingTreeStaged.Site.parent (input.frontier.count - 1))
        (Plan.eval (combine pedersen) SaplingTreeValidation.emptyRoots))) =
          input.parent.root ∧
      Plan.eval (combine pedersen) (SaplingTreeValidation.build input) = .ok result.after.sapling.current :=
  computedSapling_cache step.source.1.binding.1 step.computed

/-- This tree extension reads no authorization receipt. The actual checked
append and original prepared-parent binding suffice. -/
theorem computedSapling_extendsTree
    (binding : result.prepared.before = before)
    (computed : Plan.eval (combine pedersen)
      (SaplingTreeValidation.plan result.prepared result.commitments.projection) = .ok result.after.sapling.current)
    (parent : TreeRepresents pedersen earlier before.sapling.current) :
    SourceSaplingExtension pedersen earlier before.sapling.current result.commitments.projection
      result.after.sapling.current := by
  obtain ⟨input, source, same, _, _, _, built⟩ := computedSapling_cache binding computed
  have prior : TreeRepresents pedersen earlier input.parent := same.symm ▸ parent
  have next := SaplingTreeValidation.build_represents prior source.format built
  refine ⟨input.leaves, ?_, next, ?_, ?_⟩
  · simpa only [same] using source.commitments
  · obtain ⟨_, _, oldCount, _⟩ := parent
    obtain ⟨_, _, newCount, _⟩ := next
    simp only [oldCount, newCount, List.length_append]
  · intro empty
    exact (SaplingTreeValidation.build_empty empty built).trans same

theorem SaplingInstallation.extendsTree
    (step : SaplingInstallation sha blake pedersen before cursor receivedAt result)
    (parent : TreeRepresents pedersen earlier before.sapling.current) :
    SourceSaplingExtension pedersen earlier before.sapling.current result.commitments.projection
      result.after.sapling.current :=
  computedSapling_extendsTree step.source.1.binding.1 step.computed parent

/-- Every physical occurrence supplies the node at that exact new position.
In particular equal bytes at other ordinals are not alternative witnesses. -/
theorem SaplingInstallation.atOutput
    (step : SaplingInstallation sha blake pedersen before cursor receivedAt result)
    (parent : TreeRepresents pedersen earlier before.sapling.current)
    {offset : Nat} {occurrence : Occurrence}
    (found : (fromOriginal before.sapling.current.leafCount result.commitments.projection)[offset]? = some occurrence) :
    SaplingTreeOccurrences.OriginalSite result.commitments.projection.view occurrence.transactionIndex
      occurrence.outputIndex occurrence.format occurrence.cmuSpan occurrence.value ∧
    occurrence.position = before.sapling.current.leafCount + offset ∧
    occurrence.cmuSpan.ValidFor cursor.bytes ∧
    ∃ appended node,
      TreeRepresents pedersen (earlier ++ appended) result.after.sapling.current ∧
      (earlier ++ appended)[occurrence.position]? = some node ∧ decodeBase occurrence.value = some node ∧
      occurrence.cmuSpan.extract cursor.bytes = nodeBytes node := by
  obtain ⟨original, position⟩ := SaplingTreeOccurrences.fromOriginal_at found
  obtain ⟨valid, bytes⟩ := SaplingTreeOccurrences.fromOriginal_wire step.source.1.commitments.projection found
  obtain ⟨appended, values, next, _⟩ := step.extendsTree parent
  rw [← SaplingTreeOccurrences.fromOriginal_ordered] at values
  have selected := congrArg (fun (xs : List Hash32) => xs[offset]?) values
  rw [List.getElem?_map, List.getElem?_map, found] at selected
  cases nodeEq : appended[offset]? with
  | none => simp [nodeEq] at selected
  | some node =>
    have value : encodeBase node = occurrence.value := by simpa [nodeEq] using selected
    refine ⟨original, position, valid, appended, node, next, ?_, ?_, ?_⟩
    · obtain ⟨_, _, count, _⟩ := parent
      rw [position, count, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa using nodeEq
    · rw [← value, decodeBase_encodeBase]
    · have numeric : (encodeBase node).toNat = node.val := encodeBase_value node
      rw [bytes, ← value, Hash32.toWireBytes, Hash32.appendWireBytes, numeric]
      rfl

/-- Principal current consumer. No ancestry, primitive receipt meanings,
externally chosen next tree or externally supplied stream enter the premise. -/
theorem validateExact_saplingTree {sha : Sha256.Interpretation} {blake : Blake2b256.Interpretation}
    {sinsemilla : Sinsemilla} {pedersen : Pedersen} {before : State} {cursor : Zcash.Encoding.Fields.Cursor}
    {receivedAt : Nat} {receipts : Zcash.Validation.Historical.Prepared → List Receipt} {result : Accepted}
    (accepted : validateExact sha blake sinsemilla pedersen before cursor receivedAt receipts = .ok result)
    (parent : TreeRepresents pedersen earlier before.sapling.current) :
    SaplingInstallation sha blake pedersen before cursor receivedAt result ∧
    SourceSaplingExtension pedersen earlier before.sapling.current result.commitments.projection
      result.after.sapling.current := by
  cases prepared : prepare sha blake before cursor receivedAt with
  | error e => simp [validateExact, prepared, bind, Except.bind] at accepted
  | ok scope =>
    have finished : finish blake sinsemilla pedersen scope (receipts scope.prepared) = .ok result := by
      simpa [validateExact, prepared, bind, Except.bind] using accepted
    have step := finish_saplingInstallation (prepare_success_source sha blake before cursor receivedAt scope prepared) finished
    exact ⟨step, step.extendsTree parent⟩

open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)
open Zcash.Commitments.History (HashCall)

/-- The actual two staged successes imply the same installed extension. Batch
truth concerns only granular interpretations; the append remains redundant. -/
theorem staged_success_saplingTree
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    {sinsemilla : Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    (noteExchange : NoteTreeStaged.Request → Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
    (noteTruth : NoteTreeStaged.Truthful sinsemilla noteExchange)
    (saplingExchange : SaplingTreeStaged.Request → Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
    (saplingTruth : SaplingTreeStaged.Truthful pedersen saplingExchange)
    (job noteJob : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange noteExchange saplingExchange job noteJob scope receipts = .ok result)
    (parent : TreeRepresents pedersen earlier state.sapling.current) :
    SaplingInstallation sha blake pedersen state cursor receivedAt result ∧
    SourceSaplingExtension pedersen earlier state.sapling.current result.commitments.projection
      result.after.sapling.current := by
  have src := staged_success_source sha blake shaExchange blakeExchange shaTruth blakeTruth
    historyExchange historyTruth noteExchange noteTruth saplingExchange saplingTruth job noteJob state
    planned count bound receivedAt scope receipts result prepared accepted
  have finished := finishM_success_truthful blake blakeExchange blakeTruth historyExchange historyTruth
    noteExchange noteTruth saplingExchange saplingTruth job noteJob scope receipts result accepted
  have original := src.1
  rw [(finish_success_steps blake scope receipts result finished).2.1] at original
  have step := finish_saplingInstallation original finished
  exact ⟨step, step.extendsTree parent⟩

end Zcash.Validation.Historical.MixedBlockValidation
