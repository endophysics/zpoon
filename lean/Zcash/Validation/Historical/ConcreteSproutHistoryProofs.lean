module

public import Zcash.Validation.Historical.ConcreteSproutCompletionProofs
public import Zcash.Validation.Historical.SproutConstructionProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.NoteTree (emptyMatches_interprets)
open SproutConstruction (TreeInterprets PlanSource)

/-- Source binding and independent tree semantics for this actual selected
mixed result. Native JoinSplit authorization and proof meanings are separate;
this statement does not authenticate supplied-state lineage. -/
structure SproutAcceptedSource (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (before : State) (cursor : Zcash.Encoding.Fields.Cursor) (time : Nat) (accepted : Accepted) : Prop where
  prepared : PreparedSource sha blake before cursor time accepted.checked.scope
  construction : ∃ computed, PlanSource accepted.checked.scope computed ∧
    SproutInstalled blake accepted.checked.scope accepted.receipts computed accepted

theorem finishSprout_source {sha blake sinsemilla pedersen before cursor time scope ready receipts accepted}
    (source : PreparedSource sha blake before cursor time scope)
    (done : finishSprout blake sinsemilla pedersen scope ready receipts = .ok accepted) :
    SproutAcceptedSource sha blake before cursor time accepted := by
  have installed := finishSprout_installed done
  have plan := SproutConstruction.plan_sound source ready.construction
  refine ⟨?_, ready.result, ?_, ?_⟩
  · rwa [installed.scopeEq]
  · rwa [installed.scopeEq]
  · rw [installed.scopeEq, installed.receiptsEq]
    exact installed

theorem validateExactSprout_source {sha blake sinsemilla pedersen before cursor time receipts accepted}
    (done : validateExactSprout sha blake sinsemilla pedersen before cursor time receipts = .ok accepted) :
    SproutAcceptedSource sha blake before cursor time accepted := by
  cases p : prepare sha blake before cursor time with
  | error e => simp [validateExactSprout, p, bind, Except.bind] at done
  | ok scope =>
    cases built : prepareSprout scope with
    | error e => simp [validateExactSprout, p, built, bind, Except.bind] at done
    | ok ready =>
      exact finishSprout_source (prepare_success_source sha blake before cursor time scope p)
        (by simpa [validateExactSprout, p, built, bind, Except.bind] using done)

/-- Ordered original commitment additions, not an interpretation of the native
append result or the last interstitial output. -/
def Accepted.sproutLeaves (accepted : Accepted) : List Hash32 :=
  SproutSource.leaves (SproutSource.fromOriginal accepted.commitments.projection)

theorem SproutAcceptedSource.effects {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted) :
    accepted.after.sprout.current = accepted.completion.sprout ∧
    accepted.after.sprout.anchors = before.sprout.anchors.insert
      accepted.completion.sprout.root accepted.completion.sprout ∧
    accepted.after.sprout.nullifiers = accepted.prepared.candidateSproutNullifiers ∧
    accepted.after.sprout.valueBalance = before.sprout.valueBalance + accepted.prepared.sproutDelta := by
  obtain ⟨_, _, installed⟩ := source.construction
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := installed.rules
  obtain ⟨_, _, _, _, _, _, current, anchors, nullifiers, balance, _⟩ := effects
  exact ⟨current, source.prepared.binding.1 ▸ anchors, nullifiers, source.prepared.binding.1 ▸ balance⟩

theorem SproutAcceptedSource.current_extension {sha blake before cursor time accepted earlier}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (parent : TreeInterprets before.sprout.current earlier) :
    TreeInterprets accepted.after.sprout.current (earlier ++ accepted.sproutLeaves) := by
  obtain ⟨_, model, installed⟩ := source.construction
  obtain ⟨_, _, _, _, completion⟩ := installed.compared
  have prior := source.prepared.binding.1.symm ▸ parent
  rw [source.effects.1, completion]
  exact model.current_interprets prior

theorem SproutAcceptedSource.trace {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted) :
    ∃ (computed : SproutConstruction.Result), PlanSource accepted.checked.scope computed ∧
      accepted.after.sprout.current = computed.current ∧ accepted.completion.trace = computed.trace ∧
        SourceSproutTrace before (semanticAllJoinSplits accepted.prepared.block.transactions) computed.trace := by
  obtain ⟨computed, model, installed⟩ := source.construction
  obtain ⟨_, _, _, _, fixed⟩ := installed.compared
  refine ⟨computed, model, source.effects.1.trans (congrArg Completion.sprout fixed),
    congrArg Completion.trace fixed, ?_⟩
  simpa only [Accepted.prepared, source.prepared.binding.1] using model.association

theorem SproutAcceptedSource.noSproutWork {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (empty : accepted.prepared.sproutCommitments = 0) :
    accepted.after.sprout.current = before.sprout.current := by
  obtain ⟨computed, model, current, _, _⟩ := source.trace
  rw [current, model.current_unchanged empty, source.prepared.binding.1]

/-- Every saved anchor has the keyed root and represents some prefix of the
same accumulated commitment sequence. This is only an interpretation when
assumed for externally supplied state; genesis and extension below establish
it for an actually constructed history, without hash injectivity. -/
structure SproutParentInterprets (parent : SproutState) (accumulated : List Hash32) : Prop where
  current : TreeInterprets parent.current accumulated
  currentRecorded : parent.anchors[parent.current.root]? = some parent.current
  anchors : ∀ root tree, parent.anchors[root]? = some tree → tree.root = root ∧
    ∃ earlier tail, accumulated = earlier ++ tail ∧ TreeInterprets tree earlier

theorem initializeGenesis_sproutInterprets {profile block receipt state}
    (init : initializeGenesis profile block receipt = .ok state)
    (profileAgrees : ConcreteSprout.checkProfile profile = true) :
    SproutParentInterprets state.sprout [] := by
  let empty : TreeState := ⟨profile.consensus.genesis.emptySproutRoot, profile.consensus.genesis.emptySproutFrontier, 0⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, current, anchors, _⟩ :=
    initializeGenesis_success_origin profile block receipt state init
  change state.sprout.current = empty at current
  change state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert empty.root empty at anchors
  have meaning : TreeInterprets empty [] := emptyMatches_interprets profileAgrees
  refine ⟨current.symm ▸ meaning, ?_, ?_⟩
  · simp [current, anchors]
  · intro root tree found
    rw [anchors, Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain rfl := Option.some.inj found
      exact ⟨rfl, [], [], rfl, meaning⟩
    · simp at found

theorem SproutAcceptedSource.extension {sha blake before cursor time accepted earlier}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (parent : SproutParentInterprets before.sprout earlier) :
    SproutParentInterprets accepted.after.sprout (earlier ++ accepted.sproutLeaves) := by
  obtain ⟨current, registered, _, _⟩ := source.effects
  have meaning := source.current_extension parent.current
  refine ⟨meaning, by simp [current, registered], ?_⟩
  intro root tree found
  rw [registered, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    obtain rfl := Option.some.inj found
    exact ⟨rfl, _, [], (List.append_nil _).symm, current ▸ meaning⟩
  · obtain ⟨keyed, priorLeaves, tail, whole, old⟩ := parent.anchors root tree found
    exact ⟨keyed, priorLeaves, tail ++ accepted.sproutLeaves, by rw [whole, List.append_assoc], old⟩

/-- Every interstitial output extends its independently selected represented
tree by the original pair. It need not extend the parent's current sequence. -/
theorem SproutAcceptedSource.trace_interprets {sha blake before cursor time accepted accumulated}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (parent : SproutParentInterprets before.sprout accumulated) :
    ∃ (built : SproutConstruction.Result), accepted.completion.trace = built.trace ∧
      PlanSource accepted.checked.scope built ∧
      ∀ row ∈ built.rows, ∃ earlier, TreeInterprets row.input.state earlier ∧
        TreeInterprets row.output.state (earlier ++ row.source.leaves) := by
  obtain ⟨built, modeled, _, trace, _⟩ := source.trace
  refine ⟨built, trace, modeled, ?_⟩
  intro row found
  apply modeled.row_interprets ?_ found
  rw [source.prepared.binding.1]
  intro key tree entry
  obtain ⟨_, earlier, _, _, represented⟩ := parent.anchors key tree entry
  exact ⟨earlier, represented⟩

/-- The two original commitment slots have different installed positions even
when their node bytes are equal. Both positions follow the prior global leaves,
not the interstitial trace's input count. -/
theorem SproutAcceptedSource.installed_leaf_bytes {sha blake before cursor time accepted earlier index row}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (parent : TreeInterprets before.sprout.current earlier)
    (indexed : (SproutSource.fromOriginal accepted.commitments.projection)[index]? = some row) :
    TreeInterprets accepted.after.sprout.current (earlier ++ accepted.sproutLeaves) ∧
      ∃ (cm₀ cm₁ : Hash32),
        (earlier ++ accepted.sproutLeaves)[before.sprout.current.leafCount + 2 * index]? = some cm₀ ∧
        (earlier ++ accepted.sproutLeaves)[before.sprout.current.leafCount + (2 * index + 1)]? = some cm₁ ∧
        (row.description.commitmentSpan 0).extract cursor.bytes = cm₀.toWireBytes ∧
        (row.description.commitmentSpan 1).extract cursor.bytes = cm₁.toWireBytes := by
  obtain ⟨cm₀, cm₁, at₀, at₁, bytes₀, bytes₁⟩ :=
    SproutSource.mixed_leaf_bytes_at source.prepared.commitments.projection indexed
  have represented := source.current_extension parent
  obtain ⟨_, _, _, _, count⟩ := parent
  refine ⟨represented, cm₀, cm₁, ?_, ?_, bytes₀, bytes₁⟩
  · rw [count, List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Accepted.sproutLeaves, Accepted.commitments] using at₀
  · rw [count, List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Accepted.sproutLeaves, Accepted.commitments] using at₁

/-- Residual meanings for the precise original-byte interval and owning
parent. In particular no interpretation of the two compared Sprout jobs
need be supplied at any accepted step. -/
theorem SproutAcceptedSource.residual {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (primitives : HistoricalPrimitives)
    (native : ∀ job receipt, (job, receipt) ∈ accepted.prepared.jobs.zip accepted.receipts →
      ¬ LocallyComparedTreeJob job.kind → SourceNativeJob primitives
        (nextNativeContext (cursor.bytes.extract cursor.position cursor.limit) before
          accepted.prepared.block accepted.prepared.era) job receipt) :
    ResidualSproutNativeMeanings primitives
      (nextNativeContext (cursor.bytes.extract cursor.position cursor.limit) before
        accepted.prepared.block accepted.prepared.era) accepted.checked.scope accepted.receipts := by
  obtain ⟨_, _, installed⟩ := source.construction
  have bound := source.prepared.binding.1
  rw [← bound] at native ⊢
  exact installed.residual primitives _ native

end Zcash.Validation.Historical.MixedBlockValidation
