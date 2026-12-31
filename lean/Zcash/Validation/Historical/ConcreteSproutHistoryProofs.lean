module

public import Zcash.Validation.Historical.ConcreteSproutCompletionProofs
public import Zcash.Validation.Historical.SproutConstructionProofs
import Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.ConcreteSproutCompletionProofs
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.NoteTree (emptyMatches_interprets)
open SproutConstruction (TreeInterprets PlanSource)

/-- Original-byte binding, successful ordered preparation and independent
tree semantics for this selected mixed result. Native JoinSplit authorization
and proof meanings are separate; this does not authenticate supplied-state
lineage. -/
structure SproutAcceptedSource (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (before : State) (cursor : Zcash.Encoding.Fields.Cursor) (time : Nat) (accepted : Accepted) : Prop where
  prepared : PreparedSource sha blake before cursor time accepted.checked.scope
  preparation : prepareBlock before accepted.commitments.projection.block time = .ok accepted.prepared
  construction : ∃ computed, PlanSource accepted.checked.scope computed ∧
    ∃ mode, SproutInstalled blake accepted.checked.scope accepted.receipts computed accepted mode

theorem finishSprout_source {sha blake sinsemilla pedersen before cursor time scope ready receipts accepted}
    (source : PreparedSource sha blake before cursor time scope)
    (preparation : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (done : finishSprout blake sinsemilla pedersen scope ready receipts = .ok accepted) :
    SproutAcceptedSource sha blake before cursor time accepted := by
  have installed := finishSprout_installed done
  have plan := SproutConstruction.plan_sound source ready.construction
  refine ⟨?_, ?_, ready.result, ?_, ?_⟩
  · rwa [installed.scopeEq]
  · simpa only [Accepted.commitments, Accepted.prepared, installed.scopeEq] using preparation
  · rwa [installed.scopeEq]
  · rw [installed.scopeEq, installed.receiptsEq]
    exact ⟨.native, installed⟩

/-- State and local JoinSplit proofs compose with the selected Sapling and
Action receipt schedule, without restoring their deliberately omitted jobs. -/
theorem finishFor_sprout_source {mode sha blake sinsemilla pedersen before cursor time scope ready receipts accepted}
    (source : PreparedSource sha blake before cursor time scope)
    (preparation : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (done : finishFor mode blake sinsemilla pedersen scope receipts (some ready) = .ok accepted) :
    SproutAcceptedSource sha blake before cursor time accepted := by
  have installed := finishFor_sprout_installed done
  have plan := SproutConstruction.plan_sound source ready.construction
  refine ⟨?_, ?_, ready.result, ?_, mode, ?_⟩
  · rwa [installed.scopeEq]
  · simpa only [Accepted.commitments, Accepted.prepared, installed.scopeEq] using preparation
  · rwa [installed.scopeEq]
  · rw [installed.scopeEq, installed.receiptsEq]
    exact installed

theorem SproutAcceptedSource.joinSplitInputs {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted) :
    ∃ inventory, JoinSplitPlan.check Sha256.hash blake accepted.prepared
      accepted.commitments.projection accepted.receipts = .ok inventory := by
  obtain ⟨_, _, _, installed⟩ := source.construction
  exact installed.joinSplitInputs

theorem SproutAcceptedSource.saplingV4Inputs {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted) :
    ∃ mode, checkV4For mode blake accepted.checked.scope accepted.receipts = .ok () := by
  obtain ⟨_, _, mode, installed⟩ := source.construction
  exact ⟨mode, installed.saplingV4Inputs⟩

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
        (prepare_success_preparation sha blake before cursor time scope p)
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
  obtain ⟨_, _, _, installed⟩ := source.construction
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := installed.rules
  obtain ⟨_, _, _, _, _, _, current, anchors, nullifiers, balance, _⟩ := effects
  exact ⟨current, source.prepared.binding.1 ▸ anchors, nullifiers, source.prepared.binding.1 ▸ balance⟩

/-- A supplied parent must satisfy the ordinary state invariant. The exact
preparation retained by the Sprout certificate then determines the fold. -/
theorem SproutAcceptedSource.fold {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before) :
    SourcePreparedFold before accepted.commitments.projection.block accepted.prepared :=
  (prepareBlock_success_foldInvariant _ _ _ _ invariant source.preparation).1

/-- The locally checked completion preserves the same invariant as ordinary
installation, without assuming that it is the unchanged native completion. -/
theorem SproutAcceptedSource.stateInvariant {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before) : StateInvariant accepted.after := by
  obtain ⟨_, _, _, installed⟩ := source.construction
  obtain ⟨_, _, _, _, planned, first, last⟩ := installed.history
  obtain ⟨_, _, _, done⟩ := selectedHistory_install planned first last
  exact acceptPrepared_preserves_stateInvariant _ _ _ _ _ _ invariant source.preparation
    (CheckedHistory.install_sound done).2

private theorem ordinaries_sprout {state : State} {height : Nat} {before after : Fold}
    {transactions : List Transaction}
    (source : SourceOrdinaries state height before transactions after) :
    SourceFreshEntries before.sproutNullifiers
      (transactions.flatMap fun tx => tx.joinSplits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2])
      after.sproutNullifiers ∧
    after.sproutValueDelta = before.sproutValueDelta +
      (transactions.map fun tx =>
        (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
          (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum).sum := by
  induction source with
  | empty => exact ⟨.empty _, by simp⟩
  | append step _ tail =>
    exact ⟨by simpa using PoolStateEffects.SourceFreshEntries.append step.sproutFresh tail.1,
      by simpa [step.sproutDelta, Int.add_assoc] using tail.2⟩

/-- The candidate is the ordered fold over the original transactions; its
fresh nullifier insertions and signed public value changes are installed in
the global state, not in any tree selected by an interstitial anchor. -/
structure SproutFoldEffects (before : State) (accepted : Accepted) : Prop where
  fold : SourcePreparedFold before accepted.commitments.projection.block accepted.prepared
  nullifiers : SourceFreshEntries before.sprout.nullifiers
    (accepted.commitments.projection.block.transactions.flatMap fun tx =>
      tx.joinSplits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2])
    accepted.after.sprout.nullifiers
  balance : accepted.after.sprout.valueBalance = before.sprout.valueBalance +
    (accepted.commitments.projection.block.transactions.map fun tx =>
      (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum -
        (tx.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum).sum

theorem SproutAcceptedSource.installed_fold {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before) : SproutFoldEffects before accepted := by
  have fold := source.fold invariant
  have ordered := fold
  obtain ⟨cb, ordinary, table, amount, orchard, ironwood, folded, txs, _, _, _, _, _, _, order,
    _, nullifiers, _, _, _, _, _, delta, _⟩ := ordered
  obtain ⟨admitted, _, admittedTxs, _, _, bundles, _⟩ := source.prepared.admission.coinbase
  have same : admitted = cb := (List.cons.inj (admittedTxs.symm.trans txs)).1
  subst admitted
  have empty : cb.joinSplits = [] := bundles.1
  obtain ⟨fresh, signed⟩ := ordinaries_sprout order
  obtain ⟨_, _, installedNullifiers, installedBalance⟩ := source.effects
  refine ⟨fold, ?_, ?_⟩
  · rw [txs, installedNullifiers, nullifiers]
    simpa [empty, sourceCoinbaseFold] using fresh
  · rw [txs, installedBalance, delta]
    simpa [empty, sourceCoinbaseFold] using
      congrArg (before.sprout.valueBalance + ·) signed

theorem SproutAcceptedSource.current_extension {sha blake before cursor time accepted earlier}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (parent : TreeInterprets before.sprout.current earlier) :
    TreeInterprets accepted.after.sprout.current (earlier ++ accepted.sproutLeaves) := by
  obtain ⟨_, model, _, installed⟩ := source.construction
  obtain ⟨_, _, _, _, completion⟩ := installed.compared
  have prior := source.prepared.binding.1.symm ▸ parent
  rw [source.effects.1, completion]
  exact model.current_interprets prior

theorem SproutAcceptedSource.trace {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted) :
    ∃ (computed : SproutConstruction.Result), PlanSource accepted.checked.scope computed ∧
      accepted.after.sprout.current = computed.current ∧ accepted.completion.trace = computed.trace ∧
        SourceSproutTrace before (semanticAllJoinSplits accepted.prepared.block.transactions) computed.trace := by
  obtain ⟨computed, model, _, installed⟩ := source.construction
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

private theorem completion_alignment {prepared : Zcash.Validation.Historical.Prepared} {jobs rows sigops result}
    (fold : SourceReceiptCompletion prepared jobs rows sigops result)
    {job receipt} (atSlot : (job, receipt) ∈ jobs.zip rows) :
    receipt.job = job ∧ receipt ∈ rows := by
  induction jobs generalizing rows sigops result with
  | nil => simp at atSlot
  | cons j jobs ih =>
    cases rows with
    | nil => simp at atSlot
    | cons r rows =>
      rcases List.mem_cons.mp atSlot with same | tail
      · cases same
        exact ⟨fold.1.1.1, List.mem_cons_self⟩
      · obtain ⟨same, member⟩ := ih fold.2.choose_spec.1 tail
        exact ⟨same, List.mem_cons_of_mem _ member⟩

/-- Residual meanings for the precise original-byte interval and owning
parent. In particular no interpretation of the two compared Sprout jobs
need be supplied at any accepted step. -/
theorem SproutAcceptedSource.residual {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (primitives : HistoricalPrimitives)
    (native : ∀ receipt ∈ accepted.receipts,
      ¬ LocallyComparedTreeJob receipt.job.kind → SourceNativeJob primitives
        (nextNativeContext (cursor.bytes.extract cursor.position cursor.limit) before
          accepted.prepared.block accepted.prepared.era) receipt.job receipt) :
    ∃ mode, ResidualSproutNativeMeanings primitives
      (nextNativeContext (cursor.bytes.extract cursor.position cursor.limit) before
        accepted.prepared.block accepted.prepared.era) accepted.checked.scope accepted.receipts mode := by
  obtain ⟨_, _, mode, installed⟩ := source.construction
  refine ⟨mode, ?_⟩
  have bound := source.prepared.binding.1
  rw [← bound] at native ⊢
  apply installed.residual
  intro job receipt aligned other
  obtain ⟨same, member⟩ := completion_alignment installed.compared.choose_spec.1 aligned
  subst job
  exact native receipt member other

end Zcash.Validation.Historical.MixedBlockValidation
