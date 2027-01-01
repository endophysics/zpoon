module

public import Zcash.Runtime.Historical.LocalSourceTreesSprout
public import Zcash.Runtime.Historical.WorkerCompletionTreeExtent
public import Zcash.Validation.Historical.LocalStateTrees
import all Zcash.Validation.Historical.LocalTreesProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical
open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Pools.Orchard.NoteTree (Plan combine)
open Zcash.Pools.Orchard.Statement (encodeBase)
open NoteTreeValidation (Pool.active Pool.parent)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The selected tree components are concrete. The caller's SHA and Blake
interpretations here identify the original-byte commitment source, not a
substitute for either local tree compressor. -/
abbrev treeInterpreters (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) : Interpreters :=
  ⟨sha, blake, LocalTrees.sinsemilla, LocalTrees.pedersen⟩

/-- Inactive action pools retain the actual parent. The source completion
names the retained state as well as the trees computed for active pools. -/
structure InactiveActionTrees (scope : MixedBlockValidation.Prepared) (completion : Completion) : Prop where
  orchard : NoteTreeValidation.Pool.active .orchard scope.prepared = false →
    completion.orchard = scope.prepared.before.orchard.current
  ironwood : NoteTreeValidation.Pool.active .ironwood scope.prepared = false →
    completion.ironwood = scope.prepared.before.ironwood.current

private theorem preparePool_inactive_of_none {pool prep proj}
    (prepared : NoteTreeValidation.preparePool pool prep proj = .ok none) :
    NoteTreeValidation.Pool.active pool prep = false := by
  cases active : NoteTreeValidation.Pool.active pool prep with
  | false => rfl
  | true =>
    obtain ⟨input, impossible, _⟩ := NoteTreeValidation.preparePool_active prepared active
    cases impossible

private theorem evaluatePool {pool prep proj choice tree}
    (prepared : NoteTreeValidation.preparePool pool prep proj = .ok choice)
    (evaluated : ∀ input, choice = some input →
      Plan.eval (combine LocalTrees.sinsemilla) (NoteTreeValidation.buildPool
        (Plan.eval (combine LocalTrees.sinsemilla) NoteTreeValidation.emptyRoots) input) = .ok tree)
    (inactive : NoteTreeValidation.Pool.active pool prep = false →
      tree = (NoteTreeValidation.Pool.parent pool prep.before).current) :
    Plan.eval LocalTrees.mergeAction (NoteTreeValidation.usePool LocalTrees.actionEmpty
      (NoteTreeValidation.Pool.parent pool prep.before).current choice) = .ok tree := by
  cases choice with
  | none =>
    have kept := inactive (preparePool_inactive_of_none prepared)
    subst tree
    rfl
  | some input =>
    simpa only [LocalTrees.actionEmpty, LocalTrees.mergeAction_eq, NoteTreeValidation.usePool] using
      evaluated input rfl

private theorem buildActions_of_source {sha blake} {scope : MixedBlockValidation.Prepared}
    {completion : Completion} {inputs : NoteTreeValidation.Inputs}
    (source : WorkerCompletion.NoteSource (treeInterpreters sha blake)
      scope.prepared scope.commitments.projection completion)
    (inactive : InactiveActionTrees scope completion)
    (prepared : NoteTreeValidation.prepare scope.prepared scope.commitments.projection = .ok inputs)
    (computed : Plan.eval (combine LocalTrees.sinsemilla) (NoteTreeValidation.plan inputs completion) = .ok completion) :
    LocalTrees.buildActions scope.prepared.before inputs = .ok (completion.orchard, completion.ironwood) := by
  obtain ⟨_, orchard, ironwood⟩ := NoteTreeValidation.plan_success computed
  obtain ⟨preparedOrchard, preparedIronwood⟩ := NoteTreeValidation.prepare_pools prepared
  have orchardEval := evaluatePool preparedOrchard orchard inactive.orchard
  have ironwoodEval := evaluatePool preparedIronwood ironwood inactive.ironwood
  by_cases absent : (inputs.orchard.isNone && inputs.ironwood.isNone) = true
  · have both := absent
    simp only [Bool.and_eq_true] at both
    obtain ⟨absentOrchard, absentIronwood⟩ := both
    have oEq := Option.isNone_iff_eq_none.mp absentOrchard
    have iEq := Option.isNone_iff_eq_none.mp absentIronwood
    have oInactive := preparePool_inactive_of_none (oEq ▸ preparedOrchard)
    have iInactive := preparePool_inactive_of_none (iEq ▸ preparedIronwood)
    simp [LocalTrees.buildActions, absent, inactive.orchard oInactive, inactive.ironwood iInactive]
  · have root : encodeBase LocalTrees.actionEmpty.root = Zcash.Pools.Orchard.Historical.emptyRoot := by
      rw [LocalTrees.actionEmpty, LocalTrees.mergeAction_eq, (NoteTreeValidation.emptyRoots_correct _).root]
      exact source.initial
    change Plan.eval LocalTrees.mergeAction (NoteTreeValidation.usePool LocalTrees.actionEmpty
      scope.prepared.before.orchard.current inputs.orchard) = .ok completion.orchard at orchardEval
    change Plan.eval LocalTrees.mergeAction (NoteTreeValidation.usePool LocalTrees.actionEmpty
      scope.prepared.before.ironwood.current inputs.ironwood) = .ok completion.ironwood at ironwoodEval
    simp [LocalTrees.buildActions, absent, root, orchardEval, ironwoodEval]

/-- Complete the same producer whether called directly or with its already
prepared Sprout result. Every tree named here is the exact source tree,
including the retained cache bytes in inactive or unchanged cases. -/
structure TreesRealization (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (tree : LocalTrees.Result scope) : Prop where
  sprout_eq : tree.sprout = sprout
  sapling_eq : tree.sapling = completion.sapling
  orchard_eq : tree.orchard = completion.orchard
  ironwood_eq : tree.ironwood = completion.ironwood
  history_eq : tree.history = completion.history
  prepared : MixedBlockValidation.prepareSprout scope = .ok tree.sproutReady
  produced : LocalTrees.produce scope = .ok tree
  producedWith : LocalTrees.produce scope (some tree.sproutReady) = .ok tree

/-- Lower the source's named trees to the existing locally executed inputs.
Resource guards follow from original serialized widths and canonical counts;
Sapling and both action pools reuse their independent source converses. -/
theorem trees_of_source {sha blake state cursor time scope result completion}
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared)
    (sprout : SproutConstruction.PlanSource scope result) (writerParent : SproutWriterParent scope result)
    (note : WorkerCompletion.NoteSource (treeInterpreters sha blake)
      scope.prepared scope.commitments.projection completion)
    (sapling : WorkerCompletion.SaplingSource (treeInterpreters sha blake)
      scope.prepared scope.commitments.projection completion)
    (inactive : InactiveActionTrees scope completion)
    (history : LocalTrees.HistorySource scope.prepared (CheckedHistory.PoolRoots.ofCompletion completion) completion.history) :
    LocalTrees.InputSource scope ∧ ∃ tree, TreesRealization scope result completion tree := by
  obtain ⟨ready, writer, sproutEq, sproutReady, prepareSprout, writerEq⟩ :=
    sproutReady_of_source original sprout writerParent
  obtain ⟨actionBytes, saplingBytes⟩ := WorkerCompletion.treeExtents original.commitments.projection original.binding.2.1 fold
  obtain ⟨inputs, inputsEq, actionsCompared⟩ := note.complete original.admission.shape.1 actionBytes
  obtain ⟨_, _, saplingCompared⟩ := sapling.complete original.admission.shape.1 saplingBytes
  have saplingEq : Plan.eval Zcash.Primitives.Pedersen.Protocol.compress
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok completion.sapling := by
    simpa only [LocalTrees.compress_eq] using saplingCompared
  have actionsEq := buildActions_of_source note inactive inputsEq actionsCompared
  have inputSource : LocalTrees.InputSource scope :=
    ⟨ready, writer, completion.sapling, inputs, completion.orchard, completion.ironwood,
      completion.history, sproutReady, writerEq, saplingEq, inputsEq, actionsEq, history⟩
  let tree : LocalTrees.Result scope := ⟨ready, writer, writerEq, completion.sapling,
    completion.orchard, completion.ironwood, completion.history⟩
  obtain ⟨selection, old, candidate, retained, selected, oldEq, read, made, advanced⟩ := history
  have historyEq : LocalTrees.buildHistory scope.prepared (CheckedHistory.PoolRoots.ofCompletion completion) =
      .ok completion.history := by
    simp [LocalTrees.buildHistory, selected, oldEq, read, made, advanced]
  have produce (selected : Option (MixedBlockValidation.SproutReady scope))
      (same : (match selected with
        | some sprout => Except.ok sprout
        | none => ConcreteSprout.prepare scope) = .ok ready) :
      LocalTrees.produce scope selected = .ok tree := by
    simp only [CheckedHistory.PoolRoots.ofCompletion] at historyEq
    cases selected
    case' none =>
      simp [LocalTrees.produce, sproutReady, saplingEq, inputsEq, actionsEq, historyEq]
    case' some chosen =>
      have sameReady : chosen = ready := Except.ok.inj same
      subst chosen
      simp [LocalTrees.produce, saplingEq, inputsEq, actionsEq, historyEq]
    all_goals
      split
      · rename_i absent
        rw [writerEq] at absent
        contradiction
      · rename_i found written
        cases Option.some.inj (written.symm.trans writerEq)
        rfl
  exact ⟨inputSource, ⟨tree, ⟨sproutEq, rfl, rfl, rfl, rfl, prepareSprout,
    produce none sproutReady, produce (some ready) rfl⟩⟩⟩

theorem treesInput_of_source {sha blake state cursor time scope result completion}
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared)
    (sprout : SproutConstruction.PlanSource scope result) (writerParent : SproutWriterParent scope result)
    (note : WorkerCompletion.NoteSource (treeInterpreters sha blake)
      scope.prepared scope.commitments.projection completion)
    (sapling : WorkerCompletion.SaplingSource (treeInterpreters sha blake)
      scope.prepared scope.commitments.projection completion)
    (inactive : InactiveActionTrees scope completion)
    (history : LocalTrees.HistorySource scope.prepared (CheckedHistory.PoolRoots.ofCompletion completion) completion.history) :
    LocalTrees.InputSource scope :=
  (trees_of_source original fold sprout writerParent note sapling inactive history).1

/-- The independent note semantics transport to the actual receipt fold when
its locally supplied rows contain the realized trees. No value is required
of an inactive pool's compatibility accumulator. -/
theorem TreesRealization.noteSource {m scope result completion tree} {native : Completion}
    (realized : TreesRealization scope result completion tree)
    (source : WorkerCompletion.NoteSource m scope.prepared scope.commitments.projection completion)
    (orchard : NoteTreeValidation.Pool.active .orchard scope.prepared = true → native.orchard = tree.orchard)
    (ironwood : NoteTreeValidation.Pool.active .ironwood scope.prepared = true → native.ironwood = tree.ironwood) :
    WorkerCompletion.NoteSource m scope.prepared scope.commitments.projection native := by
  refine ⟨source.initial, ?_, ?_⟩
  · intro active
    obtain ⟨input, old, fields, parent, compare⟩ := source.orchard active
    exact ⟨input, old, fields, parent, fun built rep => (orchard active).trans (realized.orchard_eq.trans (compare built rep))⟩
  · intro active
    obtain ⟨input, old, fields, parent, compare⟩ := source.ironwood active
    exact ⟨input, old, fields, parent, fun built rep => (ironwood active).trans (realized.ironwood_eq.trans (compare built rep))⟩

theorem TreesRealization.saplingSource {m scope result completion tree} {native : Completion}
    (realized : TreesRealization scope result completion tree)
    (source : WorkerCompletion.SaplingSource m scope.prepared scope.commitments.projection completion)
    (folded : native.sapling = tree.sapling) :
    WorkerCompletion.SaplingSource m scope.prepared scope.commitments.projection native := by
  obtain ⟨input, old, fields, parent, compare⟩ := source.input
  exact ⟨source.initial, input, old, fields, parent,
    fun built rep => folded.trans (realized.sapling_eq.trans (compare built rep))⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
