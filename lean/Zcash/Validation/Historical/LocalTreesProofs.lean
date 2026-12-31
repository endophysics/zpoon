module

public import Zcash.Validation.Historical.LocalTrees
public import Zcash.Validation.Historical.SproutConstructionProofs
public import Zcash.Validation.Historical.SaplingTreeValidationProofs
public import Zcash.Validation.Historical.NoteTreeValidationProofs
public import Zcash.Validation.Historical.HistoryChainProofs
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Validation.Historical.LocalTrees

open Zcash.Primitives.Historical (Block Job JobKind Receipt)
open Zcash.Commitments.History (SourceLeaf SourceRoot SourceCache)
open Zcash.Commitments.Historical (History)
open Zcash.Pools.Orchard.NoteTree (Plan Frontier Node Level depth)
open Zcash.Primitives.Blake2b256 (hash)
open CheckedHistory (PoolRoots)
open NoteTreeOccurrences (Pool)
open NoteTreeValidation (Pool.parent Pool.active Pool.commitments)

abbrev pedersen := Zcash.Primitives.Pedersen.Protocol.tree
abbrev sinsemilla := Zcash.Primitives.Sinsemilla.tree

private theorem bind_ok {ε α β : Type} {step : Except ε α} {next : α → Except ε β} {value : β} :
    step >>= next = .ok value ↔ ∃ mid, step = .ok mid ∧ next mid = .ok value := by
  cases step <;> simp [bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {step : Except ε α} {f : ε → δ} {value : α} :
    step.mapError f = .ok value ↔ step = .ok value := by
  cases step <;> simp [Except.mapError]

private theorem mergeAction_eq : mergeAction = Zcash.Pools.Orchard.NoteTree.combine sinsemilla := by
  funext level left right
  rw [Zcash.Pools.Orchard.NoteTree.combine, Zcash.Pools.Orchard.NoteTree.compress, sinsemilla,
    Zcash.Primitives.Sinsemilla.tree_readback]
  rfl

private theorem compress_eq : Zcash.Primitives.Pedersen.Protocol.compress =
    Zcash.Pools.Sapling.NoteTree.combine pedersen := by
  funext level left right
  exact (Zcash.Primitives.Pedersen.Protocol.combine_eq level left right).symm

/-- Ordered Sapling leaves are read from their original output sites and the
build uses the checked, canonical retained frontier. -/
def SaplingSource (scope : MixedBlockValidation.Prepared) (built : TreeState) : Prop :=
  ∃ input, SaplingTreeValidation.InputSource scope.prepared scope.commitments.projection input ∧
    Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen) (SaplingTreeValidation.build input) = .ok built

/-- Inactive pools are carried over, not rebuilt from an empty native result.
In an active pool the checked original occurrences and frontier are its own. -/
def ActionSource (pool : Pool) (scope : MixedBlockValidation.Prepared) (built : TreeState) : Prop :=
  if NoteTreeValidation.Pool.active pool scope.prepared then
    ∃ input, NoteTreeValidation.InputSource pool scope.prepared scope.commitments.projection input ∧
      Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (NoteTreeValidation.buildPool
        (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots) input) = .ok built
  else built = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current

/-- The selected original block and the locally computed pool roots determine
all committed leaf fields. The retained cache is checked even when it will
be replaced by an empty base at this candidate's activation. -/
def HistorySource (prepared : Prepared) (roots : PoolRoots) (built : Option History) : Prop :=
  ∃ selection old candidate retained,
    CheckedHistory.selectWindows prepared = .ok selection ∧
    CheckedHistory.retainedPlan prepared.before selection.retained = .ok old ∧
    Zcash.Commitments.History.Plan.eval hash old = .ok retained ∧
    CheckedHistory.candidateLeafForRoots prepared roots selection.next = .ok candidate ∧
    Zcash.Commitments.History.Plan.eval hash
      (CheckedHistory.nextPlan (prepared.before.height + 1) retained candidate) = .ok built

structure Source (scope : MixedBlockValidation.Prepared) (result : Result scope) : Prop where
  sprout : SproutConstruction.PlanSource scope result.sprout
  sapling : SaplingSource scope result.sapling
  orchard : ActionSource .orchard scope result.orchard
  ironwood : ActionSource .ironwood scope result.ironwood
  history : HistorySource scope.prepared result.roots result.history

private theorem buildActions_sound {before : State} {inputs : NoteTreeValidation.Inputs}
    {orchard ironwood : TreeState} (ok : buildActions before inputs = .ok (orchard, ironwood)) :
    let merge := Zcash.Pools.Orchard.NoteTree.combine sinsemilla
    let empty := Plan.eval merge NoteTreeValidation.emptyRoots
    Plan.eval merge (NoteTreeValidation.usePool empty before.orchard.current inputs.orchard) = .ok orchard ∧
    Plan.eval merge (NoteTreeValidation.usePool empty before.ironwood.current inputs.ironwood) = .ok ironwood := by
  unfold buildActions at ok
  split at ok
  · rename_i absent
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at absent
    simp_all [NoteTreeValidation.usePool, Plan.eval, pure, Except.pure]
  · dsimp only at ok
    split at ok
    · change Except.error NoteTreeValidation.Error.emptyRoot = .ok (orchard, ironwood) at ok
      cases ok
    · change (Plan.eval mergeAction (NoteTreeValidation.usePool actionEmpty before.orchard.current inputs.orchard) >>=
          fun a => Plan.eval mergeAction (NoteTreeValidation.usePool actionEmpty before.ironwood.current inputs.ironwood) >>=
            fun i => Except.ok (a, i)) = .ok (orchard, ironwood) at ok
      obtain ⟨a, one, tail⟩ := bind_ok.mp ok
      obtain ⟨i, two, same⟩ := bind_ok.mp tail
      cases Except.ok.inj same
      exact ⟨by simpa only [actionEmpty, mergeAction_eq] using one,
        by simpa only [actionEmpty, mergeAction_eq] using two⟩

private theorem poolSource_sound {pool : Pool} {scope : MixedBlockValidation.Prepared}
    {input : Option NoteTreeValidation.Input} {built : TreeState}
    (prepared : NoteTreeValidation.preparePool pool scope.prepared scope.commitments.projection = .ok input)
    (computed : Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) (NoteTreeValidation.usePool
      (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots)
      (NoteTreeValidation.Pool.parent pool scope.prepared.before).current input) = .ok built) :
    ActionSource pool scope built := by
  cases active : NoteTreeValidation.Pool.active pool scope.prepared with
  | false =>
    have absent : input = none := by
      simpa [NoteTreeValidation.preparePool, active, pure, Except.pure] using prepared.symm
    simpa [ActionSource, active, absent, NoteTreeValidation.usePool, Plan.eval] using computed.symm
  | true =>
    obtain ⟨input, rfl, source⟩ := NoteTreeValidation.preparePool_active prepared active
    simp only [ActionSource, active, ↓reduceIte]
    exact ⟨input, source, computed⟩

theorem buildHistory_sound {prepared : Prepared} {roots : PoolRoots} {built : Option History}
    (ok : buildHistory prepared roots = .ok built) : HistorySource prepared roots built := by
  simp only [buildHistory, bind_ok, mapError_ok] at ok
  obtain ⟨selection, selected, old, oldPlan, retained, reconstructed, leaf, formed, advanced⟩ := ok
  exact ⟨selection, old, leaf, retained, selected, oldPlan, reconstructed, formed, advanced⟩

/-- Exact stage equations for reusing an existing completion consumer with
local compatibility data instead of provider data. -/
structure Computed {scope : MixedBlockValidation.Prepared}
    (ready : Option (MixedBlockValidation.SproutReady scope)) (result : Result scope) : Prop where
  sprout : (match ready with
    | some ready => Except.ok ready
    | none => ConcreteSprout.prepare scope) = .ok result.sproutReady
  sapling : Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
    (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) = .ok result.sapling
  action : ∃ inputs, NoteTreeValidation.prepare scope.prepared scope.commitments.projection = .ok inputs ∧
    let merge := Zcash.Pools.Orchard.NoteTree.combine sinsemilla
    let empty := Plan.eval merge NoteTreeValidation.emptyRoots
    Plan.eval merge (NoteTreeValidation.usePool empty scope.prepared.before.orchard.current inputs.orchard) =
      .ok result.orchard ∧
    Plan.eval merge (NoteTreeValidation.usePool empty scope.prepared.before.ironwood.current inputs.ironwood) =
      .ok result.ironwood
  history : buildHistory scope.prepared result.roots = .ok result.history

theorem produce_steps {scope : MixedBlockValidation.Prepared} {ready result}
    (ok : produce scope ready = .ok result) : Computed ready result := by
  simp only [produce, bind_ok, mapError_ok] at ok
  obtain ⟨sprout, sproutOk, ok⟩ := ok
  split at ok
  · contradiction
  · simp only [bind_ok, mapError_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨sapling, saplingOk, inputs, inputOk, actions, actionOk, ok⟩ := ok
    obtain ⟨orchard, ironwood⟩ := actions
    obtain ⟨history, historyOk, rfl⟩ := ok
    exact ⟨sproutOk, by simpa only [compress_eq] using saplingOk,
      ⟨inputs, inputOk, buildActions_sound actionOk⟩, historyOk⟩

/-- Neither the success nor the theorem about it needs any native tree job
meaning. `PreparedSource` supplies raw framing, deployment, and parent
binding, not any of the tree calculations. -/
theorem produce_sound {sha blake state cursor time scope ready result}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (ok : produce scope ready = .ok result) : Source scope result := by
  have computed := produce_steps ok
  obtain ⟨input, _, saplingSource, saplingBuild⟩ := SaplingTreeValidation.plan_success computed.sapling
  obtain ⟨inputs, inputOk, orchardBuild, ironwoodBuild⟩ := computed.action
  obtain ⟨orchardPrep, ironwoodPrep⟩ := NoteTreeValidation.prepare_pools inputOk
  exact ⟨SproutConstruction.plan_sound prepared result.sproutReady.construction,
    ⟨input, saplingSource, saplingBuild⟩,
    poolSource_sound orchardPrep orchardBuild, poolSource_sound ironwoodPrep ironwoodBuild,
    buildHistory_sound computed.history⟩

/-- The next Sapling cache represents the previous ordered leaf stream
extended at exactly the selected output occurrences. -/
theorem SaplingSource.represents {scope built old} (source : SaplingSource scope built)
    (parent : SaplingTreeValidation.TreeRepresents pedersen old scope.prepared.before.sapling.current) :
    ∃ input, SaplingTreeValidation.InputSource scope.prepared scope.commitments.projection input ∧
      SaplingTreeValidation.TreeRepresents pedersen (old ++ input.leaves) built := by
  obtain ⟨input, origin, computed⟩ := source
  exact ⟨input, origin, SaplingTreeValidation.build_represents (origin.parent ▸ parent) origin.format computed⟩

theorem SaplingSource.count {scope built} (source : SaplingSource scope built) :
    built.leafCount = scope.prepared.before.sapling.current.leafCount + scope.prepared.saplingCommitments := by
  obtain ⟨input, origin, computed⟩ := source
  by_cases empty : input.leaves = []
  · rw [SaplingTreeValidation.build_empty empty computed, origin.parent, ← origin.needed, empty]
    rfl
  · obtain ⟨_, _, _, count, _⟩ := SaplingTreeValidation.build_checkedResult origin.capacity empty computed
    rw [count, origin.count, origin.parent, origin.needed]

/-- At activation the exact profile serialization and empty root are
established by the checked zero-count frontier, not a supplied agreement. -/
theorem SaplingSource.initial {scope built} (source : SaplingSource scope built)
    (inactive : scope.prepared.before.sapling.active = false) :
    SaplingTreeValidation.InitialRootAgreement pedersen scope.prepared.before.profile := by
  obtain ⟨input, origin, computed⟩ := source
  have initial := origin.activation inactive
  have empty : input.frontier = none := by
    have count := origin.count
    rw [initial] at count
    cases read : input.frontier with
    | none => rfl
    | some tip =>
      rw [read] at count
      change tip.position + 1 = 0 at count
      omega
  have root := (SaplingTreeValidation.build_checkedRoot computed).1
  rw [(SaplingTreeValidation.emptyRoots_correct pedersen).root, origin.initialRoot] at root
  refine ⟨root.symm, ?_⟩
  have bytes := origin.format
  rw [initial, empty] at bytes
  exact bytes

theorem Source.sproutCount {scope result} (source : Source scope result) :
    result.sprout.current.leafCount = scope.prepared.before.sprout.current.leafCount +
      scope.prepared.sproutCommitments := by
  rw [source.sprout.current.count, ← source.sprout.count]

/-- The action frontier represents the old stream followed by this pool's
original Action occurrences, in the noncommuting circuit order. -/
theorem ActionSource.represents {pool scope built old} (source : ActionSource pool scope built)
    (active : NoteTreeValidation.Pool.active pool scope.prepared = true)
    (parent : NoteTreeValidation.TreeRepresents sinsemilla old
      (NoteTreeValidation.Pool.parent pool scope.prepared.before).current) :
    ∃ input, NoteTreeValidation.InputSource pool scope.prepared scope.commitments.projection input ∧
      NoteTreeValidation.TreeRepresents sinsemilla (old ++ input.leaves) built := by
  simp only [ActionSource, active, ↓reduceIte] at source
  obtain ⟨input, origin, computed⟩ := source
  exact ⟨input, origin, NoteTreeValidation.buildPool_represents (origin.parent ▸ parent)
    (Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr origin.format) computed⟩

/-- The post-state cache is the canonical encoding of the actual appended
frontier, with its derived root and count. This does not require the
historical preimage witness used by `ActionSource.represents`. -/
theorem ActionSource.cache {pool scope built} (source : ActionSource pool scope built)
    (active : NoteTreeValidation.Pool.active pool scope.prepared = true) :
    ∃ (next : Frontier Node depth) (site : NoteTreeStaged.Site),
      Zcash.Pools.Orchard.NoteTree.Codec.Format built.frontier next ∧
      built.leafCount = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current.leafCount +
        NoteTreeValidation.Pool.commitments pool scope.prepared ∧
      built.root = Zcash.Pools.Orchard.Statement.encodeBase
        (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla)
          (next.root site
            (Plan.eval (Zcash.Pools.Orchard.NoteTree.combine sinsemilla) NoteTreeValidation.emptyRoots))) := by
  simp only [ActionSource, active, ↓reduceIte] at source
  obtain ⟨input, origin, computed⟩ := source
  let merge := Zcash.Pools.Orchard.NoteTree.combine sinsemilla
  let empty := Plan.eval merge NoteTreeValidation.emptyRoots
  let site := NoteTreeStaged.Site.parent input.pool (input.frontier.count - 1)
  let root := Plan.eval merge (input.frontier.root site empty)
  have rootEq : Plan.eval merge (input.frontier.root (NoteTreeStaged.Site.parent input.pool
      (input.frontier.count - 1)) empty) = root := rfl
  change Plan.eval merge (NoteTreeValidation.buildPool empty input) = .ok built at computed
  have checked : Zcash.Pools.Orchard.Statement.encodeBase root = input.parent.root := by
    by_contra different
    simp [NoteTreeValidation.buildPool, rootEq, different] at computed
  cases leaves : input.leaves with
  | nil =>
    have same : input.parent = built := by
      simpa [NoteTreeValidation.buildPool, rootEq, checked, leaves] using computed
    refine ⟨input.frontier, .parent input.pool (input.frontier.count - 1), same ▸ origin.format, ?_, ?_⟩
    · rw [← same, origin.parent, ← origin.needed, leaves]
      rfl
    · simpa only [← same] using checked.symm
  | cons leaf rest =>
    obtain ⟨next, advanced, count⟩ := (Zcash.Pools.Orchard.NoteTree.appendMany_exists_iff merge
      (NoteTreeStaged.Site.append input.pool) input.frontier input.leaves).mpr origin.capacity
    have nextAt : Plan.eval merge (Zcash.Pools.Orchard.NoteTree.appendMany
        (NoteTreeStaged.Site.append input.pool) input.frontier (leaf :: rest)) = some next := leaves ▸ advanced
    have same : (⟨Zcash.Pools.Orchard.Statement.encodeBase (Plan.eval merge
        (next.root (NoteTreeStaged.Site.next input.pool (next.count - 1)) empty)),
        Zcash.Pools.Orchard.NoteTree.Codec.encode next, next.count⟩ : TreeState) = built := by
      simpa [NoteTreeValidation.buildPool, rootEq, checked, leaves, nextAt] using computed
    refine ⟨next, .next input.pool (next.count - 1),
      same ▸ Zcash.Pools.Orchard.NoteTree.Codec.encode_format next, ?_, ?_⟩
    · rw [← same]
      exact count.trans (by rw [origin.count, origin.parent, origin.needed])
    · rw [← same]

theorem HistorySource.presence {prepared : Prepared} {roots : PoolRoots} {history : Option History}
    (source : HistorySource prepared roots history) :
    history.isSome = prepared.effective.history.required := by
  obtain ⟨selected, old, candidate, retained, choice, _, _, made, advanced⟩ := source
  have required := (CheckedHistory.selectWindows_sound choice).2.2.2.1
  cases active : selected.next with
  | none =>
    have absent : candidate = none := by
      simpa [CheckedHistory.candidateLeafForRoots, active, pure, Except.pure] using made.symm
    subst candidate
    have result : history = none := by
      simpa [CheckedHistory.nextPlan] using advanced.symm
    rw [result, required, active]
    rfl
  | some window =>
    rw [active] at made
    obtain ⟨leaf, rfl⟩ := CheckedHistory.candidateLeafForRoots_active made
    obtain ⟨_, _, h, _, _, _, rfl⟩ := CheckedHistory.nextPlan_active advanced
    rw [required, active]
    rfl

/-- Every stored history result exposes the selected entry version, all source
leaf fields, the actual MMR append and its canonical cache, including count
and root. The prior represented ancestry is handled separately by `historyStep`. -/
theorem HistorySource.cache {prepared : Prepared} {roots : PoolRoots} {history : History}
    (source : HistorySource prepared roots (some history)) :
    ∃ (window : CheckedHistory.Window) (retained : Zcash.Commitments.History.Frontier)
      (leaf : Zcash.Commitments.History.Node) (frontier : Zcash.Commitments.History.Frontier) (start last : Nat),
      CheckedHistory.sourceWindowAt prepared.before.profile.consensus (prepared.before.height + 1) = some window ∧
      SourceLeaf window.epoch.format
        (CheckedHistory.sourceLeafFields window.epoch.format (prepared.before.height + 1) prepared.block roots) leaf ∧
      Zcash.Commitments.History.Plan.eval hash (Zcash.Commitments.History.appendPlan window.epoch
        (if window.start = prepared.before.height + 1 then .empty else retained) leaf) = .ok frontier ∧
      SourceRoot hash window.epoch frontier history.root ∧
      SourceCache window.epoch start last history frontier := by
  obtain ⟨selected, old, candidate, retained, choice, _, _, made, advanced⟩ := source
  cases active : selected.next with
  | none =>
    have absent : candidate = none := by
      simpa [CheckedHistory.candidateLeafForRoots, active, pure, Except.pure] using made.symm
    subst candidate
    simp [CheckedHistory.nextPlan] at advanced
  | some window =>
    rw [active] at made
    obtain ⟨leaf, rfl⟩ := CheckedHistory.candidateLeafForRoots_active made
    obtain ⟨frontier, root, h, appended, computed, exported, same⟩ := CheckedHistory.nextPlan_active advanced
    cases same
    obtain ⟨start, last, rootEq, cache⟩ := Zcash.Commitments.History.exportHistory_sound exported
    exact ⟨window, retained, leaf, frontier, start, last,
      (CheckedHistory.selectWindows_sound choice).2.2.1.symm.trans active,
      CheckedHistory.candidateLeafForRoots_sound made, appended,
      rootEq.symm ▸ Zcash.Commitments.History.rootPlan_sound computed, cache⟩

/-- The established accepted-history semantics now extend straight through a
local completion: no native final root or comparison premise. -/
theorem Source.historyStep {scope : MixedBlockValidation.Prepared} {result : Result scope}
    {completed : Completion} {after : State} {blocks : List CheckedHistory.AcceptedOccurrence}
    (source : Source scope result)
    (prior : CheckedHistory.HistoryOf hash blocks scope.prepared.before)
    (installed : acceptPrepared scope.prepared (result.install completed) = .ok after)
    (raw : ByteArray) :
    CheckedHistory.HistoryOf hash
      (blocks ++ [⟨raw, scope.prepared.block, scope.prepared.before.height + 1, PoolRoots.ofState after⟩]) after := by
  obtain ⟨choice, old, candidate, retained, selected, oldPlan, reconstructed, leaf, appended⟩ := source.history
  have formed : CheckedHistory.candidateLeaf scope.prepared (result.install completed) choice.next =
      .ok candidate := leaf
  have stored : after.history = result.history :=
    CheckedHistory.acceptance_installs_history installed
  exact CheckedHistory.completed_epoch_step raw prior selected oldPlan formed reconstructed appended stored installed

/-- The source-indexed acceptance appends the exact original byte interval to
the history witness, with the original block and every locally installed root. -/
theorem produce_historyStep {sha blake state cursor time}
    {scope : MixedBlockValidation.Prepared} {result : Result scope}
    {ready : Option (MixedBlockValidation.SproutReady scope)} {completed : Completion}
    {after : State} {blocks : List CheckedHistory.AcceptedOccurrence}
    (prepared : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (computed : produce scope ready = .ok result)
    (prior : CheckedHistory.HistoryOf hash blocks state)
    (installed : acceptPrepared scope.prepared (result.install completed) = .ok after) :
    CheckedHistory.HistoryOf hash (blocks ++
      [⟨cursor.bytes.extract cursor.position cursor.limit, scope.commitments.projection.block,
        state.height + 1, PoolRoots.ofState after⟩]) after := by
  have retained : CheckedHistory.HistoryOf hash blocks scope.prepared.before := by
    simpa only [prepared.binding.1] using prior
  have step := (produce_sound prepared computed).historyStep retained installed
    (cursor.bytes.extract cursor.position cursor.limit)
  simpa only [prepared.binding.1, prepared.binding.2.1] using step

/-- Direct installation preserves every unrelated completion and state
effect, including nullifier namespaces and anchor insertion rules. -/
theorem install_effects {scope : MixedBlockValidation.Prepared} {result : Result scope}
    {completed : Completion} {after : State}
    (installed : acceptPrepared scope.prepared (result.install completed) = .ok after) :
    SourceCompletionEffects scope.prepared (result.install completed) after ∧
    SourceOrchardEffects scope.prepared (result.install completed) after ∧
    SourceIronwoodEffects scope.prepared (result.install completed) after ∧
    after.history = result.history :=
  ⟨acceptPrepared_success_completion_effects _ _ _ installed,
    (acceptPrepared_success_orchard _ _ _ installed).1,
    (acceptPrepared_success_ironwood _ _ _ installed).1,
    CheckedHistory.acceptance_installs_history installed⟩

/-- Compatibility data are complete successful rows of their original job
and have no incidental consensus contribution (e.g. Script sigops). -/
theorem Result.receipt_shape {scope : MixedBlockValidation.Prepared} (result : Result scope)
    {job receipt} (row : result.receipt job = some receipt) :
    owns job.kind = true ∧ successfulReceiptFor scope.prepared job receipt = true ∧ receipt.sigops = 0 := by
  cases kind : job.kind <;> simp [Result.receipt, kind] at row <;>
    try (subst receipt; simp [owns, successfulReceiptFor, kind, baseRow, noModernTrees,
      noTreeResult, zeroCryptoCounts])
  cases history : result.history with
  | none => simp [history] at row
  | some h =>
    simp [history] at row
    subst receipt
    simp [owns, successfulReceiptFor, kind, baseRow, noModernTrees, zeroCryptoCounts]

private def notHistory (job : Job) : Bool := decide (job.kind ≠ .historyAppend)

private theorem allOptional (p : Prop) [Decidable p] (job : Job) :
    ((if p then [job] else []).all notHistory) = (!decide p || notHistory job) := by
  by_cases h : p <;> simp [h]

private theorem allUnless (p : Prop) [Decidable p] (job : Job) :
    ((if p then [] else [job]).all notHistory) = (decide p || notHistory job) := by
  by_cases h : p <;> simp [h]

private theorem joinSplitProofJobs_notHistory (state : State) (block : Block)
    (proof : Zcash.Pools.Sprout.ProofRevision) (tx : Nat) (joins : List Zcash.Pools.Sprout.JoinSplit)
    (index : Nat) : (joinSplitProofJobs state block proof tx index joins).all notHistory = true := by
  induction joins generalizing index with
  | nil => rfl
  | cons _ rest ih => cases proof <;> simp [joinSplitProofJobs, notHistory, baseJob, ih]

private theorem joinSplitJobs_notHistory (state : State) (block : Block)
    (proof : Zcash.Pools.Sprout.ProofRevision) (tx : Nat) (transaction : Transaction) :
    (joinSplitJobs state block proof tx transaction).all notHistory = true := by
  cases present : transaction.joinSplits <;>
    simp [joinSplitJobs, present, notHistory, baseJob, joinSplitProofJobs_notHistory]

private theorem transactionJobs_notHistory (state : State) (block : Block) (policy : Zcash.Upgrades.Historical.Policy)
    (transactions : List Transaction) (contexts : List (List Output)) (index : Nat) :
    (transactionJobs state block policy contexts index transactions).all notHistory = true := by
  induction transactions generalizing contexts index with
  | nil => rfl
  | cons tx rest ih =>
    simp [transactionJobs, List.all_append, ih, joinSplitJobs_notHistory, allOptional, notHistory, baseJob]

private theorem historySlot_required {prepared : Prepared} {job : Job}
    (binding : CanonicalPlan prepared) (listed : job ∈ prepared.jobs) (kind : job.kind = .historyAppend) :
    prepared.effective.history.required = true := by
  have inventory : prepared.jobs =
      buildJobs prepared.before prepared.block prepared.effective prepared.scriptContexts :=
    binding.trans (buildJobs_matches_canonical_plan ..).symm
  by_contra absent
  have none : Zcash.Upgrades.Historical.historyRequired prepared.before.profile.consensus
      (prepared.before.height + 1) = false := Bool.eq_false_of_not_eq_true absent
  have all : prepared.jobs.all notHistory = true := by
    rw [inventory]
    simp [buildJobs, List.all_append, none, transactionJobs_notHistory, allOptional, allUnless, notHistory, baseJob]
  have wrong := List.all_eq_true.mp all job listed
  simp [notHistory, kind] at wrong

/-- All owned original slots have exactly one compatibility row, with the
original slot binding unchanged. A missing history value cannot make the
existing scheduler silently omit an active append. -/
theorem Source.receipt_complete {scope : MixedBlockValidation.Prepared} {result : Result scope}
    (source : Source scope result) (binding : CanonicalPlan scope.prepared)
    {job : Job} (listed : job ∈ scope.prepared.jobs) (owned : owns job.kind = true) :
    ∃ receipt, result.receipt job = some receipt := by
  cases kind : job.kind <;> simp [owns, kind] at owned <;> simp [Result.receipt, kind]
  have present := source.history.presence.trans (historySlot_required binding listed kind)
  cases history : result.history with
  | none => simp [history] at present
  | some h => exact ⟨_, rfl⟩

end Zcash.Validation.Historical.LocalTrees
