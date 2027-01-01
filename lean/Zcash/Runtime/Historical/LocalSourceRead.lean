import Zcash.Runtime.Historical.LocalSourceReadTrees
import Zcash.Runtime.Historical.LocalSourceReadRecovery
import Zcash.Runtime.Historical.LocalSourceReadSlots
import Zcash.Runtime.Historical.LocalSourceReadHistory

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open WorkerReplay WorkerAuthorization
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical

private theorem preparationReadback {parent input scope tree}
    (original : MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash parent
      (cursor input) input.receivedAt scope)
    (prepared : prepareBlock parent scope.commitments.projection.block input.receivedAt = .ok scope.prepared)
    (seen : LocalTrees.Source scope tree) (invariant : StateInvariant parent) :
    Preparation parent input scope := by
  refine ⟨original, (prepareBlock_success_foldInvariant _ _ _ _ invariant prepared).1,
    prepareBlock_success_vacant _ _ _ _ prepared, ?_,
    parentGeometry_of_localTrees seen original.binding.1 original.effectivePolicy⟩
  have txs := prepareBlock_success_transactions _ _ _ _ prepared
  rwa [original.binding.2.1] at txs

/-- A successful dedicated-route check entails original preparation, even
without the extra source representation and authorization hypotheses needed
to interpret the whole returned edge. -/
theorem preparation_of_checked {sdk providers equihash replay limit controller input}
    {ok : Checked controller (candidate input)} (selection : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller (candidate input)) (.ok ok))
    (invariant : StateInvariant controller.active.state) :
    ∃ scope, Preparation controller.active.state input scope := by
  obtain ⟨scope,_,original,prepared,done,_,_⟩ := (checked_original selection ran).state
  have owned : providers.state.trees = true := by rw [selection.startup.state]; rfl
  obtain ⟨_,_,seen,_,_⟩ := done.localTrees original owned
  exact ⟨scope,preparationReadback original prepared seen invariant⟩

/-- Parent semantics and authorization for every independently represented
preparation. `allowed_of_checked_at` needs authorization only for the actual
returned preparation, including its resolved previous-output contexts. -/
structure ReadAssumptions (sdk : JoinSplitPlan.Ed25519Deployment) (parent : State) (input : Input) : Prop where
  sprout : SproutConstruction.ParentFrontiers parent.sprout
  note : NoteParent parent
  history : HistoryReadDomain parent input
  joinSplit : ∀ scope, MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt scope →
    ∀ phgr groth, LocalOriginalRows.JoinSplitSource sdk phgr groth scope
  authorization : ∀ scope,
    MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash parent (cursor input) input.receivedAt scope →
    ∀ keys, LocalOriginalGates.Source keys scope

/-- Standalone worker soundness uses the independent invariant of the actual
parent. In the facade this conjunct is derived from its checked registry. -/
structure ReadContext (sdk : JoinSplitPlan.Ed25519Deployment) (parent : State) (input : Input) : Prop
    extends ReadAssumptions sdk parent input where
  parentInvariant : StateInvariant parent

private theorem produced_cast {p q : Plan} {out : Produced p}
    (mode : p = q) (source : Produced.Source p out) : ∃ packet : Produced q, Produced.Source q packet := by
  subst q
  exact ⟨out,source⟩

private theorem sigopsPlan_eq {scope : MixedBlockValidation.Prepared} {p}
    (found : Sigops.fromOriginal scope.commitments.projection scope.prepared = some p) : p = sigopsPlan scope := by
  unfold Sigops.fromOriginal Sigops.build at found
  split at found
  · dsimp only at found
    split at found
    · exact (Option.some.inj found).symm
    · cases found
  · cases found

private theorem supports_of_return {sdk providers equihash replay limit controller input scope}
    {ok : Checked controller (candidate input)} (selection : StartupSelection sdk providers)
    (original : MixedBlockValidation.PreparedSource Sha256.hash Blake2b256.hash controller.active.state
      (cursor input) input.receivedAt scope)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller (candidate input)) (.ok ok)) :
    sdk.supports scope.prepared.era = true := by
  have era : scope.selected.era = scope.prepared.era := by rw [← original.effectivePolicy]; rfl
  have picked : MixedBlockValidation.selectNextPolicy controller.active.state = .ok scope.selected := by
    simp [MixedBlockValidation.selectNextPolicy, original.selectedPolicy]
  obtain ⟨s,t,ran⟩ := ran
  have room : ¬ controller.generation ≥ limit := by
    intro blocked
    simp only [attemptWith, blocked, ↓reduceIte] at ran
    cases ran
  cases supported : sdk.supports scope.prepared.era with
  | true => rfl
  | false =>
    have no : providers.rejectsNextEra controller.active.state = true := by
      simp [Providers.rejectsNextEra, selection.startup.selected, picked, era,
        ExecutionConfig.supportsEra, ExecutionConfig.deployment, supported]
    rw [attemptWith_unsupportedEra (Nat.lt_of_not_ge room) no] at ran
    cases ran

set_option maxHeartbeats 1300000 in
/-- A concrete dedicated-route worker return yields `Allowed` at the child
it actually checked. Original preparation, checked deployment, active and
inactive trees, receipt-derived counts and recovered outputs are read back
from the worker, not supplied as `CheckedSourceFacts`. -/
theorem allowed_of_checked_at {sdk providers equihash replay limit controller input}
    {ok : Checked controller (candidate input)} (selection : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller (candidate input)) (.ok ok))
    (sproutMeaning : SproutConstruction.ParentFrontiers controller.active.state.sprout)
    (noteMeaning : NoteParent controller.active.state)
    (historyMeaning : HistoryReadDomain controller.active.state input)
    (parentInvariant : StateInvariant controller.active.state)
    (authorization : Preparation controller.active.state input (recorded ok).result.checked.scope →
      (∀ phgr groth, LocalOriginalRows.JoinSplitSource sdk phgr groth (recorded ok).result.checked.scope) ∧
      (∀ keys, LocalOriginalGates.Source keys (recorded ok).result.checked.scope)) :
    Allowed sdk controller.active.state input (recorded ok).after := by
  have actual := checked_original selection ran
  obtain ⟨scope, packet, original, prepared, done, sprout, finished⟩ := actual.state
  have owned : providers.state.trees = true := by rw [selection.startup.state]; rfl
  obtain ⟨tree, picked, seen, sproutEq, traceEq⟩ := done.localTrees original owned
  obtain ⟨fold, folded, installed⟩ := done.folded
  have slots := treeSlots done.produced picked done.aligned folded.exactShapes owned
  obtain ⟨_, _, sapling, orchard, ironwood, history⟩ := treeFoldExact original.binding.2.2.2 seen folded slots
  have sproutParent : SproutConstruction.ParentFrontiers scope.prepared.before.sprout :=
    original.binding.1.symm ▸ sproutMeaning
  have noteParent : NoteParent scope.prepared.before := original.binding.1.symm ▸ noteMeaning
  have originalTrees := seen.sprout.frontierReadback sproutParent
  have saplingExact : (recorded ok).result.completion.sapling = tree.sapling := by rw [installed]; exact sapling
  have orchardExact : (recorded ok).result.completion.orchard = tree.orchard := by rw [installed]; exact orchard
  have ironwoodExact : (recorded ok).result.completion.ironwood = tree.ironwood := by rw [installed]; exact ironwood
  have historyExact : (recorded ok).result.completion.history = tree.history := by rw [installed]; exact history
  obtain ⟨saplingSource, noteSource, inactive⟩ :=
    noteSource_of_localTrees seen saplingExact orchardExact ironwoodExact noteParent
  have roots : tree.roots = CheckedHistory.PoolRoots.ofCompletion (recorded ok).result.completion := by
    simp only [LocalTrees.Result.roots, CheckedHistory.PoolRoots.ofCompletion, saplingExact, orchardExact, ironwoodExact]
  have historyPlan := roots ▸ historyExact.symm ▸ seen.history
  have preparation := preparationReadback original prepared seen parentInvariant
  obtain ⟨countPlan, countFound, _, count⟩ := done.sigops finished
  have counts := (sigopsPlan_eq countFound) ▸ count
  have absent (off : scope.selected.headerRoot ≠ .historyAndAuthorization) :
      (recorded ok).result.completion.blockCommitment = none := by
    rw [installed]
    exact foldNoCommitment (p := LocalOriginalRows.selectedPlan providers scope) (fold := fold)
      original.binding.2.2.2 (original.effectivePolicy.symm ▸ off) folded
  have checks := MixedBlockValidation.finishFor_installedChecks finished
  have sCheck := checks.saplingRecovery
  have iCheck := checks.ironwoodRecovery
  rw [MixedBlockValidation.Accepted.commitments, MixedBlockValidation.Accepted.prepared, done.scope_eq] at sCheck iCheck
  have recovery : providers.state.recovery = true := by rw [selection.startup.state]; rfl
  have orchardRecovery : providers.state.orchardRecovery = true := by rw [selection.startup.state]; rfl
  have outputs := WorkerCompletion.LocalSourceRecovery.ofInstalled original done recovery orchardRecovery sCheck iCheck
  have era := supports_of_return selection original ran
  have historySource := historySource_of_readback historyMeaning original historyPlan done.accepted
  obtain ⟨_,packetSource⟩ := produced_cast (LocalOriginalRows.selectedPlan_eq selection.startup) done.produced
  have stateSource := LocalOriginalRows.statePrimitive_of_produced original packetSource
  obtain ⟨joinSource, authSource⟩ := authorization (done.scope_eq.symm ▸ preparation)
  apply actual.allowed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact preparation.fold
  · rw [done.scope_eq]; exact preparation.vacant
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact preparation.transactions
  · rw [done.scope_eq]; exact preparation.geometry
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact era
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact ⟨tree.sprout, originalTrees, sproutEq, traceEq⟩
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact saplingSource
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact noteSource
  · rw [done.scope_eq]; exact inactive
  · rw [MixedBlockValidation.Accepted.prepared, done.scope_eq]; exact historySource
  · rw [done.scope_eq]; exact counts
  · rw [done.scope_eq]; exact absent
  · rw [done.scope_eq]; exact outputs
  · exact fun phgr groth => ⟨joinSource phgr groth, done.scope_eq.symm ▸ stateSource⟩
  · exact authSource

/-- Compatibility for callers that already supply authorization on the
stronger, all-preparations domain. -/
theorem allowed_of_checked {sdk providers equihash replay limit controller input}
    {ok : Checked controller (candidate input)} (selection : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller (candidate input)) (.ok ok))
    (context : ReadContext sdk controller.active.state input) :
    Allowed sdk controller.active.state input (recorded ok).after :=
  allowed_of_checked_at selection ran context.sprout context.note context.history context.parentInvariant
    (fun preparation => ⟨context.joinSplit _ preparation.original, context.authorization _ preparation.original⟩)

end Zcash.Runtime.Historical.BranchProbe.LocalSource
