module

public import Zcash.Runtime.Historical.LocalSourceBlock
public import Zcash.Runtime.Historical.LocalSourceTrees
public import Zcash.Runtime.Historical.LocalSourceHistory
public import Zcash.Validation.Historical.SigopsExec
public import Zcash.Validation.Historical.JoinSplitPlan.LocalAuthorization

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch (Input)
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical
open JoinSplitPlan (Ed25519Deployment)

/-- The selected count function takes original wire views and resolved previous
outputs of the semantic fold, not counts reported by a verdict. -/
def sigopsPlan (scope : MixedBlockValidation.Prepared) : Sigops.Plan :=
  ⟨(scope.commitments.projection.view.transactions.zip scope.prepared.scriptContexts).mapIdx
    (fun i (tx, previous) => Sigops.transaction scope.commitments.projection.view.cursor.bytes i tx previous)⟩

/-- The portable part of a source transition: exact preparation, original
append geometry and retained history, and the independent installed state
rules. A concrete worker adds its revision-selected original proof,
signature and recovery equations separately. No `Providers` or receipts
index the transition. -/
structure TransitionCore (sdk : Ed25519Deployment) (parent : State) (input : Input)
    (scope : MixedBlockValidation.Prepared) (sprout : SproutConstruction.Result)
    (completion : Completion) (child : State) : Prop where
  preparation : Preparation parent input scope
  era : sdk.supports scope.prepared.era = true
  sproutFrontiers : SproutConstruction.FrontierSource scope.prepared.before.sprout
    (SproutSource.fromOriginal scope.commitments.projection) sprout
  sproutTree : completion.sprout = sprout.current
  sproutTrace : completion.trace = sprout.trace
  sapling : WorkerCompletion.SaplingSource (treeInterpreters Sha256.hash Blake2b256.hash)
    scope.prepared scope.commitments.projection completion
  note : WorkerCompletion.NoteSource (treeInterpreters Sha256.hash Blake2b256.hash)
    scope.prepared scope.commitments.projection completion
  inactive : InactiveActionTrees scope completion
  history : HistorySource scope.prepared completion child
  counts : completion.sigops = (sigopsPlan scope).total
  combined : completion.blockCommitment = if scope.selected.headerRoot = .historyAndAuthorization
    then some scope.prepared.block.commitment else none
  installed : SourceCompletionRules scope.prepared completion child

theorem TransitionCore.fold {sdk parent input scope sprout completion child}
    (core : TransitionCore sdk parent input scope sprout completion child) :
    SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared :=
  core.preparation.original.binding.1.symm ▸ core.preparation.original.binding.2.1.symm ▸ core.preparation.fold

/-- The operational Sprout plan is derived, not supplied by the source. -/
theorem TransitionCore.sproutSource {sdk parent input scope sprout completion child}
    (core : TransitionCore sdk parent input scope sprout completion child) :
    SproutConstruction.PlanSource scope sprout :=
  core.sproutFrontiers.planSource core.preparation.original core.fold

theorem TransitionCore.writerParent {sdk parent input scope sprout completion child}
    (core : TransitionCore sdk parent input scope sprout completion child) : SproutWriterParent scope sprout :=
  sproutWriterParent_of_frontiers core.sproutFrontiers

/-- A historical adapter on another supported branch can realize the exact
same trees and original scoped history without any assertion about its
worker, authorization receipts or comparison route. -/
theorem TransitionCore.trees {sdk parent input scope sprout completion child}
    (core : TransitionCore sdk parent input scope sprout completion child) :
    LocalTrees.InputSource scope ∧ ∃ tree, TreesRealization scope sprout completion tree :=
  trees_of_source core.preparation.original core.fold core.sproutSource core.writerParent
    core.note core.sapling core.inactive core.history.localTree

end Zcash.Runtime.Historical.BranchProbe.LocalSource
