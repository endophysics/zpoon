import Zcash.Runtime.Historical.LocalSourceReadTrees
import Zcash.Runtime.Historical.LocalHistoryReadback
import Zcash.Runtime.Historical.RawLocalOpeningSource
import Zcash.Primitives.Sinsemilla.EmptyRoot

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Types (Hash32)
open SproutConstruction (ParentFrontiers TreeInterprets)

/-- The state stores the full frontier at a root. An insertion can replace an
older value at the same root; the interpretation always follows the value
actually found, without requiring root or compression injectivity. -/
private theorem sproutAnchorInsert {anchors : Std.TreeMap Hash32 TreeState} {current : TreeState}
    (old : ∀ (root : Hash32) value, anchors[root]? = some value → ∃ leaves, TreeInterprets value leaves)
    (added : ∃ leaves, TreeInterprets current leaves) :
    ∀ (root : Hash32) value, (anchors.insert current.root current)[root]? = some value →
      ∃ leaves, TreeInterprets value leaves := by
  intro root value found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases Option.some.inj found
    exact added
  · exact old root value found

/-- Canonical startup interprets all four empty trees in the state produced
by the original-byte initializer. The only configured root agreement needed
is the two cache pairs already checked at local startup. -/
theorem parentTrees_of_genesis {profile raw root} (genesis : LocalHeader.GenesisSource profile raw root)
    (caches : RawLocalOpening.EmptyCaches profile) : ParentFrontiers root.sprout ∧ NoteParent root := by
  obtain ⟨_, _, _, _, _, origin, _⟩ := genesis.original
  obtain ⟨profileEq, _, _, _, _, _, _, fields⟩ := origin
  obtain ⟨_, _, _, _, _, sprout, anchors, _, _, _, sapling, _, _, _, orchard, ironwood, _⟩ := fields
  have sproutEmpty : TreeInterprets root.sprout.current [] := by
    rw [sprout]
    exact Zcash.Pools.Sprout.NoteTree.emptyMatches_interprets caches.sprout
  have stored : root.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert
      root.sprout.current.root root.sprout.current := by
    rw [sprout]
    exact anchors
  have actionRoot : NoteTreeValidation.InitialRootAgreement LocalTrees.sinsemilla :=
    Zcash.Primitives.Sinsemilla.initialRoot
  have actionEmpty := NoteTreeValidation.initialTree LocalTrees.sinsemilla actionRoot
  refine ⟨⟨⟨[], sproutEmpty⟩, ?_⟩, ⟨profileEq.symm ▸ caches.saplingAgreement, actionRoot, ?_, ?_, ?_⟩⟩
  · rw [stored]
    exact sproutAnchorInsert (by intro key value hit; simp at hit) ⟨[], sproutEmpty⟩
  · rw [sapling]
    exact ⟨[], SaplingTreeValidation.initialTree_represents LocalTrees.pedersen profile caches.saplingAgreement⟩
  · exact ⟨[], orchard.symm ▸ actionEmpty⟩
  · exact ⟨[], ironwood.symm ▸ actionEmpty⟩

private theorem actionRepresents {pool scope built}
    (source : LocalTrees.ActionSource pool scope built)
    (prior : ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves
      (NoteTreeValidation.Pool.parent pool scope.prepared.before).current) :
    ∃ leaves, NoteTreeValidation.TreeRepresents LocalTrees.sinsemilla leaves built := by
  cases active : NoteTreeValidation.Pool.active pool scope.prepared with
  | false =>
    rw [show built = (NoteTreeValidation.Pool.parent pool scope.prepared.before).current by
      simpa only [LocalTrees.ActionSource, active, Bool.false_eq_true, ↓reduceIte] using source]
    exact prior
  | true =>
    obtain ⟨_, earlier⟩ := prior
    obtain ⟨_, _, represented⟩ := source.represents active earlier
    exact ⟨_, represented⟩

/-- A record's local state observation exposes the actual producer and
installation. Advance the global Sprout stream and each active note stream
using the ordered original commitments, carrying inactive trees unchanged. -/
theorem parentTrees_of_observed {sdk providers edge} (selected : StartupSelection sdk providers)
    (observed : LocalStateObserved WorkerLocalExecution.interpretations providers.state providers.receiptMode edge)
    (sprout : ParentFrontiers edge.before.sprout) (note : NoteParent edge.before) :
    ParentFrontiers edge.after.sprout ∧ NoteParent edge.after := by
  obtain ⟨scope, _, original, _, installed, _, finished⟩ := observed
  have selectedTrees := (WorkerLocalExecution.LocalSelection.ofStartup selected.startup).trees
  obtain ⟨tree, _, computed, effects⟩ := installed.trees original selectedTrees finished
  have bound : scope.prepared.before = edge.before := original.binding.1
  have profile : edge.after.profile = edge.before.profile :=
    ((acceptPrepared_success_state_effects _ _ _ installed.accepted).1.1).trans (congrArg State.profile bound)
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, current, anchors, _⟩, _⟩ := installed.rules
  have registered : edge.after.sprout.anchors = edge.before.sprout.anchors.insert
      edge.after.sprout.current.root edge.after.sprout.current := by
    rw [MixedBlockValidation.Accepted.prepared, installed.scope_eq, bound, ← current] at anchors
    exact anchors
  have global : ∃ leaves, TreeInterprets edge.after.sprout.current leaves := by
    obtain ⟨_, prior⟩ := sprout.current
    exact ⟨_, effects.sprout.symm ▸ computed.sprout.current_interprets (bound.symm ▸ prior)⟩
  refine ⟨⟨global, ?_⟩, ⟨profile.symm ▸ note.saplingInitial, note.noteInitial, ?_, ?_, ?_⟩⟩
  · rw [registered]
    exact sproutAnchorInsert sprout.anchor global
  · obtain ⟨_, prior⟩ := note.sapling
    obtain ⟨_, _, represented⟩ := computed.sapling.represents (bound.symm ▸ prior)
    exact ⟨_, effects.sapling.symm ▸ represented⟩
  · exact effects.orchard.symm ▸ actionRepresents computed.orchard (bound.symm ▸ note.orchard)
  · exact effects.ironwood.symm ▸ actionRepresents computed.ironwood (bound.symm ▸ note.ironwood)

/-- The same argument applies to a checked contender suffix and to newly
issued replay records from a retained cut. It uses no source-validity or
semantic-step premise on those records. -/
theorem parentTrees_of_suffix {sdk providers base fresh tip} (selected : StartupSelection sdk providers)
    (suffix : Suffix base fresh tip)
    (seen : ∀ edge ∈ fresh,
      LocalHistory.Observed WorkerLocalExecution.interpretations providers edge)
    (initial : ParentFrontiers base.state.sprout ∧ NoteParent base.state) :
    ParentFrontiers tip.state.sprout ∧ NoteParent tip.state := by
  induction suffix with
  | here => exact initial
  | @next earlier parent issued input result _ ih =>
    have prior := ih (fun edge mem => seen edge (List.mem_append_left _ mem))
    exact parentTrees_of_observed selected (seen ⟨issued,input,parent.state,result⟩ (by simp)).2
      prior.1 prior.2

end Zcash.Runtime.Historical.BranchProbe.LocalSource
