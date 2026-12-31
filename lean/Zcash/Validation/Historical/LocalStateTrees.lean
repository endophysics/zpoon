module

public import Zcash.Validation.Historical.LocalStateCompletion
public import Zcash.Validation.Historical.LocalTrees.CompletionProofs
import all Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Validation.Historical.HistoryChainProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open MixedBlockValidation (Accepted SproutReady ReceiptMode)
open Zcash.Primitives.Historical (Receipt)
open Zcash.Primitives.Blake2b256 (hash)

/-- The selected history format consumes the roots of the pools actually
installed. An inactive pool's retained cache is not substituted into bytes
of an epoch where that pool has no role. -/
private theorem candidate_from_installed {prepared : Zcash.Validation.Historical.Prepared}
    {completion : Completion} {after : State} {selected : CheckedHistory.Selection}
    (chosen : CheckedHistory.selectWindows prepared = .ok selected)
    (installed : acceptPrepared prepared completion = .ok after) :
    CheckedHistory.candidateLeaf prepared completion selected.next =
      CheckedHistory.candidateLeafForRoots prepared (CheckedHistory.PoolRoots.ofState after) selected.next := by
  cases occurrence : selected.next with
  | none => rfl
  | some window =>
    have policy := CheckedHistory.candidateWindow_format chosen occurrence
    have fields := CheckedHistory.accepted_leaf_roots installed
      (CheckedHistory.formatUsesOrchard policy) (fun v3 => CheckedHistory.formatUsesIronwood (v3 ▸ policy))
    unfold CheckedHistory.sourceLeafFields at fields
    rw [← CheckedHistory.countActivities_eq_sourceCounts] at fields
    simp only [CheckedHistory.candidateLeaf, CheckedHistory.candidateLeafForRoots, fields]

/-- The history stored by the installed edge is the one produced from the
local trees and the exact parent's decoded, policy-selected MMR. This reads
back the existing stage theorem; the comparison row is not a native premise. -/
theorem finish_installs_local_history {scope : MixedBlockValidation.Prepared} {tree : LocalTrees.Result scope}
    {mode : ReceiptMode} {rows : List Receipt} {sprout : Option (SproutReady scope)}
    {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla} {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {result : Accepted} (history : LocalTrees.HistorySource scope.prepared tree.roots tree.history)
    (roots : CheckedHistory.PoolRoots.ofState result.after = tree.roots)
    (finished : MixedBlockValidation.finishFor mode hash sinsemilla pedersen scope rows sprout = .ok result) :
    result.after.history = tree.history := by
  obtain ⟨_, choice, parent, next, _, _, _, _, _, selected, planned, first, last⟩ :=
    MixedBlockValidation.finishFor_success_phases mode hash scope rows result finished
  obtain ⟨old, leaf, retained, built, _, _, previous, made, read, advanced, install⟩ :=
    CheckedHistory.planCompleted_success_stages planned first last
  have actual := CheckedHistory.install_sound install
  rw [candidate_from_installed selected actual.2, roots] at made
  obtain ⟨window, old', leaf', retained', select', previous', read', made', advanced'⟩ := history
  have sameWindow := Except.ok.inj (selected.symm.trans select')
  subst window
  have sameParent := Except.ok.inj (previous.symm.trans previous')
  subst old'
  have sameRetained := Except.ok.inj (read.symm.trans read')
  subst retained'
  have sameLeaf := Except.ok.inj (made.symm.trans made')
  subst leaf'
  exact actual.1.trans (Except.ok.inj (advanced.symm.trans advanced'))

/-- Each complete tree cache, not merely its root or count, is the one
computed locally. The trace retains same-transaction Sprout intermediates. -/
structure TreeInstallation {scope : MixedBlockValidation.Prepared} (tree : LocalTrees.Result scope)
    (result : Accepted) : Prop where
  sprout : result.after.sprout.current = tree.sprout.current
  trace : result.completion.trace = tree.sprout.trace
  sapling : result.after.sapling.current = tree.sapling
  orchard : result.after.orchard.current = tree.orchard
  ironwood : result.after.ironwood.current = tree.ironwood
  history : result.after.history = tree.history

theorem Installed.trees {p : Plan} {packet : Materialized p} {result : Accepted}
    {sha before cursor receivedAt sprout}
    (done : Installed p packet result)
    (original : MixedBlockValidation.PreparedSource sha hash before cursor receivedAt p.scope)
    (selected : p.mode.trees = true)
    (finished : MixedBlockValidation.finishFor p.authorization hash LocalTrees.sinsemilla LocalTrees.pedersen
      p.scope packet.receipts sprout = .ok result) :
    ∃ tree, packet.produced.trees = some tree ∧ LocalTrees.Source p.scope tree ∧ TreeInstallation tree result := by
  have computed := done.produced.trees
  simp only [selected, ↓reduceIte] at computed
  obtain ⟨tree, made, found⟩ := computed
  have source := LocalTrees.produce_sound original made
  obtain ⟨sapling, orchard, ironwood⟩ := LocalTrees.finishFor_installsNoteTrees (LocalTrees.produce_steps made) finished
  have roots : CheckedHistory.PoolRoots.ofState result.after = tree.roots := by
    simp [CheckedHistory.PoolRoots.ofState, LocalTrees.Result.roots, sapling, orchard, ironwood]
  have sprout := done.sprout tree found
  have effects := acceptPrepared_success_completion_effects _ _ _ done.accepted
  exact ⟨tree, found, source, effects.2.2.2.2.2.2.1.trans sprout.1, sprout.2,
    sapling, orchard, ironwood, finish_installs_local_history source.history roots finished⟩

end Zcash.Validation.Historical.LocalState
