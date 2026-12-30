module

public import Zcash.Chain.Historical.Monetary.Cut
public import Zcash.Chain.Historical.Monetary.CreatorPaths
import all Zcash.Chain.Historical.Lifecycle.Structural

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Branch Zcash.Validation.Historical UtxoProvenance
open Zcash.Primitives.Pedersen.Protocol (tree)
open ActionAuthorization (Pool)

/-- Read the anchor at the exact recorded height, rather than identifying
prefixes by equality of their roots. -/
private theorem saplingRootAt {p parent k anchor} (accepted : CutAncestry p parent)
    (found : (SaplingHistory.anchorValues parent.state.profile (occurrences parent))[k]? = some anchor) :
    ∃ cut, cut.state.sapling.current.root = anchor ∧ CutAncestry p cut ∧
      cut.state.profile = parent.state.profile ∧ occurrences cut = (occurrences parent).take k := by
  have within : k ≤ parent.records.length := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    simp [SaplingHistory.anchorValues, occurrences] at bound
    omega
  obtain ⟨cut, _, suffix, selected, count, profile⟩ := accepted.prefix within
  have originals := suffix.prefix
  rw [count] at originals
  refine ⟨cut, ?_, selected, profile, originals.symm⟩
  rw [selected.saplingRoot, ← originals, profile]
  cases k with
  | zero => simpa [SaplingHistory.anchorValues] using Option.some.inj found
  | succ i =>
    have takeLen : ((occurrences parent).take (i + 1)).length = i + 1 :=
      List.length_take_of_le (by simpa [occurrences] using within)
    simp only [SaplingHistory.anchorValues, List.getElem?_cons_succ] at found
    rw [List.getLast?_eq_getElem?, takeLen, Nat.add_sub_cancel,
      List.getElem?_take_of_lt (Nat.lt_succ_self _), ← List.getElem?_map, found]
    rfl

/-- The selected prefix itself supplies every registered anchor's installed
tree, original bytes and namespace-local position counts. -/
theorem CutAncestry.registeredTrees {p parent} (accepted : CutAncestry p parent)
    (pedersen : p.pedersen = tree)
    (saplingRoot : SaplingTreeValidation.InitialRootAgreement p.pedersen parent.state.profile)
    (modernRoot : NoteTreeValidation.InitialRootAgreement p.sinsemilla) :
    RegisteredTrees p parent ∧ ∀ pool : ShieldedPool,
      pool.leafCount parent.state = (pool.commitments (occurrences parent)).length := by
  have modern := accepted.modernTrees modernRoot
  refine ⟨⟨accepted.saplingAnchors, fun pool => (modern pool).2.anchors, ?_, ?_,
    fun hit => accepted.originalAt hit, fun pool => (modern pool).2.unique, ?_⟩, ?_⟩
  · intro k anchor found
    obtain ⟨cut, root, selected, profile, originals⟩ := saplingRootAt accepted found
    have represented := selected.saplingTree (profile.symm ▸ saplingRoot)
    exact ⟨cut.state, root, originals ▸ pedersen ▸ represented⟩
  · intro pool k anchor policy
    have within : k ≤ parent.records.length := by
      rcases policy with ⟨rfl, _⟩ | ⟨i, _, rfl, found, _⟩
      · exact Nat.zero_le _
      · have member := (List.getElem?_eq_some_iff.mp found).1
        rw [List.length_take] at member
        exact Nat.succ_le_of_lt (by simpa [occurrences] using Nat.lt_of_lt_of_le member (Nat.min_le_right _ _))
    obtain ⟨cut, _, suffix, selected, count, _⟩ := accepted.prefix within
    have originals := suffix.prefix
    rw [count] at originals
    have root := selected.modernRoot pool
    rw [← originals, policy.lookupRoot within] at root
    obtain ⟨leaves, encoded, frontier, _, _, represented, encodedRoot⟩ := (selected.modernTrees modernRoot pool).1
    exact ⟨leaves, by simpa only [originals] using encoded, represented.length ▸ frontier.count_le,
      encodedRoot.symm.trans root⟩
  · intro pool
    cases pool with
    | sapling =>
      have inv := accepted.saplingInventory saplingRoot
      exact ⟨_, inv.nullifiers, inv.unique⟩
    | orchard => exact ⟨_, (modern .orchard).2.nullifiers, (modern .orchard).2.unique⟩
    | ironwood => exact ⟨_, (modern .ironwood).2.nullifiers, (modern .ironwood).2.unique⟩
  · intro pool
    cases pool with
    | sapling => exact (accepted.saplingInventory saplingRoot).leafCount
    | orchard => exact (modern .orchard).2.leafCount
    | ironwood => exact (modern .ironwood).2.leafCount

end Zcash.Chain.Historical.Monetary
