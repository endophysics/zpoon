module

public import Tests.NU8Witness.Data
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives Zcash.Pools
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical
open ShieldedState

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem initialFidelity (book : Book) {m : Meaning}
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (hist : History.Represented (prior book)) : Fidelity m (prior book) := by
  refine ⟨⟨[], [], []⟩, ?_, ?_, ?_, hist⟩
  · exact ⟨none, initialS.2, rfl, rfl, initialS.1⟩
  · refine ⟨none, ?_, rfl, rfl, ?_⟩
    · change Orchard.NoteTree.Codec.Format action.frontier none
      apply Orchard.NoteTree.Codec.decode_iff.mp
      rfl
    · exact initialM.symm
  · refine ⟨none, ?_, rfl, rfl, ?_⟩
    · change Orchard.NoteTree.Codec.Format action.frontier none
      apply Orchard.NoteTree.Codec.decode_iff.mp
      rfl
    · exact initialM.symm

theorem noCommitments (book : Book) (b : Bool) (pool : ShieldedState.Pool) :
    ShieldedState.commitments pool (((retained book b).view (job book b)).proposal.rows.map events) = [] := by
  change ShieldedState.commitments pool ((resolved b).map events) = []
  cases b <;> cases pool <;> decide +kernel

theorem effectsReady (book : Book) (b : Bool) :
    EffectsAdmission (state book b) ((retained book b).view (job book b)) (input b).fresh := by
  cases b <;> refine ⟨{ sf := none, ofr := none, ifr := none, activeS := ?_, activeO := ?_, activeI := ?_, orchard := ?_, inventory := ?_, saplingFormat := ?_, orchardFormat := ?_, ironwoodFormat := ?_, saplingCount := ?_, orchardCount := ?_, ironwoodCount := ?_, saplingBound := ?_, orchardBound := ?_, ironwoodBound := ?_, saplingResource := ?_, modernResource := ?_, saplingCanonical := ?_, orchardCanonical := ?_, ironwoodCanonical := ?_ }⟩ <;> (try rfl) <;> (try (simp only [noCommitments, List.length_nil, Nat.add_zero, List.not_mem_nil, false_implies, implies_true])) <;> (try decide +kernel)
  all_goals try (change Sapling.NoteTree.Codec.Format sapling.frontier none; apply Sapling.NoteTree.Codec.decode_iff.mp; rfl)
  all_goals try (change Orchard.NoteTree.Codec.Format action.frontier none; apply Orchard.NoteTree.Codec.decode_iff.mp; rfl)
  all_goals try (change ∀ r ∈ [events (cbResolved false)], OrchardRule r; simp only [List.mem_singleton, forall_eq]; decide +kernel)
  all_goals try (change ∀ r ∈ [events (cbResolved true), events spendResolved], OrchardRule r; simp only [List.mem_cons, forall_eq_or_imp]; decide +kernel)
  all_goals apply (Inventory.check_iff _ _ _).mp
  all_goals first
    | change Inventory.check (state (∅ : Book) false).asState ((resolved false).map events) = .ok (input false).fresh
    | change Inventory.check (state (∅ : Book) true).asState ((resolved true).map events) = .ok (input true).fresh
  all_goals rfl

theorem extensionEmpty (book : Book) (b : Bool) {m : Meaning} (trees : TreesAt)
    (h : SourceHistory.Extension m (state book b) ((retained book b).view (job book b)) trees) :
    trees = emptyTrees := by
  obtain ⟨leaves, inputs, parent, source, post⟩ := h
  have ss : inputs.sapling.leaves = [] := by
    have h := source.1
    simpa [noCommitments] using h
  have os : inputs.orchard.leaves = [] := by
    have h := source.2.1
    simpa [noCommitments] using h
  have is : inputs.ironwood.leaves = [] := by
    have h := source.2.2
    simpa [noCommitments] using h
  have a := TreeCanonical.sapling_extension_unique parent.sapling parent.sapling post.1 (by simpa [ss] using parent.sapling)
  have c := TreeCanonical.modern_extension_unique parent.orchard parent.orchard post.2.1 (by simpa [os] using parent.orchard)
  have d := TreeCanonical.modern_extension_unique parent.ironwood parent.ironwood post.2.2 (by simpa [is] using parent.ironwood)
  cases trees
  cases b <;> simp_all [state, emptyTrees, prior, SourceHistory.Input.fill, Prescription.after, pool, sapling, action]

end Tests.NU8Witness
