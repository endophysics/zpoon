module

public import Tests.NU8Witness.CachePair
public import Tests.NU8Witness.CacheHashes
import all Tests.NU8Witness.Data
import all Zcash.Experimental.NU8.Acceptance.Admissibility
import all Zcash.Experimental.NU8.Acceptance.History
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Zcash.Commitments.History.FrontierSpec

@[expose] public section

set_option maxRecDepth 8192
namespace Tests.NU8Witness
open Zcash.Types Zcash.Transaction Zcash.Encoding.Fields Zcash.Primitives
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical hiding State
open Zcash.Chain.Historical Zcash.Network.Historical
open Zcash.Commitments.History Zcash.Validation.Historical.CheckedHistory
open Zcash.Experimental.NU8.ShieldedState (roots)

theorem initialMMR (book : Book) : History.Represented (prior book) :=
  initialMMRWithHash oldHash book

theorem firstCache (book : Book) (mmr : MMR)
    (h : HistorySource (prior book) (block false) ((proposal false).rows.map ShieldedState.events)
      (((input false).fill emptyTrees mmr).after (prior book)) mmr) : mmr = cache499 :=
  firstCacheWithHash firstHash book mmr h

theorem cacheReady (book : Book) (b : Bool)
    (matchHeader : Block.HeaderMatch Blake2b256.Model.hash (flight b).context.block
      (block b) (checked b)) :
    History.CanonicalRequirements (state book b) (block b)
      ((proposal b).rows.map ShieldedState.events)
      (roots (((input b).fill emptyTrees (parentCache b)).after (state book b)).pools) := by
  cases b
  · intro start old parent leaves retained activation positive order window present representation ancestry root
    have startEq : start = 499 := by simpa [state, prior, profile] using activation.symm
    subst start
    have oldEq : old = ⟨oldEpoch,498⟩ := Option.some.inj (window.symm.trans (oldWindow book))
    have parentEq : parent = cache498 := by simpa [state, prior] using present.symm
    subst old
    subst parent
    have retainedEq : retained = oldFrontier := by
      have run := History.importCache_complete representation
      exact Except.ok.inj (run.symm.trans oldImport)
    subst retained
    have leavesEq : leaves = [oldLeaf] := singletonLeaves ancestry
    subst leaves
    refine ⟨firstLeaf, checked false, ?_⟩
    constructor
    · exact matchHeader
    · change History.associated [coinRow false] [ShieldedState.events (cbResolved false)] = true
      simp only [History.associated, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨rfl,rfl⟩, trivial⟩
    · change cacheCapacity 1 = true
      decide +kernel
    · exact firstLeafSource book
    · refine ⟨_, [], rfl, .nil ?_⟩
      decide +kernel
    · change cacheCapacity 1 = true
      decide +kernel
    · simp [state, prior, Frontier.empty]
    · apply appendOneFits
      decide +kernel
    · change match Plan.eval Blake2b256.Model.hash (appendPlan History.epoch Frontier.empty firstLeaf) with
      | .error _ => True
      | .ok advanced => ∃ first rest root out, advanced.peaks = first :: rest ∧
          BagFits Blake2b256.Model.hash History.epoch first.node rest ∧
          SourceRoot Blake2b256.Model.hash History.epoch advanced root ∧ out.root = root ∧
          History.CacheRepresentation History.epoch 499 499 out advanced
      have append : Plan.eval Blake2b256.Model.hash (appendPlan History.epoch Frontier.empty firstLeaf) =
          .ok firstFrontier := by decide +kernel
      rw [append]
      refine ⟨_, [], cache499.root, cache499, rfl, .nil ?_, ?_, rfl,
        History.importCache_representation firstImport⟩
      · decide +kernel
      · exact ⟨_, [], firstLeaf, rfl, .nil, firstHash.symm⟩
  · intro start old parent leaves retained activation positive order window present representation ancestry root
    have startEq : start = 499 := by
      change some 499 = some start at activation
      exact (Option.some.inj activation).symm
    subst start
    have oldEq : old = ⟨History.epoch,499⟩ := by
      change some ⟨History.epoch,499⟩ = some old at window
      exact (Option.some.inj window).symm
    have parentEq : parent = cache499 := by
      change some cache499 = some parent at present
      exact (Option.some.inj present).symm
    subst old
    subst parent
    have retainedEq : retained = firstFrontier := by
      have run := History.importCache_complete representation
      exact Except.ok.inj (run.symm.trans firstImport)
    subst retained
    have leavesEq : leaves = [firstLeaf] := singletonLeaves ancestry
    subst leaves
    refine ⟨secondLeaf, checked true, ?_⟩
    constructor
    · exact matchHeader
    · change History.associated [coinRow true,spendRow]
        [ShieldedState.events (cbResolved true),ShieldedState.events spendResolved] = true
      simp only [History.associated, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨rfl,rfl⟩, ⟨⟨rfl,rfl⟩, trivial⟩⟩
    · change cacheCapacity 2 = true
      decide +kernel
    · exact secondLeafSource book
    · refine ⟨_, [], rfl, .nil ?_⟩
      decide +kernel
    · change cacheCapacity 2 = true
      decide +kernel
    · intro peak mem
      change peak ∈ [⟨⟨0,0,0⟩,firstLeaf⟩] at mem
      simp only [List.mem_singleton] at mem
      subst peak
      decide +kernel
    · change AppendFits Blake2b256.Model.hash History.epoch [firstLeaf] secondLeaf
      exact appendTwoFits (by decide +kernel) pairFits
    · exact pairChild

end Tests.NU8Witness
