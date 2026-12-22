module

public import Tests.NU8Witness.CacheData
public import Tests.NU8Witness.Data
import all Tests.NU8Witness.Data
import all Tests.NU8Witness.CacheData
import all Tests.NU8Witness.Bytes
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold
import all Zcash.Commitments.History.NodeSpec
import all Zcash.Commitments.History.NodeExec
import all Zcash.Upgrades.Historical
import all Zcash.Network.Historical
import all Zcash.Experimental.NU8.Acceptance.History
import all Zcash.Experimental.NU8.Acceptance.Admissibility
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Validation.Historical.HistorySpec
import all Zcash.Commitments.History.CacheExec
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

deriving instance DecidableEq for Except

theorem oldImport : History.importCache oldEpoch 498 498 cache498 = .ok oldFrontier := by
  decide +kernel

theorem oldTree : SourceFrontier Blake2b256.Model.hash oldEpoch [oldLeaf] oldFrontier := by
  constructor
  · rfl
  · exact .cons (by decide) .leaf .nil

theorem oldWindow (book : Book) :
    History.parentWindow (prior book) 499 = some ⟨oldEpoch,498⟩ := by
  simp only [History.parentWindow, prior, show ¬499 ≤ 498 by decide, ↓reduceIte]
  change windowAt profile.consensus 498 = some ⟨oldEpoch,498⟩
  simp only [windowAt, Zcash.Upgrades.Historical.eraAt,
    Zcash.Upgrades.Historical.eraAtUnchecked, profile]
  decide +kernel

theorem initialMMRWithHash (oldHash : historyDigest Blake2b256.Model.hash oldEpoch
    (sourceBytes .v3 oldLeaf) = cache498.root) (book : Book) : History.Represented (prior book) := by
  refine ⟨499, ⟨oldEpoch,498⟩, cache498, [oldLeaf], oldFrontier, ?_, ?_, ?_, ?_, ?_,
    History.importCache_representation oldImport, oldTree, ?_⟩
  · rfl
  · decide
  · change 499 ≤ 498 + 1
    decide
  · exact oldWindow book
  · rfl
  · exact ⟨_, [], oldLeaf, rfl, .nil, oldHash.symm⟩

theorem singletonFrontier {hash : Blake2b256.Interpretation} {epoch : Epoch}
    {leaf : Node} {f : Frontier} (h : SourceFrontier hash epoch [leaf] f) :
    f = ⟨1,1,[⟨⟨0,0,0⟩,leaf⟩]⟩ := by
  have count := h.leafCount
  have geo := h.geometry
  have peaks := h.peaks
  cases f with
  | mk lc nc ps =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at count
    subst lc
    have nodes : nc = 1 := by simpa [persistentNodes, occupiedCount] using geo.2
    subst nc
    cases ps with
    | nil => have := geo.1; simp [peakLayout, occupiedLevels, occupiedLevelsFrom, layoutNewest] at this
    | cons p rest =>
      cases rest with
      | cons q rest => simp [peakLayout, occupiedLevels, occupiedLevelsFrom, layoutNewest] at geo
      | nil =>
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at peaks
        generalize he : [leaf] = ls at peaks
        generalize hn : 1 = n at peaks
        cases peaks with
        | cons bound tree tail =>
          cases tail
          simp only [List.nil_append] at he
          cases tree with
          | leaf =>
            cases he
            rfl
          | @join level older left newer right l r =>
            have len := l.length
            have len' := r.length
            have total := congrArg List.length he
            simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_append] at total
            have positive : 0 < 2 ^ level := Nat.pow_pos (by decide)
            omega

theorem singletonLeaves {hash : Blake2b256.Interpretation} {epoch : Epoch}
    {a : Node} {leaves : List Node}
    (h : SourceFrontier hash epoch leaves ⟨1,1,[⟨⟨0,0,0⟩,a⟩]⟩) :
    leaves = [a] := by
  have count := h.leafCount
  cases leaves with
  | nil => simp at count
  | cons x xs =>
    cases xs with
    | cons y ys => simp at count
    | nil =>
      have same := singletonFrontier h
      have node := congrArg (fun (f : Frontier) => f.peaks.head?.map (fun p => p.node)) same
      simpa using node.symm

theorem perfectOne {hash : Blake2b256.Interpretation} {epoch : Epoch} {a node : Node}
    {level : Nat} (h : Perfect hash epoch level [a] node) : node = a := by
  generalize hs : [a] = xs at h
  cases h with
  | leaf => simpa using hs.symm
  | @join level older left newer right l r =>
    have len := l.length
    have len' := r.length
    have total := congrArg List.length hs
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_append] at total
    have positive : 0 < 2 ^ level := Nat.pow_pos (by decide)
    omega

theorem appendOneFits {hash : Blake2b256.Interpretation} {epoch : Epoch} {a : Node}
    (fa : Node.Fits epoch.format a) : AppendFits hash epoch [] a := by
  intro earlier segment level node eq tree
  cases earlier with
  | nil =>
    simp only [List.nil_append] at eq
    subst segment
    exact (perfectOne tree) ▸ fa
  | cons x xs =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
    have segmentEmpty : segment = [] := by
      have tail := eq.2
      exact (by simpa using tail : xs = [] ∧ segment = []).2
    have length := tree.length
    simp only [segmentEmpty, List.length_nil] at length
    have : 0 < 2 ^ level := Nat.pow_pos (by decide)
    omega

theorem perfectTwo {hash : Blake2b256.Interpretation} {epoch : Epoch} {a b node : Node}
    {level : Nat} (h : Perfect hash epoch level [a,b] node) :
    node = parentValue hash epoch a b := by
  generalize hs : [a,b] = xs at h
  cases h with
  | leaf => simp at hs
  | @join level older left newer right l r =>
    have len := l.length
    have len' := r.length
    have total := congrArg List.length hs
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_append] at total
    have positive : 0 < 2 ^ level := Nat.pow_pos (by decide)
    have lens : older.length = 1 ∧ newer.length = 1 := by omega
    cases older with
    | nil => simp at lens
    | cons x xs =>
      cases xs with
      | cons y ys => simp at lens
      | nil =>
        cases newer with
        | nil => simp at lens
        | cons z zs =>
          cases zs with
          | cons y ys => simp at lens
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hs
            obtain ⟨rfl,rfl⟩ := hs
            rw [perfectOne l, perfectOne r]

theorem appendTwoFits {hash : Blake2b256.Interpretation} {epoch : Epoch} {a b : Node}
    (fb : Node.Fits epoch.format b)
    (fp : Node.Fits epoch.format (parentValue hash epoch a b)) :
    AppendFits hash epoch [a] b := by
  intro earlier segment level node eq tree
  cases earlier with
  | nil =>
    simp only [List.nil_append] at eq
    subst segment
    exact (perfectTwo tree) ▸ fp
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
      obtain ⟨_, rfl⟩ := eq
      exact (perfectOne tree) ▸ fb
    | cons y ys =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
      have segmentEmpty : segment = [] := by
        have tail := eq.2.2
        exact (by simpa using tail : ys = [] ∧ segment = []).2
      have positive := tree.length
      simp only [segmentEmpty, List.length_nil] at positive
      have : 0 < 2 ^ level := Nat.pow_pos (by decide)
      omega

theorem firstImport : History.importCache History.epoch 499 499 cache499 = .ok firstFrontier := by
  decide +kernel

theorem firstTree : SourceFrontier Blake2b256.Model.hash History.epoch [firstLeaf] firstFrontier := by
  constructor
  · rfl
  · exact .cons (by decide) .leaf .nil

theorem firstExport : History.exportCache History.epoch firstFrontier cache499.root = .ok cache499 := by
  decide +kernel

theorem firstLeafSource (book : Book) :
    SourceLeaf .v3 (History.fields (prior book) (block false)
      ((proposal false).rows.map ShieldedState.events)
      (roots (((input false).fill emptyTrees cache499).after (prior book)).pools)) firstLeaf := by
  apply makeLeaf_eq_ok_iff.mp
  change makeLeaf .v3 (History.fields (prior (∅ : Book)) (block false)
      ((proposal false).rows.map ShieldedState.events)
      (roots (((input false).fill emptyTrees cache499).after (prior (∅ : Book))).pools)) = .ok firstLeaf
  decide +kernel

def secondLeaf : Node := sourceLeafFields
  ⟨headerId true,500,bits,500,⟨saplingRoot,0⟩,some ⟨action.root,0⟩,some ⟨action.root,0⟩⟩ 17

theorem secondLeafSource (book : Book) :
    SourceLeaf .v3 (History.fields (state book true) (block true)
      ((proposal true).rows.map ShieldedState.events)
      (roots (((input true).fill emptyTrees (parentCache true)).after (state book true)).pools))
      secondLeaf := by
  apply makeLeaf_eq_ok_iff.mp
  change makeLeaf .v3 (History.fields (state (∅ : Book) true) (block true)
      ((proposal true).rows.map ShieldedState.events)
      (roots (((input true).fill emptyTrees (parentCache true)).after (state (∅ : Book) true)).pools))
      = .ok secondLeaf
  decide +kernel

theorem firstCacheWithHash (firstHash : historyDigest Blake2b256.Model.hash History.epoch
    (sourceBytes .v3 firstLeaf) = cache499.root) (book : Book) (mmr : MMR)
    (h : HistorySource (prior book) (block false) ((proposal false).rows.map ShieldedState.events)
      (((input false).fill emptyTrees mmr).after (prior book)) mmr) : mmr = cache499 := by
  obtain ⟨p, leaves, activation, order, window, present, leafSource, retained, advanced, root,
    imported, tree, parentRoot, advancedTree, rootSource, exported⟩ := h
  have start : p.start = 499 := by simpa [prior, profile] using activation.symm
  have leafEq : p.leaf = firstLeaf := by
    apply Except.ok.inj
    exact (makeLeaf_eq_ok_iff.mpr leafSource).symm.trans (makeLeaf_eq_ok_iff.mpr (firstLeafSource book))
  have af : advanced = firstFrontier := by
    apply singletonFrontier
    simpa [start, prior, firstFrontier, leafEq] using advancedTree
  subst advanced
  obtain ⟨first, rest, bag, peaks, bagSource, rootEq⟩ := rootSource
  change [⟨⟨0,0,0⟩,firstLeaf⟩] = first :: rest at peaks
  cases peaks
  cases bagSource
  change root = historyDigest Blake2b256.Model.hash History.epoch (sourceBytes .v3 firstLeaf) at rootEq
  have rootValue : root = cache499.root := rootEq.trans firstHash
  rw [rootValue] at exported
  exact Except.ok.inj (exported.symm.trans firstExport)

end Tests.NU8Witness
