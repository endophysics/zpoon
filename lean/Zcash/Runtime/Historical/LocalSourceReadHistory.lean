module

public import Zcash.Runtime.Historical.LocalSourceHistory
public import Zcash.Runtime.Historical.LocalSourcePreparation
import all Zcash.Validation.Historical.HistoryChainProofs
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Commitments.History.FrontierExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Validation.Historical Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256 (hash)
open Zcash.Commitments.History
open WorkerCompletion (AppendSource RetainedHistory WindowSource sourceWindows)
open Zcash.Chain.Historical.Branch (Input)
open Zcash.Primitives

/-- The selected parent's historical cache has a source occurrence stream.
In addition to semantics, the source transition requires compact-size
representability for its retained peaks, joins and bagging (including
perfect suffixes not visited by the executable carry). -/
structure HistoryGeometry (parent : State) (input : Input) (blocks : List AcceptedOccurrence) : Prop where
  retainedBag : ∀ (window : Window) leaves frontier,
    sourceWindowAt parent.profile.consensus parent.height = some window →
    EpochLeaves window.epoch.format (blocks.drop (window.start - 1)) leaves →
    SourceFrontier hash window.epoch leaves frontier →
    (∀ first rest, frontier.peaks = first :: rest → BagFits hash window.epoch first.node rest)
  nextFit : ∀ (scope : MixedBlockValidation.Prepared) (roots : PoolRoots) (window : Window)
      (leaves : List Node) (base : Frontier) (leaf : Node),
    MixedBlockValidation.PreparedSource Sha256.hash hash parent (cursor input) input.receivedAt scope →
    sourceWindowAt parent.profile.consensus (parent.height + 1) = some window →
    (if window.start = parent.height + 1 then leaves = [] else
      EpochLeaves window.epoch.format (blocks.drop (window.start - 1)) leaves) →
    SourceFrontier hash window.epoch leaves base →
    SourceLeaf window.epoch.format
      (sourceLeafFields window.epoch.format (parent.height + 1) scope.prepared.block roots) leaf →
    (∀ peak ∈ base.peaks, Node.Fits window.epoch.format peak.node) ∧
      AppendFits hash window.epoch leaves leaf ∧
      ∀ advanced, SourceFrontier hash window.epoch (leaves ++ [leaf]) advanced →
        ∀ first rest, advanced.peaks = first :: rest → BagFits hash window.epoch first.node rest

/-- Only compact-format geometry and the actual retained chronology are
supplied. No source condition on the proposed successor is assumed. -/
def HistoryReadDomain (parent : State) (input : Input) : Prop :=
  ∃ blocks, HistoryOf hash blocks parent ∧ HistoryGeometry parent input blocks

private theorem cutList {a b c d : List α} (same : a ++ b = c ++ d) (length : a.length = c.length) :
    a = c ∧ b = d := by
  have front := congrArg (List.take a.length) same
  have rest := congrArg (List.drop a.length) same
  exact ⟨by simpa only [List.take_left, length, List.take_left'] using front,
    by simpa only [List.drop_left, length, List.drop_left'] using rest⟩

private theorem perfectUnique {epoch n aLeaves bLeaves a b} (one : Perfect hash epoch n aLeaves a)
    (two : Perfect hash epoch n bLeaves b) (same : aLeaves = bLeaves) : a = b := by
  induction one generalizing bLeaves b with
  | leaf => cases two; simpa using same
  | join old new left right =>
    cases two with
    | join old' new' =>
      obtain ⟨first,last⟩ := cutList same (old.length.trans old'.length.symm)
      rw [left old' first, right new' last]

private theorem peaksUnique {epoch lower aLeaves bLeaves n m a b}
    (one : SourcePeaks hash epoch lower aLeaves n a) (two : SourcePeaks hash epoch lower bLeaves m b)
    (same : aLeaves = bLeaves) (layout : a.map Peak.layout = b.map Peak.layout) : a = b := by
  induction one generalizing bLeaves m b with
  | nil => cases two <;> simp at layout ⊢
  | @cons lower level newer node older count peaks bound root prior ih =>
    cases two with
    | nil => simp at layout
    | cons bound' root' prior' =>
      simp only [List.map_cons, List.cons.injEq] at layout
      have levelEq := congrArg PeakLayout.level layout.1
      cases levelEq
      have olderLength := congrArg PeakLayout.start layout.1
      obtain ⟨first,last⟩ := cutList same olderLength
      have eqNode := perfectUnique root root' last
      have eqTail := ih prior' first layout.2
      exact congrArg₂ List.cons (by simp only [Peak.mk.injEq]; exact ⟨layout.1,eqNode⟩) eqTail

private theorem historyFrontierUnique {epoch leaves a b}
    (one : SourceFrontier hash epoch leaves a) (two : SourceFrontier hash epoch leaves b) : a = b := by
  have count := one.leafCount.trans two.leafCount.symm
  have nodes := one.geometry.2.trans ((congrArg persistentNodes count).trans two.geometry.2.symm)
  have layout := one.geometry.1.trans ((congrArg peakLayout count).trans two.geometry.1.symm)
  have back : a.peaks.reverse.map Peak.layout = b.peaks.reverse.map Peak.layout := by
    simpa only [List.map_reverse] using (congrArg List.reverse layout)
  have same := congrArg List.reverse (peaksUnique one.peaks two.peaks rfl back)
  simp only [List.reverse_reverse] at same
  cases a; cases b
  simp only [Frontier.mk.injEq]
  exact ⟨count,nodes,same⟩

private theorem candidateCapacity {p roots w leaf}
    (ran : candidateLeafForRoots p roots (some w) = .ok (some (w, leaf))) :
    cacheCapacity (p.before.height + 1 - w.start + 1) = true := by
  cases capacity : cacheCapacity (p.before.height + 1 - w.start + 1) <;>
    simp [candidateLeafForRoots, capacity, require, bind, Except.bind] at ran ⊢

private theorem appendCapacity {epoch before leaf after}
    (ran : Plan.eval hash (appendPlan epoch before leaf) = .ok after) : cacheCapacity (before.leafCount + 1) = true := by
  cases capacity : cacheCapacity (before.leafCount + 1) <;> simp [appendPlan, capacity, Plan.eval] at ran ⊢

private theorem retained_eq {p blocks w leaves frontier old actual}
    (source : RetainedHistory hash p blocks w leaves frontier)
    (planned : retainedPlan p.before w = .ok old)
    (imported : Plan.eval hash old = .ok actual) : frontier = actual := by
  cases source with
  | empty absent =>
    have same : Plan.done Frontier.empty = old := by simpa [retainedPlan, absent, pure] using planned
    exact Except.ok.inj (same.symm ▸ imported)
  | @active window ys fr cache present _ _ _ meaning _ =>
    have same : importPlan window.epoch window.start p.before.height cache = old := by
      simpa [retainedPlan, present] using planned
    rw [← same] at imported
    exact SourceCache.frontier_unique meaning (importPlan_sound imported).1

private theorem retained_of_domain {scope : MixedBlockValidation.Prepared} {input blocks}
    (prior : HistoryOf hash blocks scope.prepared.before)
    (geometry : HistoryGeometry scope.prepared.before input blocks) :
    ∃ leaves frontier, RetainedHistory hash scope.prepared blocks (sourceWindows scope.prepared).retained leaves frontier := by
  obtain ⟨_,_,meaning⟩ := prior
  change (match (sourceWindows scope.prepared).retained with | none => _ | some _ => _) at meaning
  cases selected : (sourceWindows scope.prepared).retained with
  | none => exact ⟨[],Frontier.empty,.empty (by simpa only [selected] using meaning)⟩
  | some window =>
    rw [selected] at meaning
    obtain ⟨cache,leaves,present,segment,frontier,tree,root,stored⟩ := meaning
    exact ⟨leaves,frontier,.active present segment tree root stored
      (geometry.retainedBag window leaves frontier selected segment tree)⟩

set_option maxHeartbeats 850000 in
/-- Interpret the checked local history run against the actual parent's
chronological source cache, recovering both reset and continuing-epoch
appends without a premise about the proposed child's history. -/
theorem historySource_of_readback {parent input scope completion after}
    (domain : HistoryReadDomain parent input)
    (original : MixedBlockValidation.PreparedSource Sha256.hash hash parent (cursor input) input.receivedAt scope)
    (readback : LocalTrees.HistorySource scope.prepared (PoolRoots.ofCompletion completion) completion.history)
    (installed : acceptPrepared scope.prepared completion = .ok after) : HistorySource scope.prepared completion after := by
  let p := scope.prepared
  have bound : p.before = parent := original.binding.1
  subst parent
  obtain ⟨selected, old, candidate, retained, choice, oldPlan, imported, made, advanced⟩ := readback
  obtain ⟨blocks, ancestry, geometry⟩ := domain
  obtain ⟨policy, prior, next, required, roles⟩ := selectWindows_sound choice
  have selectedEq : selected = sourceWindows p := by
    cases selected
    simp only [sourceWindows, Selection.mk.injEq]
    exact ⟨prior,next⟩
  subst selected
  have stored := (acceptance_installs_history installed).symm
  obtain ⟨leaves, frontier, before⟩ := retained_of_domain (scope := scope) ancestry geometry
  have retainedEq := retained_eq before oldPlan imported
  subst frontier
  refine ⟨⟨policy,required,roles⟩,stored,blocks,leaves,retained,before,?_⟩
  change (match (sourceWindows p).next with | none => _ | some _ => _) at *
  cases active : (sourceWindows p).next with
  | none =>
    rw [active] at made
    have no : candidate = none := (Except.ok.inj made).symm
    subst candidate
    exact stored.symm.trans (Except.ok.inj advanced).symm
  | some window =>
    have successor := completed_epoch_step ByteArray.empty ancestry choice oldPlan made imported advanced stored.symm installed
    rw [active] at made
    obtain ⟨leaf,rfl⟩ := candidateLeafForRoots_active made
    obtain ⟨built, root, cache, appended, rooted, exported, resultEq⟩ := nextPlan_active advanced
    let base := if window.start = p.before.height + 1 then Frontier.empty else retained
    have appendFor {originLeaves} (known : SourceFrontier hash window.epoch originLeaves base)
        (segment : if window.start = p.before.height + 1 then originLeaves = [] else
          EpochLeaves window.epoch.format (blocks.drop (window.start - 1)) originLeaves) :
        AppendSource hash p completion window base originLeaves after := by
      have sourceLeaf := candidateLeafForRoots_sound made
      have fits := geometry.nextFit scope (PoolRoots.ofCompletion completion) window originLeaves base leaf
        original active segment known sourceLeaf
      have represented := appendPlan_sound known appended
      have effects := acceptPrepared_success_completion_effects _ _ _ installed
      have windowAt : sourceWindowAt after.profile.consensus after.height = some window := by
        rw [effects.1,effects.2.1]; exact active
      rw [HistoryOf, windowAt] at successor
      obtain ⟨_,_,other,ys,found,_,otherFront,otherTree,_,otherCache⟩ := successor
      have exactCache : other = cache := Option.some.inj (found.symm.trans (stored.symm.trans resultEq))
      have cacheOfBuilt : SourceCache window.epoch window.start (p.before.height + 1) cache built := by
        obtain ⟨_,_,_,source⟩ := exportHistory_sound exported
        have oldCache : SourceCache window.epoch window.start after.height cache otherFront := by
          rw [← exactCache]; exact otherCache
        have sameFront : otherFront = built := SourceCache.frontier_unique oldCache source
        simpa only [effects.2.1,exactCache,sameFront] using otherCache
      refine ⟨leaf,sourceLeaf,candidateCapacity made,appendCapacity appended,fits.1,fits.2.1,?_⟩
      intro extended other
      have same := historyFrontierUnique represented other
      subst extended
      obtain ⟨_,_,rootEq,_⟩ := exportHistory_sound exported
      exact ⟨cache,stored.symm.trans resultEq,rootEq.symm ▸ rootPlan_sound rooted,cacheOfBuilt,fits.2.2 built represented⟩
    change (if window.start = p.before.height + 1 then
      AppendSource hash p completion window Frontier.empty [] after else
      SourceFrontier hash window.epoch leaves retained ∧ AppendSource hash p completion window retained leaves after)
    by_cases first : window.start = p.before.height + 1
    · simp only [first, ↓reduceIte]
      have empty : base = Frontier.empty := by simp [base,first]
      exact empty ▸ appendFor (empty.symm ▸ SourceFrontier.empty hash window.epoch) (by simp [first])
    · simp only [first, ↓reduceIte]
      rw [active] at roles
      have sameWindow := roles.2.2 first
      have oldTree : SourceFrontier hash window.epoch leaves retained ∧
          EpochLeaves window.epoch.format (blocks.drop (window.start - 1)) leaves := by
        rw [sameWindow] at before
        cases before with | active _ segment tree _ _ _ => exact ⟨tree,segment⟩
      have sameBase : base = retained := by simp [base,first]
      exact ⟨oldTree.1,sameBase ▸ appendFor (sameBase.symm ▸ oldTree.1) (by simpa [first] using oldTree.2)⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
