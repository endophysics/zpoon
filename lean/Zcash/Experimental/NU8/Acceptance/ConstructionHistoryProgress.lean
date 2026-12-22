module

public import Zcash.Experimental.NU8.Acceptance.HistoryProofs
public import Zcash.Experimental.NU8.Block.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.History
open Zcash.Commitments.History Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256

/-- The selected predecessor and header commitment precede any epoch reset.
The leaf is independently specified by compact-work and source metadata. -/
theorem prepare_progress {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {start : Nat} {old : Window}
    {parent : Zcash.Commitments.Historical.History} {leaf : Node} {checked : Block.Checked}
    (activation : s.profile.consensus.activations.nu8 = some start)
    (positive : 0 < start) (order : start ≤ s.height + 1)
    (window : parentWindow s start = some old) (present : s.history = some parent)
    (header : Block.HeaderMatch Model.hash
      (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block b checked)
    (events : associated b.rows rows = true)
    (capacity : cacheCapacity (s.height + 1 - start + 1) = true)
    (leafSource : SourceLeaf .v3 (fields s b rows roots) leaf) :
    prepare s b rows roots = .ok ⟨start, old, parent, leaf⟩ := by
  have combined := header.history.combine_eq
  have branches : b.view.transactions.all (Block.matchesEpoch
      (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block.epoch) = true :=
    List.all_eq_true.mpr header.branches
  have blockCheck : Block.check Model.hash
      (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block b = .ok checked := by
    cases checked
    simp_all [Block.check, Block.compareHeader, header.mode, header.parent, header.epoch,
      header.merkle, header.claimed]
  have made := makeLeaf_eq_ok_iff.mpr leafSource
  have valid : ¬(start = 0 ∨ s.height + 1 < start) := by omega
  simp [prepare, activation, valid, window, present, blockCheck, events, capacity, made,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private def codecEpoch (e : Epoch) : Epoch :=
  ⟨e.format, match e.format with
    | .v1 => 0
    | .v2 => 0xc2d6d0b4
    | .v3 => 0x77190ad9⟩

private def codecHistory (e : Epoch) (h : Zcash.Commitments.Historical.History) :
    Zcash.Commitments.Historical.History :=
  { h with branchId := (codecEpoch e).branch.toNat }

private theorem codec_width (e : Epoch) :
    Zcash.Commitments.Historical.entryBytes (codecEpoch e).branch.toNat = e.format.entryBytes := by
  cases e with
  | mk format branch => cases format <;> simp only [codecEpoch] <;> decide

/-- A declarative cache representation determines the actual-branch export. -/
theorem exportCache_complete {e : Epoch} {start height : Nat}
    {h : Zcash.Commitments.Historical.History} {f : Frontier}
    (source : CacheRepresentation e start height h f) :
    exportCache e f h.root = .ok h := by
  have old : SourceCache (codecEpoch e) start height (codecHistory e h) f :=
    ⟨rfl, codec_width e, source.nonempty, source.capacity, source.range,
      source.persistent, source.leaves, source.nodes, source.layout, source.entries⟩
  have encoded := old.exportHistory
  unfold exportHistory at encoded
  rw [show Zcash.Commitments.Historical.entryBytes (codecEpoch e).branch.toNat =
      (codecEpoch e).format.entryBytes from codec_width e] at encoded
  unfold exportCache
  repeat' first | split at encoded | contradiction
  all_goals
    simp only [bind, Except.bind, pure, Except.pure] at encoded
    split at encoded <;> simp_all [codecHistory, codecEpoch, bind, Except.bind, pure, Except.pure]
  all_goals cases h <;> simp_all [Nat.not_lt_of_ge]
  all_goals exact ⟨source.branch.symm, source.persistent.symm⟩

private theorem bag_unique {hash epoch acc peaks a b}
    (left : SourceBag hash epoch acc peaks a) (right : SourceBag hash epoch acc peaks b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons _ ih => cases right with | cons tail => exact ih tail

private theorem root_unique {hash epoch frontier a b}
    (left : SourceRoot hash epoch frontier a) (right : SourceRoot hash epoch frontier b) : a = b := by
  obtain ⟨first, rest, node, peaks, bag, rfl⟩ := left
  obtain ⟨first', rest', node', peaks', bag', rfl⟩ := right
  rw [peaks] at peaks'
  cases peaks'
  rw [bag_unique bag bag']

/-- The append and export bounds are requirements on source trees and their
cache encoding, not assertions that append, root, or construction succeeded. -/
theorem construct_progress {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {start : Nat} {old : Window}
    {parent : Zcash.Commitments.Historical.History} {leaf : Node} {checked : Block.Checked}
    {leaves : List Node} {retained : Frontier}
    (activation : s.profile.consensus.activations.nu8 = some start)
    (positive : 0 < start) (order : start ≤ s.height + 1)
    (window : parentWindow s start = some old) (present : s.history = some parent)
    (header : Block.HeaderMatch Model.hash
      (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block b checked)
    (events : associated b.rows rows = true)
    (capacity : cacheCapacity (s.height + 1 - start + 1) = true)
    (leafSource : SourceLeaf .v3 (fields s b rows roots) leaf)
    (parentCache : CacheRepresentation old.epoch old.start s.height parent retained)
    (parentTree : SourceFrontier Model.hash old.epoch leaves retained)
    (parentRoot : SourceRoot Model.hash old.epoch retained parent.root)
    (parentBag : ∃ first rest, retained.peaks = first :: rest ∧ BagFits Model.hash old.epoch first.node rest)
    (appendCapacity : cacheCapacity ((if start = s.height + 1 then Frontier.empty else retained).leafCount + 1) = true)
    (oldFits : ∀ peak ∈ (if start = s.height + 1 then Frontier.empty else retained).peaks,
      Node.Fits epoch.format peak.node)
    (appendFits : AppendFits Model.hash epoch (if start = s.height + 1 then [] else leaves) leaf)
    (childRepresentation : ∀ advanced,
      SourceFrontier Model.hash epoch ((if start = s.height + 1 then [] else leaves) ++ [leaf]) advanced →
      ∃ first rest, advanced.peaks = first :: rest ∧ BagFits Model.hash epoch first.node rest ∧
        ∀ root, ∃ out, out.root = root ∧ CacheRepresentation epoch start (s.height + 1) out advanced) :
    ∃ out, construct s b rows roots = .ok out ∧
      SourceStep s b rows roots ⟨start, old, parent, leaf⟩ leaves out := by
  let p : Prepared := ⟨start, old, parent, leaf⟩
  have prep : prepare s b rows roots = .ok p :=
    prepare_progress activation positive order window present header events capacity leafSource
  obtain ⟨first, rest, peaks, bags⟩ := parentBag
  obtain ⟨root, rootRun, rootSource⟩ := rootPlan_complete peaks bags
  have rootEq : root = parent.root := root_unique rootSource parentRoot
  have importRun := importCache_complete parentCache
  have oldRun : Plan.eval Model.hash (parentPlan s p) = .ok retained := by
    simp only [parentPlan, Plan.eval_bind, Plan.eval_ofExcept]
    simp [p, importRun, bind, Except.bind, rootRun, rootEq, Plan.eval_pure]
  have baseTree : SourceFrontier Model.hash epoch
      (if start = s.height + 1 then [] else leaves)
      (if start = s.height + 1 then Frontier.empty else retained) := by
    by_cases reset : start = s.height + 1
    · simpa [reset] using SourceFrontier.empty Model.hash epoch
    · have earlier : start ≤ s.height := by omega
      have same : old.epoch = epoch := by
        simp [parentWindow, earlier] at window
        rw [← window]
      simpa [reset, same] using parentTree
  obtain ⟨advanced, appendRun, advancedTree⟩ :=
    appendPlan_complete baseTree appendCapacity oldFits appendFits
  obtain ⟨childFirst, childRest, childPeaks, childBag, cache⟩ := childRepresentation advanced advancedTree
  obtain ⟨childRoot, childRootRun, childRootSource⟩ := rootPlan_complete childPeaks childBag
  obtain ⟨out, rootField, outCache⟩ := cache childRoot
  have exportRun : exportCache epoch advanced childRoot = .ok out := by
    rw [← rootField]
    exact exportCache_complete outCache
  have nextRun : Plan.eval Model.hash (childPlan s p retained) = .ok out := by
    simp only [childPlan, Plan.eval_bind, Plan.eval_ofExcept]
    simp [p, appendRun, bind, Except.bind, childRootRun, exportRun]
  refine ⟨out, ?_, ?_⟩
  · simp [construct, prep, oldRun, nextRun, bind, Except.bind, Except.mapError]
  · exact ⟨leafSource, retained, advanced, childRoot, importRun, parentTree, parentRoot,
      advancedTree, childRootSource, exportRun⟩

/-- Source metadata, node serialization and cache bounds for a represented
predecessor. `prescribed` compares declarative frontier, root and cache
representations, without invoking an execution or codec success. -/
structure Bounds (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) (mmr : Zcash.Commitments.Historical.History)
    (start : Nat) (old : Window) (parent : Zcash.Commitments.Historical.History)
    (leaves : List Node) (retained : Frontier) (leaf : Node) (checked : Block.Checked) : Prop where
  header : Block.HeaderMatch Model.hash
    (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block b checked
  events : associated b.rows rows = true
  capacity : cacheCapacity (s.height + 1 - start + 1) = true
  leafSource : SourceLeaf .v3 (fields s b rows roots) leaf
  parentBag : ∃ first rest, retained.peaks = first :: rest ∧ BagFits Model.hash old.epoch first.node rest
  appendCapacity : cacheCapacity ((if start = s.height + 1 then Frontier.empty else retained).leafCount + 1) = true
  oldFits : ∀ peak ∈ (if start = s.height + 1 then Frontier.empty else retained).peaks,
    Node.Fits epoch.format peak.node
  appendFits : AppendFits Model.hash epoch (if start = s.height + 1 then [] else leaves) leaf
  childRepresentation : ∀ advanced,
    SourceFrontier Model.hash epoch ((if start = s.height + 1 then [] else leaves) ++ [leaf]) advanced →
    ∃ first rest, advanced.peaks = first :: rest ∧ BagFits Model.hash epoch first.node rest ∧
      ∀ root, ∃ out, out.root = root ∧ CacheRepresentation epoch start (s.height + 1) out advanced
  prescribed : ∀ out advanced root,
    SourceFrontier Model.hash epoch ((if start = s.height + 1 then [] else leaves) ++ [leaf]) advanced →
    SourceRoot Model.hash epoch advanced root → out.root = root →
    CacheRepresentation epoch start (s.height + 1) out advanced →
    out = mmr

/-- Requirements range over interpretations of the retained parent. They do
not supply a replacement parent or assume any execution succeeds. -/
def Admissible (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) (mmr : Zcash.Commitments.Historical.History) : Prop :=
  ∀ start old parent leaves retained,
    s.profile.consensus.activations.nu8 = some start → 0 < start →
    start ≤ s.height + 1 → parentWindow s start = some old → s.history = some parent →
    CacheRepresentation old.epoch old.start s.height parent retained →
    SourceFrontier Model.hash old.epoch leaves retained →
    SourceRoot Model.hash old.epoch retained parent.root →
    ∃ leaf checked, Bounds s b rows roots mmr start old parent leaves retained leaf checked

/-- A retained interpretation, rather than a newly imported parent, supplies
the frontier and ancestry for the prescribed installed-root MMR. -/
theorem Admissible.complete_source {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {mmr : Zcash.Commitments.Historical.History}
    (admit : Admissible s b rows roots mmr) (prior : Represented s) :
    ∃ p leaves, construct s b rows roots = .ok mmr ∧
      s.profile.consensus.activations.nu8 = some p.start ∧ p.start ≤ s.height + 1 ∧
      parentWindow s p.start = some p.old ∧ s.history = some p.parent ∧
      SourceStep s b rows roots p leaves mmr := by
  obtain ⟨start, old, parent, leaves, retained, activation, positive, order, window,
    present, parentCache, parentTree, parentRoot⟩ := prior
  obtain ⟨leaf, checked, h⟩ := admit start old parent leaves retained activation positive
    order window present parentCache parentTree parentRoot
  obtain ⟨out, run, source⟩ := construct_progress activation positive order window present
    h.header h.events h.capacity h.leafSource parentCache parentTree parentRoot h.parentBag
    h.appendCapacity h.oldFits h.appendFits h.childRepresentation
  obtain ⟨_, _, advanced, root, _, _, _, childTree, childRoot, exported⟩ := source
  obtain ⟨_, _, _, _, represented⟩ := h.childRepresentation advanced childTree
  obtain ⟨candidate, candidateRoot, cache⟩ := represented root
  have encoded : exportCache epoch advanced root = .ok candidate := by
    rw [← candidateRoot]
    exact exportCache_complete cache
  have sameCache : out = candidate := Except.ok.inj (exported.symm.trans encoded)
  subst candidate
  have rootField := (exportCache_identity exported).2
  have same := h.prescribed out advanced root childTree childRoot rootField cache
  subst out
  exact ⟨_, leaves, run, activation, order, window, present,
    h.leafSource, _, advanced, root, importCache_complete parentCache, parentTree, parentRoot,
    childTree, childRoot, exported⟩

theorem Admissible.complete {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {mmr : Zcash.Commitments.Historical.History}
    (admit : Admissible s b rows roots mmr) (prior : Represented s) :
    construct s b rows roots = .ok mmr := by
  obtain ⟨_, _, run, _⟩ := admit.complete_source prior
  exact run

/-- The locally constructed history is unique for the installed roots and
original event sequence; an alternate provider cannot select another cache. -/
theorem construct_unique {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {left right : Zcash.Commitments.Historical.History}
    (first : construct s b rows roots = .ok left)
    (second : construct s b rows roots = .ok right) : left = right :=
  Except.ok.inj (first.symm.trans second)

/-- Structural result of a successful carry: activation resets precisely the
MMR sequence, while a later block extends the represented predecessor. -/
theorem sourceStep_cases {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {p : Prepared} {leaves : List Node}
    {out : Zcash.Commitments.Historical.History}
    (step : SourceStep s b rows roots p leaves out) :
    (p.start = s.height + 1 → ∃ advanced root,
      SourceFrontier Model.hash epoch [p.leaf] advanced ∧
      SourceRoot Model.hash epoch advanced root ∧ exportCache epoch advanced root = .ok out) ∧
    (p.start ≠ s.height + 1 → ∃ advanced root,
      SourceFrontier Model.hash epoch (leaves ++ [p.leaf]) advanced ∧
      SourceRoot Model.hash epoch advanced root ∧ exportCache epoch advanced root = .ok out) := by
  obtain ⟨_, retained, advanced, root, _, _, _, frontier, rooted, encoded⟩ := step
  constructor <;> intro reset
  · exact ⟨advanced, root, by simpa [reset] using frontier, rooted, encoded⟩
  · exact ⟨advanced, root, by simpa [reset] using frontier, rooted, encoded⟩

end Zcash.Experimental.NU8.Acceptance.History
