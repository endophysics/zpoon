module

public import Zcash.Validation.Historical.HistoryChainProofs
import all Zcash.Commitments.History.NodeSpec

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Commitments.History
open Zcash.Types (Hash32 maxBlockBytes)
open Zcash.Encoding.Fields (maxCompactSize64)
open Zcash.Primitives.Blake2b256 (Interpretation)

/-- The non-additive fields retain the leaf bounds. The additive pool counts
are instead bounded by the number of represented occurrences times the block
byte limit. In particular, joins need not assume any existing node fits. -/
private def PoolCountsWithin (format : Format) (budget : Nat) (orchard ironwood : Option PoolSummary) : Prop :=
  match format, orchard, ironwood with
  | .v1, none, none => True
  | .v2, some orchard, none => orchard.txCount ≤ budget
  | .v3, some orchard, some ironwood => orchard.txCount ≤ budget ∧ ironwood.txCount ≤ budget
  | _, _, _ => False

private def NodeWithin (format : Format) (budget : Nat) (node : Node) : Prop :=
  node.firstTime < 2 ^ 32 ∧ node.lastTime < 2 ^ 32 ∧
  node.firstBits < 2 ^ 32 ∧ node.lastBits < 2 ^ 32 ∧ node.work < 2 ^ 256 ∧
  node.firstHeight ≤ maxCompactSize64 ∧ node.lastHeight ≤ maxCompactSize64 ∧
  node.sapling.txCount ≤ budget ∧ PoolCountsWithin format budget node.orchard node.ironwood

private theorem NodeWithin.fits {format budget node} (within : NodeWithin format budget node)
    (bounded : budget ≤ maxCompactSize64) : Node.Fits format node := by
  obtain ⟨ft, lt, fb, lb, work, fh, lh, sapling, pools⟩ := within
  refine ⟨ft, lt, fb, lb, work, fh, lh, Nat.le_trans sapling bounded, ?_⟩
  cases format <;> cases o : node.orchard <;> cases i : node.ironwood <;>
    simp only [o, i, PoolCountsWithin, Format.poolsFit, PoolSummary.Fits] at pools ⊢ <;> omega

private theorem countWithin {format height block roots node}
    (shape : block.transactions.length ≤ maxBlockBytes)
    (leaf : SourceLeaf format (sourceLeafFields format height block roots) node) :
    NodeWithin format maxBlockBytes node := by
  obtain ⟨ft, lt, fb, lb, work, fh, lh, _, _⟩ := leaf.fits
  have count (test : Transaction → Bool) : block.transactions.countP test ≤ maxBlockBytes :=
    Nat.le_trans (List.countP_le_length (p := test) (l := block.transactions)) shape
  refine ⟨ft, lt, fb, lb, work, fh, lh, ?_, ?_⟩
  · rw [leaf.fields]
    exact count (fun tx => (projectedActivity tx).sapling)
  · rw [leaf.fields]
    cases format
    · exact True.intro
    · exact count (fun tx => (projectedActivity tx).orchard)
    · exact ⟨count (fun tx => (projectedActivity tx).orchard), count (fun tx => (projectedActivity tx).ironwood)⟩

private theorem NodeWithin.parentFields {format a b left right}
    (older : NodeWithin format a left) (newer : NodeWithin format b right)
    (digest : Hash32) : NodeWithin format (a + b) (sourceParent left right digest) := by
  obtain ⟨ft, _, fb, _, _, fh, _, sp, pools⟩ := older
  obtain ⟨_, lt, _, lb, _, _, lh, sp', pools'⟩ := newer
  refine ⟨ft, lt, fb, lb, Nat.mod_lt _ (Nat.two_pow_pos _), fh, lh,
    Nat.add_le_add sp sp', ?_⟩
  cases format <;> cases lo : left.orchard <;> cases li : left.ironwood <;>
    simp only [lo, li, PoolCountsWithin] at pools <;> try contradiction
  all_goals
    cases ro : right.orchard <;> cases ri : right.ironwood <;>
      simp only [ro, ri, PoolCountsWithin] at pools' <;> try contradiction
    simp only [sourceParent, sourcePoolParent, lo, li, ro, ri,
      parentPool?, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some,
      PoolCountsWithin] <;> omega

private theorem NodeWithin.parent {hash : Interpretation} {epoch : Epoch} {a b left right}
    (older : NodeWithin epoch.format a left) (newer : NodeWithin epoch.format b right) :
    NodeWithin epoch.format (a + b) (parentValue hash epoch left right) :=
  older.parentFields newer _

private theorem EpochLeaves.countsWithin {format blocks leaves}
    (source : EpochLeaves format blocks leaves)
    (limits : ∀ occurrence ∈ blocks, occurrence.block.transactions.length ≤ maxBlockBytes) :
    ∀ leaf ∈ leaves, NodeWithin format maxBlockBytes leaf := by
  induction source with
  | nil => simp
  | cons leaf _ ih =>
    intro n member
    rcases List.mem_cons.mp member with rfl | rest
    · exact countWithin (limits _ (List.mem_cons_self ..)) leaf
    · exact ih (fun o mem => limits o (List.mem_cons_of_mem _ mem)) n rest

private theorem perfectWithin {hash : Interpretation} {epoch level leaves node}
    (perfect : Perfect hash epoch level leaves node)
    (limits : ∀ leaf ∈ leaves, NodeWithin epoch.format maxBlockBytes leaf) :
    NodeWithin epoch.format (leaves.length * maxBlockBytes) node := by
  induction perfect with
  | leaf => simpa only [List.length_singleton, Nat.one_mul] using limits _ (List.mem_cons_self ..)
  | join _ _ ih ih' =>
    simpa only [List.length_append, Nat.add_mul] using
      (ih (fun leaf mem => limits leaf (List.mem_append_left _ mem))).parent
        (hash := hash) (ih' (fun leaf mem => limits leaf (List.mem_append_right _ mem)))

private def peakWeight (peaks : List Peak) : Nat := (peaks.map (·.layout.leaves)).sum

private theorem peakWeight_cons (peak : Peak) (rest : List Peak) :
    peakWeight (peak :: rest) = peak.layout.leaves + peakWeight rest := rfl

private theorem peakWeight_ge {peak : Peak} {peaks : List Peak} (member : peak ∈ peaks) :
    peak.layout.leaves ≤ peakWeight peaks := by
  induction peaks with
  | nil => simp at member
  | cons first rest ih =>
    rw [peakWeight_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have h := ih later
      omega

private theorem SourcePeaks.countsWithin {hash : Interpretation} {epoch lower leaves count peaks}
    (source : SourcePeaks hash epoch lower leaves count peaks)
    (limits : ∀ leaf ∈ leaves, NodeWithin epoch.format maxBlockBytes leaf) :
    peakWeight peaks = leaves.length ∧
    ∀ p ∈ peaks, NodeWithin epoch.format (p.layout.leaves * maxBlockBytes) p.node := by
  induction source with
  | nil => simp [peakWeight]
  | cons _ tree _ ih =>
    obtain ⟨weight, nodes⟩ := ih (fun leaf mem => limits leaf (List.mem_append_left _ mem))
    refine ⟨by simp [peakWeight_cons, PeakLayout.leaves, weight, tree.length, Nat.add_comm], ?_⟩
    intro p member
    rcases List.mem_cons.mp member with rfl | rest
    · simpa only [tree.length, PeakLayout.leaves] using
        perfectWithin tree (fun leaf mem => limits leaf (List.mem_append_right _ mem))
    · exact nodes p rest

private theorem SourceFrontier.countsWithin {hash : Interpretation} {epoch leaves frontier}
    (source : SourceFrontier hash epoch leaves frontier)
    (limits : ∀ leaf ∈ leaves, NodeWithin epoch.format maxBlockBytes leaf) :
    peakWeight frontier.peaks = leaves.length ∧
    ∀ p ∈ frontier.peaks, NodeWithin epoch.format (p.layout.leaves * maxBlockBytes) p.node := by
  obtain ⟨weight, nodes⟩ := SourcePeaks.countsWithin source.peaks limits
  exact ⟨by simpa only [peakWeight, List.map_reverse, List.sum_reverse] using weight,
    fun p mem => nodes p (List.mem_reverse.mpr mem)⟩

private theorem bagWithin {hash : Interpretation} {epoch : Epoch} {rest : List Peak} {acc : Node} {budget}
    (older : NodeWithin epoch.format budget acc)
    (later : ∀ p ∈ rest, NodeWithin epoch.format (p.layout.leaves * maxBlockBytes) p.node)
    (fits : budget + peakWeight rest * maxBlockBytes ≤ maxCompactSize64) :
    BagFits hash epoch acc rest := by
  induction rest generalizing budget acc with
  | nil => exact .nil (older.fits (by omega))
  | cons next rest ih =>
    have here := later next (List.mem_cons_self ..)
    rw [peakWeight_cons, Nat.add_mul, ← Nat.add_assoc] at fits
    exact .cons (older.fits (by omega)) (here.fits (by omega))
      (ih (older.parent here) (fun p mem => later p (List.mem_cons_of_mem _ mem)) fits)

private theorem frontierBag {hash : Interpretation} {epoch leaves frontier}
    (tree : SourceFrontier hash epoch leaves frontier)
    (limits : ∀ leaf ∈ leaves, NodeWithin epoch.format maxBlockBytes leaf)
    (size : leaves.length ≤ 2 ^ 32) :
    ∀ first rest, frontier.peaks = first :: rest → BagFits hash epoch first.node rest := by
  obtain ⟨weight, nodes⟩ := SourceFrontier.countsWithin tree limits
  intro first rest eq
  rw [eq, peakWeight_cons] at weight
  rw [eq] at nodes
  refine bagWithin (nodes first (List.mem_cons_self ..))
    (fun p mem => nodes p (List.mem_cons_of_mem _ mem)) ?_
  rw [← Nat.add_mul, weight]
  unfold maxBlockBytes maxCompactSize64
  omega

/-- The retained cache's persistent postorder indices are 32-bit. A single
additional leaf still leaves the total occurrence count at most `2^32`,
which is enough for pool-count serialization, even if the new cache itself
would exceed its independent persistent-node limit. -/
theorem historyCacheLeafBound {hash : Interpretation} {window : Window} {height leaves history}
    (retained : InterpretedCache hash window height leaves history) : leaves.length < 2 ^ 32 := by
  obtain ⟨frontier, tree, _, cache⟩ := retained
  rw [← tree.leafCount, cache.leaves]
  have cap := cache.capacity
  simp only [cacheCapacity, decide_eq_true_eq] at cap
  have count := persistentNodes_ge_leaves history.leafCount
  omega

/-- Left-associated bagging of every retained peak is representable, using
only the accepted blocks' size limit and the physical cache index bound. -/
theorem EpochLeaves.retainedBagFits {hash : Interpretation} {epoch : Epoch} {blocks leaves frontier}
    (segment : EpochLeaves epoch.format blocks leaves)
    (limits : ∀ occurrence ∈ blocks, occurrence.block.transactions.length ≤ maxBlockBytes)
    (size : leaves.length ≤ 2 ^ 32) (tree : SourceFrontier hash epoch leaves frontier) :
    ∀ first rest, frontier.peaks = first :: rest → BagFits hash epoch first.node rest :=
  frontierBag tree (EpochLeaves.countsWithin segment limits) size

/-- The full append geometry, not just the executable carry. Arbitrary
perfect suffixes and all temporary bagging nodes obey the same additive bound. -/
theorem EpochLeaves.nextFits {hash : Interpretation} {epoch : Epoch} {blocks leaves frontier height block roots leaf}
    (segment : EpochLeaves epoch.format blocks leaves)
    (limits : ∀ occurrence ∈ blocks, occurrence.block.transactions.length ≤ maxBlockBytes)
    (size : leaves.length < 2 ^ 32)
    (base : SourceFrontier hash epoch leaves frontier)
    (candidate : SourceLeaf epoch.format (sourceLeafFields epoch.format height block roots) leaf)
    (candidateLimit : block.transactions.length ≤ maxBlockBytes) :
    (∀ peak ∈ frontier.peaks, Node.Fits epoch.format peak.node) ∧
      AppendFits hash epoch leaves leaf ∧
      ∀ advanced, SourceFrontier hash epoch (leaves ++ [leaf]) advanced →
        ∀ first rest, advanced.peaks = first :: rest → BagFits hash epoch first.node rest := by
  have old := EpochLeaves.countsWithin segment limits
  have grown : ∀ n ∈ leaves ++ [leaf], NodeWithin epoch.format maxBlockBytes n := by
    intro n mem
    rcases List.mem_append.mp mem with prior | final
    · exact old n prior
    · exact (List.mem_singleton.mp final).symm ▸ countWithin candidateLimit candidate
  have lengthBound : (leaves ++ [leaf]).length ≤ 2 ^ 32 := by
    simp only [List.length_append, List.length_singleton]
    omega
  obtain ⟨sum, within⟩ := SourceFrontier.countsWithin base old
  refine ⟨?_, ?_, fun advanced steps => frontierBag steps grown lengthBound⟩
  · intro peak mem
    have bound := peakWeight_ge mem
    rw [sum] at bound
    apply (within peak mem).fits
    unfold maxBlockBytes maxCompactSize64
    omega
  · intro earlier suffix level node exactSuffix perfect
    have bound : suffix.length ≤ (leaves ++ [leaf]).length := by
      rw [← exactSuffix, List.length_append]
      omega
    refine (perfectWithin perfect (fun n mem => grown n (exactSuffix ▸ List.mem_append_right _ mem))).fits ?_
    unfold maxBlockBytes maxCompactSize64
    omega

end Zcash.Validation.Historical.CheckedHistory
