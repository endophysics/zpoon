module

public import Zcash.Experimental.NU8.Acceptance.History
public import Zcash.Commitments.History.CacheProofs
public import Zcash.Validation.Historical.HistoryProofs
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.History

open Zcash.Commitments.History
open Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256

private theorem bind_ok {ε α β : Type} (action : Except ε α) (next : α → Except ε β)
    (value : β) : (action >>= next) = .ok value ↔
      ∃ result, action = .ok result ∧ next result = .ok value := by
  cases action <;> simp [bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {action : Except ε α} {f : ε → δ} {value : α} :
    action.mapError f = .ok value ↔ action = .ok value := by
  cases action <;> simp [Except.mapError]

/-- Independent MMR leaf, frontier and root relations, with the narrow
cache codec retained explicitly. The input frontier's ancestry remains an
explicit premise: checking a cache and its root cannot authenticate a chain. -/
def SourceStep (s : State) (b : Block.Result) (rows : List ShieldedState.Events)
    (roots : PoolRoots) (p : Prepared) (leaves : List Node)
    (out : Zcash.Commitments.Historical.History) : Prop :=
  SourceLeaf .v3 (fields s b rows roots) p.leaf ∧
  ∃ retained advanced root,
    importCache p.old.epoch p.old.start s.height p.parent = .ok retained ∧
    SourceFrontier Model.hash p.old.epoch leaves retained ∧
    SourceRoot Model.hash p.old.epoch retained p.parent.root ∧
    SourceFrontier Model.hash epoch
      ((if p.start = s.height + 1 then [] else leaves) ++ [p.leaf]) advanced ∧
    SourceRoot Model.hash epoch advanced root ∧
    exportCache epoch advanced root = .ok out

/-- Successful construction exposes both plans; there is no native append
assumption and the two operations cannot be reordered around the header check. -/
theorem construct_stages {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {out : Zcash.Commitments.Historical.History}
    (run : construct s b rows roots = .ok out) :
    ∃ p retained, prepare s b rows roots = .ok p ∧
      Plan.eval Model.hash (parentPlan s p) = .ok retained ∧
      Plan.eval Model.hash (childPlan s p retained) = .ok out := by
  simp only [construct, bind_ok, mapError_ok] at run
  obtain ⟨p, hp, retained, hr, hc⟩ := run
  exact ⟨p, retained, hp, hr, hc⟩

/-- Event counts agree with the independent occurrence-count specification. -/
theorem counts_source (rows : List ShieldedState.Events) :
    countActivities activity rows = sourceCounts activity rows :=
  countActivities_eq_sourceCounts activity rows

theorem prepare_info {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {p : Prepared} (h : prepare s b rows roots = .ok p) :
    s.profile.consensus.activations.nu8 = some p.start ∧
    p.start ≤ s.height + 1 ∧
    parentWindow s p.start = some p.old ∧ s.history = some p.parent ∧
    makeLeaf .v3 (fields s b rows roots) = .ok p.leaf := by
  cases a : s.profile.consensus.activations.nu8 with
  | none => simp [prepare, a, bind, Except.bind] at h
  | some start =>
    by_cases valid : start = 0 ∨ s.height + 1 < start
    · simp [prepare, a, valid, bind, Except.bind] at h
    · cases w : parentWindow s start with
      | none => simp [prepare, a, valid, w, bind, Except.bind] at h
      | some old =>
        cases parentEq : s.history with
        | none => simp [prepare, a, valid, w, parentEq, bind, Except.bind] at h
        | some parent =>
          cases chk : Block.check Model.hash
              (Policy.selectedContext (s.deployment none) b.view.cursor b.view.header parent.root).block b with
          | error e => simp [prepare, a, valid, w, parentEq, chk, bind, Except.bind, Except.mapError] at h
          | ok checked =>
            cases assoc : associated b.rows rows with
            | false => simp [prepare, a, valid, w, parentEq, chk, assoc, bind, Except.bind, Except.mapError] at h
            | true =>
              cases cap : cacheCapacity (s.height + 1 - start + 1) with
              | false => simp [prepare, a, valid, w, parentEq, chk, assoc, cap, bind, Except.bind, Except.mapError] at h
              | true =>
                cases made : makeLeaf .v3 (fields s b rows roots) with
                | error e => simp [prepare, a, valid, w, parentEq, chk, assoc, cap, made, bind, Except.bind, Except.mapError] at h
                | ok leaf =>
                  simp [prepare, a, valid, w, parentEq, chk, assoc, cap, made,
                    bind, Except.bind, Except.mapError, pure, Except.pure] at h
                  subst p
                  simp only
                  exact ⟨trivial, by omega, w, trivial, trivial⟩

/-- Given genuine ancestry for the imported cache, the executable carry and
root plans establish the independent source frontier and root relations. -/
theorem construct_sound {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {out : Zcash.Commitments.Historical.History}
    (run : construct s b rows roots = .ok out)
    (ancestry : ∀ p retained, prepare s b rows roots = .ok p →
      Plan.eval Model.hash (parentPlan s p) = .ok retained →
      ∃ leaves, SourceFrontier Model.hash p.old.epoch leaves retained) :
    ∃ p leaves, prepare s b rows roots = .ok p ∧ SourceStep s b rows roots p leaves out := by
  obtain ⟨p, retained, prep, oldRun, childRun⟩ := construct_stages run
  obtain ⟨leaves, oldTree⟩ := ancestry p retained prep oldRun
  have oldCache : importCache p.old.epoch p.old.start s.height p.parent = .ok retained ∧
      SourceRoot Model.hash p.old.epoch retained p.parent.root := by
    simp only [parentPlan, Plan.eval_bind, Plan.eval_ofExcept, bind_ok] at oldRun
    obtain ⟨decoded, imported, root, rooted, finish⟩ := oldRun
    split at finish
    · rename_i same
      simp [Plan.eval] at finish
      subst decoded
      exact ⟨imported, same ▸ rootPlan_sound rooted⟩
    · simp [Plan.eval] at finish
  have info := prepare_info prep
  have leaf : SourceLeaf .v3 (fields s b rows roots) p.leaf :=
    (makeLeaf_eq_ok_iff.mp info.2.2.2.2)
  simp only [childPlan, Plan.eval_bind, Plan.eval_ofExcept, bind_ok] at childRun
  obtain ⟨advanced, appended, root, rooted, exported⟩ := childRun
  have tree : SourceFrontier Model.hash epoch
      ((if p.start = s.height + 1 then [] else leaves) ++ [p.leaf]) advanced := by
    by_cases reset : p.start = s.height + 1
    · simpa [reset] using appendPlan_sound (SourceFrontier.empty Model.hash epoch)
        (by simpa [reset] using appended)
    · have earlier : p.start ≤ s.height := by omega
      have same : p.old.epoch = epoch := by
        have window := info.2.2.1
        simp [parentWindow, earlier] at window
        rw [← window]
      simpa [reset] using appendPlan_sound (same ▸ oldTree) (by simpa [reset] using appended)
  exact ⟨p, leaves, prep, leaf, retained, advanced, root, oldCache.1, oldTree, oldCache.2,
    tree, rootPlan_sound rooted, exported⟩

theorem importCache_branch {e : Epoch} {start height : Nat}
    {h : Zcash.Commitments.Historical.History} {f : Frontier}
    (ok : importCache e start height h = .ok f) : h.branchId = e.branch.toNat := by
  unfold importCache at ok
  split at ok
  · contradiction
  · simpa using ‹¬h.branchId ≠ e.branch.toNat›

/-- The actual-branch cache interpretation uses the format's explicit width.
It has no historical branch-registry requirement. -/
structure CacheRepresentation (e : Epoch) (start height : Nat)
    (h : Zcash.Commitments.Historical.History) (f : Frontier) : Prop where
  branch : h.branchId = e.branch.toNat
  nonempty : 0 < h.leafCount
  capacity : cacheCapacity h.leafCount = true
  range : CacheRange start height h.leafCount
  persistent : h.nodeCount = persistentNodes h.leafCount
  leaves : f.leafCount = h.leafCount
  nodes : f.nodeCount = h.nodeCount
  layout : f.peaks.map Peak.layout = peakLayout h.leafCount
  entries : SourceCachePeaks e.format start h.peaks.toList f.peaks

/-- Proof-only codec witness: historical codecs are parametrized by their
format's exact width. It never occurs in the executable route or result. -/
private def codecWitness (e : Epoch) : Epoch :=
  ⟨e.format, match e.format with
    | .v1 => 0
    | .v2 => 0xc2d6d0b4
    | .v3 => 0x77190ad9⟩

private def witnessHistory (e : Epoch) (h : Zcash.Commitments.Historical.History) :
    Zcash.Commitments.Historical.History :=
  { h with branchId := (codecWitness e).branch.toNat }

private theorem witnessWidth (e : Epoch) :
    Zcash.Commitments.Historical.entryBytes (codecWitness e).branch.toNat = e.format.entryBytes := by
  cases e with
  | mk format branch => cases format <;> simp only [codecWitness] <;> decide

theorem importCache_representation {e : Epoch} {start height : Nat}
    {h : Zcash.Commitments.Historical.History} {f : Frontier}
    (ok : importCache e start height h = .ok f) : CacheRepresentation e start height h f := by
  have branch := importCache_branch ok
  have translated : importPeaks (codecWitness e) start height (witnessHistory e h) = .ok f := by
    unfold importPeaks
    rw [show Zcash.Commitments.Historical.entryBytes (codecWitness e).branch.toNat =
      (codecWitness e).format.entryBytes from witnessWidth e]
    simpa [importCache, witnessHistory, codecWitness, branch] using ok
  have source := importPeaks_sound translated
  exact ⟨branch, source.nonempty, source.capacity, source.range, source.persistent,
    source.leaves, source.nodes, source.layout, source.entries⟩

theorem importCache_complete {e : Epoch} {start height : Nat}
    {h : Zcash.Commitments.Historical.History} {f : Frontier}
    (source : CacheRepresentation e start height h f) :
    importCache e start height h = .ok f := by
  have old : SourceCache (codecWitness e) start height (witnessHistory e h) f :=
    ⟨rfl, witnessWidth e, source.nonempty, source.capacity, source.range,
      source.persistent, source.leaves, source.nodes, source.layout, source.entries⟩
  have decoded := old.importPeaks
  have same : importPeaks (codecWitness e) start height (witnessHistory e h) =
      importCache e start height h := by
    unfold importPeaks
    rw [show Zcash.Commitments.Historical.entryBytes (codecWitness e).branch.toNat =
      (codecWitness e).format.entryBytes from witnessWidth e]
    simp [importCache, witnessHistory, codecWitness, source.branch]
  exact same ▸ decoded

theorem exportCache_identity {e : Epoch} {f : Frontier} {root : Zcash.Types.Hash32}
    {h : Zcash.Commitments.Historical.History}
    (ok : exportCache e f root = .ok h) :
    h.branchId = e.branch.toNat ∧ h.root = root := by
  unfold exportCache at ok
  repeat' first | split at ok | contradiction
  all_goals
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩

theorem exportCache_representation {e : Epoch} {f : Frontier} {root : Zcash.Types.Hash32}
    {h : Zcash.Commitments.Historical.History}
    (ok : exportCache e f root = .ok h) :
    ∃ start height, CacheRepresentation e start height h f := by
  have translated : exportHistory (codecWitness e) f root = .ok (witnessHistory e h) := by
    unfold exportCache at ok
    unfold exportHistory
    rw [show Zcash.Commitments.Historical.entryBytes (codecWitness e).branch.toNat =
      (codecWitness e).format.entryBytes from witnessWidth e]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    repeat' first | split at ok | contradiction
    all_goals
      simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨peaks, written, rfl⟩ := ok
      simp_all [codecWitness, witnessHistory, bind, Except.bind, pure, Except.pure, Nat.not_lt]
      all_goals split <;> simp_all <;> try omega
      all_goals split <;> simp_all <;> omega
  obtain ⟨start, height, _, source⟩ := exportHistory_sound translated
  have branch := (exportCache_identity ok).1
  exact ⟨start, height, branch, source.nonempty, source.capacity, source.range,
    source.persistent, source.leaves, source.nodes, source.layout, source.entries⟩

theorem historicalCache_representation {e : Epoch} {start height : Nat}
    {h : Zcash.Commitments.Historical.History} {f : Frontier}
    (source : SourceCache e start height h f) : CacheRepresentation e start height h f :=
  ⟨source.branch, source.nonempty, source.capacity, source.range, source.persistent,
    source.leaves, source.nodes, source.layout, source.entries⟩

/-- This predicate carries the complete prior MMR interpretation, including
the selected parent window, chronology bounds and source ancestry. -/
def Represented (s : State) : Prop :=
  ∃ start old history leaves frontier,
    s.profile.consensus.activations.nu8 = some start ∧ 0 < start ∧
    start ≤ s.height + 1 ∧ parentWindow s start = some old ∧
    s.history = some history ∧ CacheRepresentation old.epoch old.start s.height history frontier ∧
    SourceFrontier Model.hash old.epoch leaves frontier ∧
    SourceRoot Model.hash old.epoch frontier history.root

theorem historical_prefix_represented {s : State} {blocks : List AcceptedOccurrence}
    {start : Nat} {old : Window}
    (activation : s.profile.consensus.activations.nu8 = some start)
    (positive : 0 < start) (before : s.height < start) (adjacent : start ≤ s.height + 1)
    (window : sourceWindowAt s.profile.consensus s.height = some old)
    (history : HistoryOf Model.hash blocks s.asState) : Represented s := by
  obtain ⟨_, _, interpreted⟩ := history
  change (match sourceWindowAt s.profile.consensus s.height with
    | none => s.history = none
    | some selected => ∃ history leaves, s.history = some history ∧
      EpochLeaves selected.epoch.format (blocks.drop (selected.start - 1)) leaves ∧
      InterpretedCache Model.hash selected s.height leaves history) at interpreted
  rw [window] at interpreted
  obtain ⟨stored, leaves, present, _, frontier, tree, root, cache⟩ := interpreted
  refine ⟨start, old, stored, leaves, frontier, activation, positive, adjacent, ?_,
    present, historicalCache_representation cache, tree, root⟩
  simp [parentWindow, Nat.not_le.mpr before, windowAt_eq_source, window]

/-- Recover the exact epoch start and current height when the frontier's
first source leaf and count are known from the chronological history. -/
theorem exportCache_representation_at {e : Epoch} {f : Frontier} {root : Zcash.Types.Hash32}
    {h : Zcash.Commitments.Historical.History} {start height : Nat}
    (ok : exportCache e f root = .ok h)
    (first : f.peaks.head?.map (fun peak => peak.node.firstHeight) = some start)
    (range : CacheRange start height f.leafCount) :
    CacheRepresentation e start height h f := by
  obtain ⟨oldStart, oldHeight, represented⟩ := exportCache_representation ok
  have old : SourceCache (codecWitness e) oldStart oldHeight (witnessHistory e h) f :=
    ⟨rfl, witnessWidth e, represented.nonempty, represented.capacity, represented.range,
      represented.persistent, represented.leaves, represented.nodes, represented.layout, represented.entries⟩
  cases head : f.peaks.head? with
  | none => simp [head] at first
  | some peak =>
    have firstEq : peak.node.firstHeight = start := by simpa [head] using first
    have oldEq := old.firstHeight head
    have starts : oldStart = start := oldEq.symm.trans firstEq
    have heights : oldHeight = height := by
      have oldRange := represented.range
      have count := represented.leaves
      unfold CacheRange at range oldRange
      omega
    simpa [starts, heights] using represented

/-- An honestly represented parent frontier supplies ancestry without
assuming an append operation. Successful construction preserves a fully
decoded actual-branch cache representation for the new source frontier. -/
theorem construct_preserves_representation
    {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {out : Zcash.Commitments.Historical.History}
    (run : construct s b rows roots = .ok out)
    (prior : ∀ p, prepare s b rows roots = .ok p →
      ∃ leaves frontier, CacheRepresentation p.old.epoch p.old.start s.height p.parent frontier ∧
        SourceFrontier Model.hash p.old.epoch leaves frontier) :
    ∃ p leaves advanced root start height,
      prepare s b rows roots = .ok p ∧
      SourceLeaf .v3 (fields s b rows roots) p.leaf ∧
      SourceFrontier Model.hash epoch
        ((if p.start = s.height + 1 then [] else leaves) ++ [p.leaf]) advanced ∧
      SourceRoot Model.hash epoch advanced root ∧ out.root = root ∧
      CacheRepresentation epoch start height out advanced := by
  have ancestry : ∀ p retained, prepare s b rows roots = .ok p →
      Plan.eval Model.hash (parentPlan s p) = .ok retained →
      ∃ leaves, SourceFrontier Model.hash p.old.epoch leaves retained := by
    intro p retained prepared parent
    obtain ⟨leaves, frontier, represented, tree⟩ := prior p prepared
    have stages : importCache p.old.epoch p.old.start s.height p.parent = .ok retained := by
      simp only [parentPlan, Plan.eval_bind, Plan.eval_ofExcept, bind_ok] at parent
      obtain ⟨decoded, imported, root, rooted, finish⟩ := parent
      split at finish
      · simp [Plan.eval] at finish
        subst decoded
        exact imported
      · simp [Plan.eval] at finish
    have equal : frontier = retained :=
      Except.ok.inj ((importCache_complete represented).symm.trans stages)
    exact ⟨leaves, equal ▸ tree⟩
  obtain ⟨p, leaves, prepared, leaf, retained, advanced, root, _, _, _, tree, rooted, exported⟩ :=
    construct_sound run ancestry
  obtain ⟨start, height, represented⟩ := exportCache_representation exported
  exact ⟨p, leaves, advanced, root, start, height, prepared, leaf, tree, rooted,
    (exportCache_identity exported).2, represented⟩

/-- A represented predecessor supplies the exact source interpretation
needed by the no-append-oracle soundness theorem. -/
theorem construct_source {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {out : Zcash.Commitments.Historical.History}
    (prior : Represented s) (run : construct s b rows roots = .ok out) :
    ∃ p leaves, prepare s b rows roots = .ok p ∧ SourceStep s b rows roots p leaves out := by
  obtain ⟨start, old, history, leaves, frontier, activation, _, _, window, present, cache, tree, _⟩ := prior
  apply construct_sound run
  intro p retained prepared parent
  have info := prepare_info prepared
  have startEq : p.start = start := Option.some.inj (info.1.symm.trans activation)
  have oldEq : p.old = old := by
    have := info.2.2.1
    rw [startEq, window] at this
    exact Option.some.inj this.symm
  have parentEq : p.parent = history := Option.some.inj (info.2.2.2.1.symm.trans present)
  rw [parentPlan, oldEq, parentEq] at parent
  have imported : importCache old.epoch old.start s.height history = .ok retained := by
    simp only [parentPlan, Plan.eval_bind, Plan.eval_ofExcept, bind_ok] at parent
    obtain ⟨decoded, decodedOk, root, rooted, finish⟩ := parent
    split at finish
    · simp [Plan.eval] at finish
      subst decoded
      exact decodedOk
    · simp [Plan.eval] at finish
  have same : frontier = retained :=
    Except.ok.inj ((importCache_complete cache).symm.trans imported)
  exact ⟨leaves, by rw [oldEq]; exact same ▸ tree⟩

/-- Inductive preservation at the exact configured NU8 start and installed
child height. No cache or append oracle appears in the hypotheses. -/
theorem construct_preserves {s next : State} {b : Block.Result}
    {rows : List ShieldedState.Events} {roots : PoolRoots}
    {out : Zcash.Commitments.Historical.History}
    (prior : Represented s) (run : construct s b rows roots = .ok out)
    (profile : next.profile = s.profile) (height : next.height = s.height + 1)
    (installed : next.history = some out) : Represented next := by
  obtain ⟨p, leaves, prepared, leaf, retained, advanced, root, imported, oldTree,
    oldRoot, tree, rooted, exported⟩ := construct_source prior run
  have info := prepare_info prepared
  have positive : 0 < p.start := by
    obtain ⟨start, _, _, _, _, activation, pos, _, _, _, _, _, _⟩ := prior
    have same : p.start = start := Option.some.inj (info.1.symm.trans activation)
    omega
  have parentCache := importCache_representation imported
  have leafHeight : p.leaf.firstHeight = s.height + 1 := by
    have h := congrArg Node.firstHeight leaf.fields
    simpa [Zcash.Commitments.History.sourceLeafFields, fields] using h
  have newFirst : advanced.peaks.head?.map (fun peak => peak.node.firstHeight) = some p.start := by
    rw [tree.firstHeight]
    by_cases reset : p.start = s.height + 1
    · simp [reset, leafHeight]
    · have earlier : p.start ≤ s.height := by omega
      have oldEq : p.old = ⟨epoch, p.start⟩ := by
        have h := info.2.2.1
        simp [parentWindow, earlier] at h
        exact h.symm
      have oldCache : SourceCache (codecWitness p.old.epoch) p.old.start s.height
          (witnessHistory p.old.epoch p.parent) retained :=
        ⟨rfl, witnessWidth p.old.epoch, parentCache.nonempty, parentCache.capacity,
          parentCache.range, parentCache.persistent, parentCache.leaves, parentCache.nodes,
          parentCache.layout, parentCache.entries⟩
      obtain ⟨peak, rest, bag, peaks, _, _⟩ := oldRoot
      have head : retained.peaks.head? = some peak := by simp [peaks]
      have oldHeight := oldCache.firstHeight head
      have sourceFirst := oldTree.firstHeight
      rw [head] at sourceFirst
      simp only [Option.map_some] at sourceFirst
      have nonempty : leaves ≠ [] := by
        intro empty
        simp [empty] at sourceFirst
      cases leaves with
      | nil => contradiction
      | cons first tail =>
        simpa [reset, oldEq, oldHeight] using sourceFirst.symm
  have newRange : CacheRange p.start (s.height + 1) advanced.leafCount := by
    have newCount := tree.leafCount
    have oldCount := oldTree.leafCount
    have cacheCount := parentCache.leaves
    have oldRange := parentCache.range
    unfold CacheRange at oldRange ⊢
    by_cases reset : p.start = s.height + 1
    · simp [reset] at newCount
      omega
    · have earlier : p.start ≤ s.height := by omega
      have oldEq : p.old = ⟨epoch, p.start⟩ := by
        have h := info.2.2.1
        simp [parentWindow, earlier] at h
        exact h.symm
      simp [reset, oldEq] at newCount oldRange
      omega
  have cache := exportCache_representation_at exported newFirst newRange
  refine ⟨p.start, ⟨epoch, p.start⟩, out, _, advanced, ?_, positive, ?_, ?_,
    installed, ?_, tree, ?_⟩
  · simpa [profile] using info.1
  · omega
  · simp [parentWindow, height, info.2.1]
  · simpa [height] using cache
  · simpa [(exportCache_identity exported).2] using rooted

/-- Staged success is always the locally checked result, even if a transport
returns associated but incorrect hash replies. -/
theorem constructStaged_refines
    {exchange : HashCall → Zcash.Primitives.Blake2b256.Batch.Request →
      Id (Except Zcash.Validation.Historical.HistoryStaged.Error
        (List Zcash.Primitives.Blake2b256.Batch.Reply))}
    {job : Nat} {s : State} {b : Block.Result} {rows : List ShieldedState.Events}
    {roots : PoolRoots} {out : Zcash.Commitments.Historical.History}
    (run : constructStaged exchange job s b rows roots = .ok out) :
    construct s b rows roots = .ok out := by
  simp only [constructStaged, bind_ok, mapError_ok] at run
  obtain ⟨p, prepared, retained, old, reported, child, built, localRun, compared⟩ := run
  by_cases same : built = reported
  · simp [compare, same] at compared
    subst out
    simpa [same] using localRun
  · simp [compare, same] at compared

/-- The append phase progresses for any independently interpreted frontier
when the real capacity and per-node representation bounds hold. -/
theorem append_progress {leaves : List Node} {before : Frontier} {leaf : Node}
    (source : SourceFrontier Model.hash epoch leaves before)
    (capacity : cacheCapacity (before.leafCount + 1) = true)
    (oldFits : ∀ peak ∈ before.peaks, Node.Fits epoch.format peak.node)
    (fits : AppendFits Model.hash epoch leaves leaf) :
    ∃ after, Plan.eval Model.hash (appendPlan epoch before leaf) = .ok after ∧
      SourceFrontier Model.hash epoch (leaves ++ [leaf]) after :=
  appendPlan_complete source capacity oldFits fits

theorem compare_disagreement {built reported : Zcash.Commitments.Historical.History}
    (different : built ≠ reported) :
    compare built reported = .error (.provider "history comparison disagreement") := by
  simp [compare, different]

theorem compare_agreement (built : Zcash.Commitments.Historical.History) :
    compare built built = .ok built := by
  simp [compare]

end Zcash.Experimental.NU8.Acceptance.History
