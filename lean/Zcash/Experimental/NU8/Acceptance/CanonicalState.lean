module

public import Zcash.Experimental.NU8.Acceptance.Progress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance

open Zcash.Primitives Zcash.Validation.Historical ShieldedState AuthorizationProgress

namespace TreeCanonical
open Zcash.Pools.Orchard.NoteTree

theorem tip_unique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {left right : Tip α h} {leaves leaves' : List α}
    (a : left.Represents merge unfilled leaves) (b : right.Represents merge unfilled leaves')
    (equal : leaves = leaves') : left = right := by
  induction a generalizing leaves' with
  | leaf value =>
    cases b with
    | leaf value' =>
      cases equal
      rfl
  | @left h child leaves rep ih =>
    cases b with
    | left other =>
      exact congrArg Tip.left (ih other equal)
    | @right h child' earlier later size other =>
      have l := rep.length
      have bound := child.position_lt
      have r := other.length
      have sizes := congrArg List.length equal
      simp only [List.length_append, size] at sizes
      omega
  | @right h child earlier later size rep ih =>
    cases b with
    | @left h child' leaves' other =>
      have l := rep.length
      have r := other.length
      have bound := child'.position_lt
      have sizes := congrArg List.length equal
      simp only [List.length_append, size] at sizes
      omega
    | @right h child' earlier' later' size' other =>
      have pref := congrArg (List.take (capacity h)) equal
      rw [List.take_left' size, List.take_left' size'] at pref
      have suff := congrArg (List.drop (capacity h)) equal
      rw [List.drop_left' size, List.drop_left' size'] at suff
      cases pref
      have children := ih other suff
      cases children
      rfl

theorem frontier_unique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {left right : Frontier α h} {leaves : List α}
    (a : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled left leaves)
    (b : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled right leaves) :
    left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some tip =>
      have empty : leaves = [] := a
      subst leaves
      have size := Tip.Represents.length b
      simp at size
  | some tip =>
    cases right with
    | none =>
      have empty : leaves = [] := b
      subst leaves
      have size := Tip.Represents.length a
      simp at size
    | some tip' =>
      exact congrArg some (tip_unique a b rfl)

/-- Any two represented extensions of the same retained frontier and the
same new leaves have the same frontier and mathematical root, even if the
historical leaf witnesses differ. No hash injectivity is assumed. -/
theorem extension_unique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {parent first second : Frontier α h} {old old' added : List α}
    (parentA : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled parent old)
    (parentB : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled parent old')
    (firstRep : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled first (old ++ added))
    (secondRep : Zcash.Pools.Orchard.NoteTree.Represents merge unfilled second (old' ++ added)) :
    first = second ∧ interval merge unfilled h (old ++ added) =
      interval merge unfilled h (old' ++ added) := by
  have bound : parent.count + added.length ≤ capacity h := by
    have length := firstRep.length
    have capacity := first.count_le
    rw [List.length_append, parentA.length] at length
    omega
  obtain ⟨next, append, _⟩ :=
    (appendMany_exists_iff (fun l : Fin h => merge l.val) (fun _ => ()) parent added).mpr bound
  have left := (appendMany_represents (fun _ => ()) parentA append).1
  have right := (appendMany_represents (fun _ => ()) parentB append).1
  have sameA := frontier_unique firstRep left
  have sameB := frontier_unique secondRep right
  have same := sameA.trans sameB.symm
  let empty := Plan.eval (fun l : Fin h => merge l.val)
    (EmptyRoots.build () unfilled h (Nat.le_refl h))
  have correct : empty.Correct merge unfilled :=
    EmptyRoots.build_correct merge () unfilled h (Nat.le_refl h)
  have rootA := Zcash.Pools.Orchard.NoteTree.Represents.eval_root left () empty correct
  have rootB := Zcash.Pools.Orchard.NoteTree.Represents.eval_root right () empty correct
  exact ⟨same, rootA.symm.trans rootB⟩

theorem sapling_extension_unique {pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen}
    {old old' added : List Zcash.Pools.Sapling.NoteTree.Node} {parent first second : TreeState}
    (parentA : SaplingTreeValidation.TreeRepresents pedersen old parent)
    (parentB : SaplingTreeValidation.TreeRepresents pedersen old' parent)
    (postA : SaplingTreeValidation.TreeRepresents pedersen (old ++ added) first)
    (postB : SaplingTreeValidation.TreeRepresents pedersen (old' ++ added) second) :
    first = second := by
  obtain ⟨parentFront, parentFormat, _, parentA, _⟩ := parentA
  obtain ⟨parentFront', parentFormat', _, parentB, _⟩ := parentB
  have sameParent := Except.ok.inj
    ((Zcash.Pools.Sapling.NoteTree.Codec.decode_iff.mpr parentFormat).symm.trans
      (Zcash.Pools.Sapling.NoteTree.Codec.decode_iff.mpr parentFormat'))
  subst parentFront'
  obtain ⟨front, format, count, rep, root⟩ := postA
  obtain ⟨front', format', count', rep', root'⟩ := postB
  obtain ⟨sameFront, sameRoot⟩ := extension_unique parentA parentB rep rep'
  have sameBytes : first.frontier = second.frontier := by
    rw [← Zcash.Pools.Sapling.NoteTree.Codec.encode_of_format format,
      ← Zcash.Pools.Sapling.NoteTree.Codec.encode_of_format format', sameFront]
  have sameCount : first.leafCount = second.leafCount := by
    rw [count, count', List.length_append, List.length_append,
      parentA.length, parentB.length]
  have roots : first.root = second.root := by
    rw [root, root', Zcash.Pools.Sapling.NoteTree.referenceRoot,
      Zcash.Pools.Sapling.NoteTree.referenceRoot, sameRoot]
  cases first
  cases second
  simp_all

theorem modern_extension_unique {sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla}
    {old old' added : List Zcash.Pools.Orchard.NoteTree.Node} {parent first second : TreeState}
    (parentA : NoteTreeValidation.TreeRepresents sinsemilla old parent)
    (parentB : NoteTreeValidation.TreeRepresents sinsemilla old' parent)
    (postA : NoteTreeValidation.TreeRepresents sinsemilla (old ++ added) first)
    (postB : NoteTreeValidation.TreeRepresents sinsemilla (old' ++ added) second) :
    first = second := by
  obtain ⟨parentFront, parentFormat, _, parentA, _⟩ := parentA
  obtain ⟨parentFront', parentFormat', _, parentB, _⟩ := parentB
  have sameParent := Except.ok.inj
    ((Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr parentFormat).symm.trans
      (Zcash.Pools.Orchard.NoteTree.Codec.decode_iff.mpr parentFormat'))
  subst parentFront'
  obtain ⟨front, format, count, rep, root⟩ := postA
  obtain ⟨front', format', count', rep', root'⟩ := postB
  obtain ⟨sameFront, sameRoot⟩ := extension_unique parentA parentB rep rep'
  have sameBytes : first.frontier = second.frontier := by
    rw [← Zcash.Pools.Orchard.NoteTree.Codec.encode_of_format format,
      ← Zcash.Pools.Orchard.NoteTree.Codec.encode_of_format format', sameFront]
  have sameCount : first.leafCount = second.leafCount := by
    rw [count, count', List.length_append, List.length_append,
      parentA.length, parentB.length]
  have roots : first.root = second.root := by rw [root, root', sameRoot]
  cases first
  cases second
  simp_all

private theorem map_injective {f : α → β} (inj : Function.Injective f)
    {left right : List α} (equal : left.map f = right.map f) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a rest ih =>
    cases right with
    | nil => simp at equal
    | cons b tail =>
      simp only [List.map_cons, List.cons.injEq] at equal
      rw [inj equal.1, ih equal.2]

/-- Every declarative pool postcondition for the same original occurrences
and retained parent selects the same complete serialized trees. -/
theorem post_unique {m : Meaning} {s : State} {p : Policy.Prepared}
    {leaves leaves' : Leaves} {inputs inputs' : Trees.Inputs} {trees trees' : Triple TreeState}
    (parent : Represents m s leaves) (parent' : Represents m s leaves')
    (source : TreeLeafSource p inputs) (source' : TreeLeafSource p inputs')
    (post : TreePost m leaves inputs trees) (post' : TreePost m leaves' inputs' trees') :
    trees = trees' := by
  have saplingInj : Function.Injective Zcash.Pools.Sapling.Statement.encodeBase := by
    intro a b equal
    have := congrArg Zcash.Pools.Sapling.Statement.decodeBase equal
    simpa using this
  have modernInj : Function.Injective Zcash.Pools.Orchard.Statement.encodeBase := by
    intro a b equal
    have := congrArg Zcash.Pools.Orchard.Statement.decodeBase equal
    simpa using this
  have saplingLeaves := map_injective saplingInj (source.1.trans source'.1.symm)
  have orchardLeaves := map_injective modernInj (source.2.1.trans source'.2.1.symm)
  have ironwoodLeaves := map_injective modernInj (source.2.2.trans source'.2.2.symm)
  have sapling := sapling_extension_unique parent.sapling parent'.sapling post.1
    (saplingLeaves ▸ post'.1)
  have orchard := modern_extension_unique parent.orchard parent'.orchard post.2.1
    (orchardLeaves ▸ post'.2.1)
  have ironwood := modern_extension_unique parent.ironwood parent'.ironwood post.2.2
    (ironwoodLeaves ▸ post'.2.2)
  cases trees
  cases trees'
  simp_all

end TreeCanonical

namespace History
open Zcash.Commitments.History Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256

/-- Source metadata and explicit cache, node and append bounds. Unlike
`Bounds`, this interface does not ask the caller to predict the exported
history or to prove agreement of every possible output with that prediction. -/
structure CanonicalBounds (s : State) (b : Block.Result) (rows : List Events)
    (roots : PoolRoots) (start : Nat) (old : Window)
    (parent : Zcash.Commitments.Historical.History) (leaves : List Node)
    (retained : Frontier) (leaf : Node) (checked : Block.Checked) : Prop where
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
  childRepresentation :
    match Plan.eval Model.hash
        (appendPlan epoch (if start = s.height + 1 then Frontier.empty else retained) leaf) with
    | .error _ => True
    | .ok advanced =>
      ∃ first rest root out, advanced.peaks = first :: rest ∧
        BagFits Model.hash epoch first.node rest ∧ SourceRoot Model.hash epoch advanced root ∧
        out.root = root ∧ CacheRepresentation epoch start (s.height + 1) out advanced

/-- Each represented interpretation of the actual predecessor supplies only
source and resource facts; the resulting cache is selected constructively. -/
def CanonicalRequirements (s : State) (b : Block.Result) (rows : List Events)
    (roots : PoolRoots) : Prop :=
  ∀ start old parent leaves retained,
    s.profile.consensus.activations.nu8 = some start → 0 < start →
    start ≤ s.height + 1 → parentWindow s start = some old → s.history = some parent →
    CacheRepresentation old.epoch old.start s.height parent retained →
    SourceFrontier Model.hash old.epoch leaves retained →
    SourceRoot Model.hash old.epoch retained parent.root →
    ∃ leaf checked, CanonicalBounds s b rows roots start old parent leaves retained leaf checked

private theorem perfect_unique {hash epoch level leaves leaves' node node'}
    (a : Perfect hash epoch level leaves node) (b : Perfect hash epoch level leaves' node')
    (equal : leaves = leaves') : node = node' := by
  induction a generalizing leaves' node' with
  | leaf =>
    cases b with
    | leaf =>
      cases equal
      rfl
  | @join level older left newer right leftRep rightRep ihLeft ihRight =>
    cases b with
    | @join _ older' left' newer' right' leftRep' rightRep' =>
      have size := leftRep.length
      have size' := leftRep'.length
      have pref := congrArg (List.take (2 ^ level)) equal
      rw [List.take_left' size, List.take_left' size'] at pref
      have suff := congrArg (List.drop (2 ^ level)) equal
      rw [List.drop_left' size, List.drop_left' size'] at suff
      rw [ihLeft leftRep' pref, ihRight rightRep' suff]

private theorem sourcePeaks_unique {hash epoch lower leaves leaves' count count' peaks peaks'}
    (a : SourcePeaks hash epoch lower leaves count peaks)
    (b : SourcePeaks hash epoch lower leaves' count' peaks')
    (equal : leaves = leaves')
    (layouts : peaks.map Peak.layout = peaks'.map Peak.layout) :
    count = count' ∧ peaks = peaks' := by
  induction a generalizing leaves' count' peaks' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons => simp at layouts
  | @cons lower level newer node older count peaks bound tree tail ih =>
    cases b with
    | nil => simp at layouts
    | @cons _ level' newer' node' older' count' peaks' bound' tree' tail' =>
      simp only [List.map_cons, List.cons.injEq] at layouts
      have levelEq : level = level' := congrArg PeakLayout.level layouts.1
      subst level'
      have newerSize := tree.length
      have newerSize' := tree'.length
      have total := congrArg List.length equal
      simp only [List.length_append, newerSize, newerSize'] at total
      have olderSize : older.length = older'.length := by omega
      have pref := congrArg (List.take older.length) equal
      rw [List.take_left' rfl, List.take_left' olderSize.symm] at pref
      have suff := congrArg (List.drop older.length) equal
      rw [List.drop_left' rfl, List.drop_left' olderSize.symm] at suff
      obtain ⟨countEq, peaksEq⟩ := ih tail' pref layouts.2
      have nodeEq := perfect_unique tree tree' suff
      subst older'
      subst count'
      subst node'
      subst peaks'
      exact ⟨rfl, rfl⟩

private theorem frontier_unique {hash epoch leaves frontier frontier'}
    (a : SourceFrontier hash epoch leaves frontier)
    (b : SourceFrontier hash epoch leaves frontier') :
    frontier = frontier' := by
  have count : frontier.leafCount = frontier'.leafCount := a.leafCount.trans b.leafCount.symm
  have layouts : frontier.peaks.map Peak.layout = frontier'.peaks.map Peak.layout := by
    rw [a.geometry.1, b.geometry.1, count]
  have layoutsRev : frontier.peaks.reverse.map Peak.layout = frontier'.peaks.reverse.map Peak.layout := by
    simpa [List.map_reverse] using congrArg List.reverse layouts
  obtain ⟨nodes, peaks⟩ := sourcePeaks_unique a.peaks b.peaks rfl layoutsRev
  have peaksEq : frontier.peaks = frontier'.peaks := by
    simpa using congrArg List.reverse peaks
  cases frontier
  cases frontier'
  simp_all

private theorem canonicalBag_unique {hash epoch acc peaks a b}
    (left : SourceBag hash epoch acc peaks a) (right : SourceBag hash epoch acc peaks b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons _ ih => cases right with | cons tail => exact ih tail

private theorem canonicalRoot_unique {hash epoch frontier a b}
    (left : SourceRoot hash epoch frontier a) (right : SourceRoot hash epoch frontier b) : a = b := by
  obtain ⟨first, rest, node, peaks, bag, rfl⟩ := left
  obtain ⟨first', rest', node', peaks', bag', rfl⟩ := right
  rw [peaks] at peaks'
  cases peaks'
  rw [canonicalBag_unique bag bag']

/-- Construct the cache from a represented predecessor and measurable
bounds, without an externally prescribed output or output-agreement premise. -/
theorem CanonicalRequirements.construct {s : State} {b : Block.Result} {rows : List Events}
    {roots : PoolRoots} (requirements : CanonicalRequirements s b rows roots)
    (prior : Represented s) :
    ∃ mmr p leaves, construct s b rows roots = .ok mmr ∧
      s.profile.consensus.activations.nu8 = some p.start ∧ p.start ≤ s.height + 1 ∧
      parentWindow s p.start = some p.old ∧ s.history = some p.parent ∧
      SourceStep s b rows roots p leaves mmr := by
  obtain ⟨start, old, parent, leaves, retained, activation, positive, order, window,
    present, parentCache, parentTree, parentRoot⟩ := prior
  obtain ⟨leaf, checked, h⟩ := requirements start old parent leaves retained activation positive
    order window present parentCache parentTree parentRoot
  let p : Prepared := ⟨start, old, parent, leaf⟩
  have prep : prepare s b rows roots = .ok p :=
    prepare_progress activation positive order window present h.header h.events h.capacity h.leafSource
  obtain ⟨first, rest, peaks, bags⟩ := h.parentBag
  obtain ⟨root, rootRun, rootSource⟩ := rootPlan_complete peaks bags
  have rootEq : root = parent.root := canonicalRoot_unique rootSource parentRoot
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
    appendPlan_complete baseTree h.appendCapacity h.oldFits h.appendFits
  have child := h.childRepresentation
  rw [appendRun] at child
  obtain ⟨childFirst, childRest, witnessRoot, out, childPeaks, childBag,
    witnessSource, rootField, outCache⟩ := child
  obtain ⟨childRoot, childRootRun, childRootSource⟩ := rootPlan_complete childPeaks childBag
  have sameRoot : childRoot = witnessRoot := canonicalRoot_unique childRootSource witnessSource
  rw [← sameRoot] at rootField
  have exportRun : exportCache epoch advanced childRoot = .ok out := by
    rw [← rootField]
    exact exportCache_complete outCache
  have nextRun : Plan.eval Model.hash (childPlan s p retained) = .ok out := by
    simp only [childPlan, Plan.eval_bind, Plan.eval_ofExcept]
    simp [p, appendRun, bind, Except.bind, childRootRun, exportRun]
  have run : History.construct s b rows roots = .ok out := by
    simp [History.construct, prep, oldRun, nextRun, bind, Except.bind, Except.mapError]
  exact ⟨out, p, leaves, run, activation, order, window, present,
    h.leafSource, retained, advanced, childRoot, importRun, parentTree, parentRoot,
    advancedTree, childRootSource, exportRun⟩

/-- Derive the existing declarative cache interface from one canonical
cache witness. Arbitrary declarative frontiers and roots are shown equal to
the computed frontier and root, rather than required to equal an output
chosen by the caller. -/
theorem CanonicalBounds.to_bounds {s : State} {b : Block.Result} {rows : List Events}
    {roots : PoolRoots} {start : Nat} {old : Window}
    {parent : Zcash.Commitments.Historical.History} {leaves : List Node} {retained : Frontier}
    {leaf : Node} {checked : Block.Checked} {mmr : Zcash.Commitments.Historical.History}
    (h : CanonicalBounds s b rows roots start old parent leaves retained leaf checked)
    (activation : s.profile.consensus.activations.nu8 = some start)
    (positive : 0 < start) (order : start ≤ s.height + 1)
    (window : parentWindow s start = some old) (present : s.history = some parent)
    (parentCache : CacheRepresentation old.epoch old.start s.height parent retained)
    (parentTree : SourceFrontier Model.hash old.epoch leaves retained)
    (parentRoot : SourceRoot Model.hash old.epoch retained parent.root)
    (run : History.construct s b rows roots = .ok mmr) :
    Bounds s b rows roots mmr start old parent leaves retained leaf checked := by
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
  obtain ⟨canonical, appended, canonicalTree⟩ :=
    appendPlan_complete baseTree h.appendCapacity h.oldFits h.appendFits
  have child := h.childRepresentation
  rw [appended] at child
  obtain ⟨first, rest, root, cache, peaks, bag, rooted, rootField, cacheRep⟩ := child
  have representation : ∀ advanced,
      SourceFrontier Model.hash epoch ((if start = s.height + 1 then [] else leaves) ++ [leaf]) advanced →
      ∃ first rest, advanced.peaks = first :: rest ∧ BagFits Model.hash epoch first.node rest ∧
        ∀ root, ∃ out, out.root = root ∧ CacheRepresentation epoch start (s.height + 1) out advanced := by
    intro advanced tree
    have same := frontier_unique tree canonicalTree
    subst advanced
    refine ⟨first, rest, peaks, bag, fun newRoot => ⟨{cache with root := newRoot}, rfl, ?_⟩⟩
    exact ⟨cacheRep.branch, cacheRep.nonempty, cacheRep.capacity, cacheRep.range,
      cacheRep.persistent, cacheRep.leaves, cacheRep.nodes, cacheRep.layout, cacheRep.entries⟩
  refine ⟨h.header, h.events, h.capacity, h.leafSource, h.parentBag, h.appendCapacity,
    h.oldFits, h.appendFits, representation, ?_⟩
  intro out advanced outRoot tree outRooted outRootField outCache
  obtain ⟨candidate, candidateRun, step⟩ :=
    construct_progress activation positive order window present h.header h.events h.capacity h.leafSource
      parentCache parentTree parentRoot h.parentBag h.appendCapacity h.oldFits h.appendFits representation
  obtain ⟨_, _, candidateFrontier, candidateRoot, _, _, _, candidateTree, candidateRooted,
    candidateExport⟩ := step
  have sameFrontier := frontier_unique tree candidateTree
  subst candidateFrontier
  have sameRoot := canonicalRoot_unique outRooted candidateRooted
  subst candidateRoot
  have outExport : exportCache epoch advanced outRoot = .ok out := by
    rw [← outRootField]
    exact exportCache_complete outCache
  have sameOutput : out = candidate := Except.ok.inj (outExport.symm.trans candidateExport)
  have sameCandidate : candidate = mmr := Except.ok.inj (candidateRun.symm.trans run)
  exact sameOutput.trans sameCandidate

/-- The selected cache, its source representation and the entire old
`Admissible` contract follow from the bounded canonical-source requirements. -/
theorem CanonicalRequirements.admissible {s : State} {b : Block.Result} {rows : List Events}
    {roots : PoolRoots} (requirements : CanonicalRequirements s b rows roots)
    (prior : Represented s) : ∃ mmr, Admissible s b rows roots mmr := by
  obtain ⟨mmr, _, _, run, _⟩ := requirements.construct prior
  refine ⟨mmr, ?_⟩
  intro start old parent leaves retained activation positive order window present parentCache parentTree parentRoot
  obtain ⟨leaf, checked, h⟩ := requirements start old parent leaves retained activation positive
    order window present parentCache parentTree parentRoot
  exact ⟨leaf, checked, h.to_bounds activation positive order window present parentCache parentTree parentRoot run⟩

end History

/-- Canonically construct pool trees and the installed history from source
admission, retained representations and explicit capacity/serialization
bounds. No proposed trees or MMR, successful validator, or agreement with
all related outputs is an input. Tree job bounds are per primitive channel. -/
theorem canonical_construction {m : Meaning} {q : Scope} {x : Prescription}
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64)
    (historySource : ∀ leaves inputs trees, Represents m q.before leaves →
      TreeLeafSource (x.view q) inputs → TreePost m leaves inputs trees →
      History.CanonicalRequirements q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools)) :
    ∃ (inputs : Trees.Inputs) (trees : Triple TreeState)
      (mmr : Zcash.Commitments.Historical.History) (leaves : Leaves)
      (historyPrepared : History.Prepared) (historyLeaves : List Zcash.Commitments.History.Node),
      let e : ShieldedState.Prepared := ⟨x.block, (x.view q).request, x.proposal,
        x.proposal.rows.map events, x.fresh, inputs⟩
      effects q.before (x.view q) = .ok e ∧
      Trees.construct m.pedersen m.sinsemilla inputs = .ok trees ∧
      Trees.run (m := Id) (SaplingTreeStaged.idealExchange m.pedersen)
        (NoteTreeStaged.idealExchange m.sinsemilla) sc mc inputs = .ok trees ∧
      Represents m q.before leaves ∧ TreeLeafSource (x.view q) inputs ∧
      TreePost m leaves inputs trees ∧
      History.construct q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools) = .ok mmr ∧
      q.before.profile.consensus.activations.nu8 = some historyPrepared.start ∧
      historyPrepared.start ≤ q.before.height + 1 ∧
      History.parentWindow q.before historyPrepared.start = some historyPrepared.old ∧
      q.before.history = some historyPrepared.parent ∧
      History.SourceStep q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools) historyPrepared historyLeaves mmr := by
  obtain ⟨inputs, effect, _⟩ := effects_progress effectsSource
  obtain ⟨e, trees, leaves, effect', pureOk, staged, represented, source, post⟩ :=
    effects_tree_progress effectsSource prior initialS initialM sc mc jobS jobM
  have same := effects_unique effect' effect
  subst e
  obtain ⟨_, representedState⟩ := prior
  obtain ⟨mmr, historyPrepared, historyLeaves, history, activation, order, window, parent, step⟩ :=
    (historySource leaves inputs trees represented source post).construct representedState.mmr
  exact ⟨inputs, trees, mmr, leaves, historyPrepared, historyLeaves, effect, pureOk, staged,
    represented, source, post, history, activation, order, window, parent, step⟩


/-- A single canonical represented extension suffices for the pool portion
of the lower-level construction interface. The old universal tree agreement
is proved, not assumed. -/
theorem ConstructibleState.of_tree_source {m q x}
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (treeSource : ∃ leaves inputs, Represents m q.before leaves ∧
      TreeLeafSource (x.view q) inputs ∧ TreePost m leaves inputs x.trees)
    (historySource : History.Admissible q.before x.block (x.proposal.rows.map events)
      (roots (x.after q.before).pools) x.mmr) :
    ConstructibleState m q x := by
  obtain ⟨leaves, inputs, parent, source, post⟩ := treeSource
  exact ⟨effectsSource, fun _ _ _ parent' source' post' =>
    TreeCanonical.post_unique parent' parent source' source post' post, historySource⟩

/-- Pool representation and the prescribed-tree proof are constructed from
the retained state and resource bounds, rather than supplied as a universal
post-state agreement. -/
theorem canonical_tree_source {m : Meaning} {q : Scope} {x : Prescription}
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64) :
    ∃ trees leaves inputs, Represents m q.before leaves ∧
      TreeLeafSource (x.view q) inputs ∧ TreePost m leaves inputs trees ∧
      ∀ leaves' inputs' trees', Represents m q.before leaves' →
        TreeLeafSource (x.view q) inputs' → TreePost m leaves' inputs' trees' → trees' = trees := by
  obtain ⟨e, trees, leaves, _, _, _, parent, source, post⟩ :=
    effects_tree_progress effectsSource prior initialS initialM sc mc jobS jobM
  exact ⟨trees, leaves, e.inputs, parent, source, post,
    fun _ _ _ parent' source' post' => TreeCanonical.post_unique parent' parent source' source post' post⟩

/-- One retained-parent representation, one ordered pool extension and the
bounded history source for its installed roots. This is a source witness, not
an all-output agreement or a successful validation premise. -/
def CanonicalStateWitness (m : Meaning) (q : Scope) (x : Prescription) : Prop :=
  ∃ leaves inputs trees, Represents m q.before leaves ∧
    TreeLeafSource (x.view q) inputs ∧ TreePost m leaves inputs trees ∧
    History.CanonicalRequirements q.before x.block (x.proposal.rows.map events)
      (roots (({x with trees := trees}).after q.before).pools)

/-- A single canonical source witness determines both the tree and cache
prescriptions and constructs the unmodified lower-level state interface. -/
theorem constructible_from_witness {m : Meaning} {q : Scope} {x : Prescription}
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (witness : CanonicalStateWitness m q x) :
    ∃ y : Prescription, y = {x with trees := y.trees, mmr := y.mmr} ∧
      ConstructibleState m q y ∧
      ∃ leaves inputs, Represents m q.before leaves ∧ TreeLeafSource (y.view q) inputs ∧
        TreePost m leaves inputs y.trees ∧
        HistorySource q.before y.block (y.proposal.rows.map events) (y.after q.before) y.mmr := by
  obtain ⟨leaves, inputs, trees, parent, source, post, requirements⟩ := witness
  obtain ⟨mmr, history⟩ := requirements.admissible parent.mmr
  let y : Prescription := {x with trees := trees, mmr := mmr}
  have constructed : ConstructibleState m q y :=
    ConstructibleState.of_tree_source effectsSource ⟨leaves, inputs, parent, source, post⟩ history
  obtain ⟨p, historyLeaves, _, activation, order, window, present, step⟩ :=
    history.complete_source parent.mmr
  exact ⟨y, rfl, constructed, leaves, inputs, parent, source, post,
    p, historyLeaves, activation, order, window, present, step⟩

/-- Derive the original `ConstructibleState` contract, including its
prescribed trees and cache, from canonical source representations and bounds.
The chosen prescription changes only the trees and MMR. -/
theorem constructible_from_source {m : Meaning} {q : Scope} {x : Prescription}
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64)
    (historySource : ∀ leaves inputs trees, Represents m q.before leaves →
      TreeLeafSource (x.view q) inputs → TreePost m leaves inputs trees →
      History.CanonicalRequirements q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools)) :
    ∃ y : Prescription, y = {x with trees := y.trees, mmr := y.mmr} ∧
      ConstructibleState m q y ∧
      ∃ leaves inputs, Represents m q.before leaves ∧ TreeLeafSource (y.view q) inputs ∧
        TreePost m leaves inputs y.trees ∧
        HistorySource q.before y.block (y.proposal.rows.map events) (y.after q.before) y.mmr := by
  obtain ⟨trees, leaves, inputs, parent, source, post, _⟩ :=
    canonical_tree_source effectsSource prior initialS initialM sc mc jobS jobM
  exact constructible_from_witness effectsSource
    ⟨leaves, inputs, trees, parent, source, post, historySource leaves inputs trees parent source post⟩

/-- Lift one canonical state source witness into the existing complete
admission interface without supplying a prescribed state. -/
theorem admitted_from_witness {m : Meaning} {q : Scope} {x : Prescription} {plan build r}
    (source : PreparedSource m q x)
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (obligations : Obligations m q x plan build r)
    (witness : CanonicalStateWitness m q x) :
    ∃ y : Prescription, y = {x with trees := y.trees, mmr := y.mmr} ∧
      Admitted m q y plan build r ∧
      ∃ leaves inputs, Represents m q.before leaves ∧ TreeLeafSource (y.view q) inputs ∧
        TreePost m leaves inputs y.trees ∧
        HistorySource q.before y.block (y.proposal.rows.map events) (y.after q.before) y.mmr := by
  obtain ⟨y, same, construction, representation⟩ :=
    constructible_from_witness effectsSource witness
  have sourceY : PreparedSource m q y := by
    rw [same]
    exact ⟨⟨source.domain, source.framing, source.commitment, source.header, source.unchanged⟩,
      source.digests, source.resolution, source.coinbase, source.paid⟩
  have obligationsY : Obligations m q y plan build r := by
    rw [same]
    exact ⟨obligations.schedule, obligations.modern, obligations.resources, obligations.historical,
      obligations.shielded, obligations.addresses, obligations.actionAddresses, obligations.truth,
      obligations.verdicts, obligations.recoveryOwner, obligations.recovery⟩
  exact ⟨y, same, ⟨sourceY, construction, obligationsY⟩, representation⟩

/-- Progress from a single canonical state witness. Ideal availability is
constructed separately and does not imply native or operating-system liveness. -/
theorem witness_progress {m : Meaning} {q : Scope} {x : Prescription} {plan build r}
    (source : PreparedSource m q x)
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (obligations : Obligations m q x plan build r)
    (witness : CanonicalStateWitness m q x)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    ∃ (y : Prescription) (b : Backend Id),
      y = {x with trees := y.trees, mmr := y.mmr} ∧ Admitted m q y plan build r ∧
      b.build = build ∧ Realizes m q y plan r b ∧ Faithful m q b ∧ ScopedProgress m q y b r := by
  obtain ⟨y, same, admitted, _⟩ := admitted_from_witness source effectsSource obligations witness
  have eligibleY : Header.Eligible q y.block := by rw [same]; exact eligible
  obtain ⟨b, buildEq, available, faithful, progress⟩ :=
    admitted_progress admitted prior initialS initialM eligibleY
  exact ⟨y, b, same, admitted, buildEq, available, faithful, progress⟩

/-- Construct the existing complete admission witness from independently
prepared source, primitive obligations and canonical state bounds. -/
theorem admitted_from_source {m : Meaning} {q : Scope} {x : Prescription} {plan build r}
    (source : PreparedSource m q x)
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (obligations : Obligations m q x plan build r)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (sc : SaplingTreeStaged.Context) (mc : NoteTreeStaged.Context)
    (jobS : sc.job < 2 ^ 64) (jobM : mc.job < 2 ^ 64)
    (historySource : ∀ leaves inputs trees, Represents m q.before leaves →
      TreeLeafSource (x.view q) inputs → TreePost m leaves inputs trees →
      History.CanonicalRequirements q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools)) :
    ∃ y : Prescription, y = {x with trees := y.trees, mmr := y.mmr} ∧
      Admitted m q y plan build r ∧
      ∃ leaves inputs, Represents m q.before leaves ∧ TreeLeafSource (y.view q) inputs ∧
        TreePost m leaves inputs y.trees ∧
        HistorySource q.before y.block (y.proposal.rows.map events) (y.after q.before) y.mmr := by
  obtain ⟨trees, leaves, inputs, parent, treeSource, post, _⟩ :=
    canonical_tree_source effectsSource prior initialS initialM sc mc jobS jobM
  exact admitted_from_witness source effectsSource obligations
    ⟨leaves, inputs, trees, parent, treeSource, post, historySource leaves inputs trees parent treeSource post⟩

/-- The source-selected pool trees and MMR fix an exact prescription. The
existing ideal provider construction supplies availability separately from
the source and primitive obligations. -/
theorem canonical_progress {m q x plan build r}
    (source : PreparedSource m q x)
    (effectsSource : EffectsAdmission q.before (x.view q) x.fresh)
    (obligations : Obligations m q x plan build r)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block)
    (historySource : ∀ leaves inputs trees, Represents m q.before leaves →
      TreeLeafSource (x.view q) inputs → TreePost m leaves inputs trees →
      History.CanonicalRequirements q.before x.block (x.proposal.rows.map events)
        (roots (({x with trees := trees}).after q.before).pools)) :
    ∃ (y : Prescription) (b : Backend Id),
      y = {x with trees := y.trees, mmr := y.mmr} ∧ b.build = build ∧
      Realizes m q y plan r b ∧ Faithful m q b ∧ ScopedProgress m q y b r := by
  obtain ⟨c, _, _, _⟩ := source.complete
  have job : q.input.job < 2 ^ 64 := source.domain.2.2.2.2.2.2.2.2.1
  obtain ⟨y, same, admitted, _⟩ :=
    admitted_from_source source effectsSource obligations prior initialS initialM
      (saplingContext q q.input.job c) (actionContext q q.input.job c) job job historySource
  have eligibleY : Header.Eligible q y.block := by
    rw [same]
    exact eligible
  obtain ⟨b, buildEq, available, faithful, progress⟩ :=
    admitted_progress admitted prior initialS initialM eligibleY
  exact ⟨y, b, same, buildEq, available, faithful, progress⟩

/-- Distinct realizing backends and distinct admission derivations agree on
the complete child when their pure authorization inputs coincide. This uses
the pure route, not equality of the two staged backend implementations. -/
theorem ScopedProgress.source_unique {m q x y b b' r}
    (build : b.build = b'.build) (left : ScopedProgress m q x b r)
    (right : ScopedProgress m q y b' r)
    (block : x.block = y.block) : x.after q.before = y.after q.before := by
  obtain ⟨a, ha, _, ea⟩ := left
  obtain ⟨c, hc, _, ec⟩ := right
  rw [← build, ← block, ha] at hc
  cases hc
  exact ea.symm.trans ec

/-- Original-byte preparation determines the complete prepared source view,
independently of the chosen source derivation. -/
theorem PreparedSource.view_unique {m q x y}
    (left : PreparedSource m q x) (right : PreparedSource m q y) :
    x.view q = y.view q := by
  obtain ⟨a, ha, _, da⟩ := left.complete
  obtain ⟨b, hb, _, db⟩ := right.complete
  rw [ha] at hb
  cases hb
  exact da.prepared.symm.trans db.prepared

/-- Original-byte preparation fixes the block independently of the chosen
admission derivation. -/
theorem PreparedSource.block_unique {m q x y}
    (left : PreparedSource m q x) (right : PreparedSource m q y) :
    x.block = y.block := by
  obtain ⟨a, ha, _, da⟩ := left.complete
  obtain ⟨b, hb, _, db⟩ := right.complete
  rw [ha] at hb
  cases hb
  have views := da.prepared.symm.trans db.prepared
  exact congrArg (fun p : Policy.Prepared => p.block) views

/-- Two independently realizing backends, and even two different admission
proofs and prescriptions, determine the same complete child for the same
source, primitive meanings, build and response bundle. Availability and
truth of each backend remain independent premises. -/
theorem Admitted.source_unique {m q x y plan plan' r}
    {b b' : Backend Id}
    (left : Admitted m q x plan b.build r)
    (right : Admitted m q y plan' b'.build r)
    (build : b.build = b'.build)
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block)
    (available : Realizes m q x plan r b)
    (available' : Realizes m q y plan' r b') :
    x.after q.before = y.after q.before := by
  have block := left.toPreparedSource.block_unique right.toPreparedSource
  have eligible' : Header.Eligible q y.block := block ▸ eligible
  exact ScopedProgress.source_unique build
    (scoped_complete left prior initialS initialM eligible available)
    (scoped_complete right prior initialS initialM eligible' available') block

/-- The prescribed complete child is independent of the admission proof,
plan, build, response bundle, and realizing backend. The left obligations
are rebound to the uniquely determined prepared view, not to the right
backend or its responses. Provider existence is the existing ideal-model
construction and does not assert native availability. -/
theorem Admitted.prescription_unique {m q x y plan plan' build build' r r'}
    (left : Admitted m q x plan build r)
    (right : Admitted m q y plan' build' r')
    (prior : Fidelity m q.before)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible q x.block) :
    x.after q.before = y.after q.before := by
  have views := left.toPreparedSource.view_unique right.toPreparedSource
  have block := left.toPreparedSource.block_unique right.toPreparedSource
  have eligible' : Header.Eligible q y.block := block ▸ eligible
  have transported : Obligations m q y plan build r := by
    refine ⟨?_, ?_, ?_, ?_, left.obligations.shielded, left.obligations.addresses, left.obligations.actionAddresses,
      left.obligations.truth, left.obligations.verdicts, ?_, ?_⟩
    · rw [← views]; exact left.obligations.schedule
    · rw [← views]; exact left.obligations.modern
    · rw [← views]; exact left.obligations.resources
    · rw [← views]; exact left.obligations.historical
    · rw [← views]; exact left.obligations.recoveryOwner
    · rw [← views]; exact left.obligations.recovery
  have rebound : Admitted m q y plan build r :=
    ⟨right.toPreparedSource, right.construction, transported⟩
  obtain ⟨b, bEq, _, _, first⟩ := admitted_progress left prior initialS initialM eligible
  obtain ⟨b', bEq', _, _, second⟩ := admitted_progress rebound prior initialS initialM eligible'
  exact ScopedProgress.source_unique (bEq.trans bEq'.symm) first second block

end Zcash.Experimental.NU8.Acceptance
