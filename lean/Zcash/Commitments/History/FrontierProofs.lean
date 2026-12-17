module
import all Zcash.Commitments.History.NodeSpec

public import Zcash.Commitments.History.FrontierExec
public import Zcash.Commitments.History.NodeProofs

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

variable {hash : Interpretation}

private theorem width_pos (level : Nat) : 0 < 2 ^ level := Nat.two_pow_pos level

@[simp] theorem Perfect.length (h : Perfect hash epoch level leaves node) : leaves.length = 2 ^ level := by
  induction h with
  | leaf => rfl
  | join _ _ ih₁ ih₂ => simp [List.length_append, ih₁, ih₂, Nat.pow_succ, Nat.mul_two]

theorem Perfect.firstHeight (h : Perfect hash epoch level leaves node) :
    leaves.head?.map Node.firstHeight = some node.firstHeight := by
  induction h with
  | leaf => rfl
  | join _ _ older _ =>
    simp only [List.head?_append, Option.map_or, older, Option.some_or, parentValue, sourceParent]

@[simp] theorem perfectNodes_zero : perfectNodes 0 = 1 := rfl

theorem perfectNodes_succ (level : Nat) :
    perfectNodes (level + 1) = perfectNodes level + perfectNodes level + 1 := by
  have := width_pos level
  simp only [perfectNodes, Nat.pow_succ, Nat.mul_two]
  omega

private theorem Increasing.weaken (h : Increasing high levels) (le : low ≤ high) : Increasing low levels := by
  cases h with
  | nil => exact .nil
  | cons first rest => exact .cons (Nat.le_trans le first) rest

@[simp] private theorem levelWeight_nil : levelWeight [] = 0 := rfl
@[simp] private theorem levelWeight_cons (level : Nat) (rest : List Nat) :
    levelWeight (level :: rest) = 2 ^ level + levelWeight rest := rfl

private theorem levelWeight_length_le (levels : List Nat) : levels.length ≤ levelWeight levels := by
  induction levels with
  | nil => exact Nat.le_refl 0
  | cons level rest ih =>
    have := width_pos level
    simp only [List.length_cons, levelWeight_cons]
    omega

private theorem Increasing.dvd_weight (h : Increasing lower levels) : 2 ^ lower ∣ levelWeight levels := by
  induction h with
  | nil => exact Nat.dvd_zero _
  | @cons lower level rest bound _ ih =>
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 bound)
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ih)

/-- Strictly ordered powers of two give a unique decomposition, without any
machine-word restriction. A smaller least occupied level is separated by the
residue modulo its next power of two. -/
theorem Increasing.unique (h : Increasing low xs) (other : Increasing low ys)
    (eq : levelWeight xs = levelWeight ys) : xs = ys := by
  induction h generalizing ys with
  | nil =>
    cases other with
    | nil => rfl
    | @cons _ level rest _ _ =>
      have := width_pos level
      simp only [levelWeight_nil, levelWeight_cons] at eq
      omega
  | @cons _ lx xs _ tail ih =>
    cases other with
    | nil =>
      have := width_pos lx
      simp only [levelWeight_nil, levelWeight_cons] at eq
      omega
    | @cons _ ly ys _ rest =>
      have noSmaller {a b : Nat} {as bs : List Nat}
          (ha : Increasing (a + 1) as) (hb : Increasing (b + 1) bs)
          (e : levelWeight (a :: as) = levelWeight (b :: bs)) : ¬ a < b := by
        intro lt
        have hd := ((Increasing.cons (by omega) hb : Increasing (a + 1) (b :: bs))).dvd_weight
        have d := Nat.mod_eq_zero_of_dvd ha.dvd_weight
        have p : 0 < 2 ^ a := width_pos a
        have q : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have modEq := congrArg (· % (2 ^ (a + 1))) e
        rw [Nat.mod_eq_zero_of_dvd hd, levelWeight_cons, Nat.add_mod, d,
          Nat.mod_eq_of_lt q, Nat.add_zero, Nat.mod_eq_of_lt q] at modEq
        omega
      have equal : lx = ly := by
        have := noSmaller tail rest eq
        have := noSmaller rest tail eq.symm
        omega
      subst ly
      simp only [levelWeight_cons] at eq
      exact congrArg (lx :: ·) (ih rest (Nat.add_left_cancel eq))

private theorem occupiedLevelsFrom_order (base n : Nat) : Increasing base (occupiedLevelsFrom base n) := by
  rw [occupiedLevelsFrom]
  split
  · exact .nil
  · split
    · exact .cons (Nat.le_refl _) (occupiedLevelsFrom_order (base + 1) (n / 2))
    · exact (occupiedLevelsFrom_order (base + 1) (n / 2)).weaken (by omega)
termination_by n

theorem occupiedLevelsFrom_weight (base n : Nat) : levelWeight (occupiedLevelsFrom base n) = 2 ^ base * n := by
  rw [occupiedLevelsFrom]
  split
  · simp_all
  · have ih := occupiedLevelsFrom_weight (base + 1) (n / 2)
    split
    · rename_i odd
      have hn : 2 * (n / 2) + 1 = n := by omega
      rw [levelWeight_cons, ih, Nat.pow_succ, Nat.mul_assoc]
      calc
        2 ^ base + 2 ^ base * (2 * (n / 2)) = 2 ^ base * (2 * (n / 2) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ = 2 ^ base * n := congrArg (2 ^ base * ·) hn
    · rename_i even
      have hn : 2 * (n / 2) = n := by omega
      rw [ih, Nat.pow_succ, Nat.mul_assoc, hn]
termination_by n

private theorem occupiedLevelsFrom_length_le (base n k : Nat) (bound : n < 2 ^ k) :
    (occupiedLevelsFrom base n).length ≤ k := by
  induction k generalizing base n with
  | zero =>
    have : n = 0 := by simpa using bound
    simp [this, occupiedLevelsFrom]
  | succ k ih =>
    rw [occupiedLevelsFrom]
    split
    · simp
    · have half : n / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using bound)
      have h := ih (base + 1) (n / 2) half
      split
      · exact Nat.succ_le_succ h
      · exact Nat.le_trans h (Nat.le_succ k)

private theorem occupiedLevelsFrom_length (base n : Nat) :
    (occupiedLevelsFrom base n).length = occupiedCount n := by
  by_cases zero : n = 0
  · simp [zero, occupiedLevelsFrom, occupiedCount]
  · rw [occupiedLevelsFrom, occupiedCount]
    simp only [zero, ↓reduceIte]
    have ih := occupiedLevelsFrom_length (base + 1) (n / 2)
    split
    · rename_i odd
      simp [odd, ih, Nat.add_comm]
    · rename_i even
      have rem : n % 2 = 0 := by omega
      simp [rem, ih]
termination_by n

theorem persistentNodes_eq (leaves : Nat) :
    persistentNodes leaves = 2 * leaves - (occupiedLevels leaves).length := by
  simp [persistentNodes, occupiedLevels, occupiedLevelsFrom_length]

theorem persistentNodes_ge_leaves (leaves : Nat) : leaves ≤ persistentNodes leaves := by
  have h := levelWeight_length_le (occupiedLevels leaves)
  have w : levelWeight (occupiedLevels leaves) = leaves := by
    simpa [occupiedLevels] using occupiedLevelsFrom_weight 0 leaves
  rw [persistentNodes_eq]
  omega

private theorem SourcePeaks.weaken (h : SourcePeaks hash epoch high leaves count peaks) (le : low ≤ high) :
    SourcePeaks hash epoch low leaves count peaks := by
  cases h with
  | nil => exact .nil
  | cons first perfect rest => exact .cons (Nat.le_trans le first) perfect rest

private theorem SourcePeaks.layout (h : SourcePeaks hash epoch lower leaves count peaks) :
    let levels := peaks.map (fun peak => peak.layout.level)
    Increasing lower levels ∧ levelWeight levels = leaves.length ∧
      count = 2 * leaves.length - levels.length ∧
      peaks.map Peak.layout = layoutNewest leaves.length count levels := by
  induction h with
  | nil => exact ⟨.nil, rfl, rfl, rfl⟩
  | @cons lower level newer node older count peaks bound tree _ ih =>
    rcases ih with ⟨ord, weight, nodes, layout⟩
    have len := tree.length
    have pos := width_pos level
    have few := levelWeight_length_le (peaks.map (fun peak => peak.layout.level))
    change Increasing lower (level :: _) ∧ _
    refine ⟨.cons bound ord, ?_, ?_, ?_⟩
    · simp [levelWeight_cons, weight, len, Nat.add_comm]
    · simp only [List.map_cons, List.length_cons, List.length_append, len, perfectNodes]
      omega
    · simp [layoutNewest, len, layout]

/-- Exact peak ordinals, sizes, and postorder positions, together with the
persistent node count `2 * leafCount - popcount(leafCount)`. -/
theorem SourceFrontier.geometry (h : SourceFrontier hash epoch leaves frontier) :
    frontier.peaks.map Peak.layout = peakLayout frontier.leafCount ∧
      frontier.nodeCount = persistentNodes frontier.leafCount := by
  rcases h.peaks.layout with ⟨order, weight, count, layout⟩
  have levels := order.unique (occupiedLevelsFrom_order 0 frontier.leafCount) (by
    rw [weight, occupiedLevelsFrom_weight, ← h.leafCount]
    simp)
  change _ = occupiedLevels frontier.leafCount at levels
  rw [levels, ← h.leafCount] at count layout
  have forward := congrArg List.reverse layout
  rw [List.map_reverse, List.reverse_reverse, count] at forward
  exact ⟨forward, (persistentNodes_eq _).symm ▸ count⟩

private theorem layoutNewest_levels (a b : Nat) (levels : List Nat) :
    (layoutNewest a b levels).map PeakLayout.level = levels := by
  induction levels generalizing a b with
  | nil => rfl
  | cons l rest ih => simp [layoutNewest, ih]

theorem peakLayout_levels (leaves : Nat) :
    (peakLayout leaves).map PeakLayout.level = (occupiedLevels leaves).reverse := by
  simp [peakLayout, layoutNewest_levels]

@[simp] theorem peakLayout_length (leaves : Nat) :
    (peakLayout leaves).length = (occupiedLevels leaves).length := by
  simpa using congrArg List.length (peakLayout_levels leaves)

/-- In chronological order the levels strictly descend, and their powers of two
sum to the represented leaf count. -/
theorem peakLayout_decomposition (leaves : Nat) :
    let levels := ((peakLayout leaves).map PeakLayout.level).reverse
    Increasing 0 levels ∧ levelWeight levels = leaves := by
  simp only [peakLayout_levels, List.reverse_reverse]
  exact ⟨occupiedLevelsFrom_order 0 leaves, by
    simpa [occupiedLevels] using occupiedLevelsFrom_weight 0 leaves⟩

/-- In chronological order, every peak starts at the end of its predecessor;
its position is the end of its own persistent postorder interval minus one. -/
inductive ExactLayout : Nat → Nat → List PeakLayout → Nat → Nat → Prop where
  | nil : ExactLayout start base [] start base
  | cons : ExactLayout (start + 2 ^ level) (base + perfectNodes level) rest endLeaf endNode →
      ExactLayout start base (⟨start, level, base + perfectNodes level - 1⟩ :: rest) endLeaf endNode

theorem ExactLayout.first_start (layout : ExactLayout start base (first :: rest) leaves nodes) :
    first.start = start := by
  cases layout
  rfl

theorem ExactLayout.last_end (layout : ExactLayout start base peaks leaves nodes)
    (last : peaks.getLast? = some peak) : peak.start + peak.leaves = leaves := by
  induction layout with
  | nil => simp at last
  | @cons start level base rest leaves nodes _ ih =>
    cases rest with
    | nil =>
      simp at last
      subst peak
      rename_i empty
      cases empty
      rfl
    | cons next older =>
      exact ih (by simpa using last)

private theorem ExactLayout.snoc (layout : ExactLayout start base peaks leaves nodes) (level : Nat) :
    ExactLayout start base (peaks ++ [⟨leaves, level, nodes + perfectNodes level - 1⟩])
      (leaves + 2 ^ level) (nodes + perfectNodes level) := by
  induction layout with
  | nil => exact .cons .nil
  | cons _ ih => exact .cons ih

private theorem layoutNewest_exact (levels : List Nat) :
    let leaves := levelWeight levels
    let nodes := 2 * leaves - levels.length
    ExactLayout 0 0 (layoutNewest leaves nodes levels).reverse leaves nodes := by
  induction levels with
  | nil => exact .nil
  | cons level rest ih =>
    have few := levelWeight_length_le rest
    have pos := width_pos level
    let tailNodes := 2 * levelWeight rest - rest.length
    have nodes : 2 * levelWeight (level :: rest) - (level :: rest).length =
        tailNodes + perfectNodes level := by
      simp only [levelWeight_cons, List.length_cons, tailNodes, perfectNodes]
      omega
    have leaves : levelWeight (level :: rest) = levelWeight rest + 2 ^ level := by
      rw [levelWeight_cons, Nat.add_comm]
    dsimp only
    rw [nodes, leaves, layoutNewest, List.reverse_cons, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact ih.snoc level

theorem peakLayout_exact (leaves : Nat) :
    ExactLayout 0 0 (peakLayout leaves) leaves (persistentNodes leaves) := by
  have wt : levelWeight (occupiedLevels leaves) = leaves := by
    simpa [occupiedLevels] using occupiedLevelsFrom_weight 0 leaves
  simpa only [wt, peakLayout, persistentNodes_eq] using layoutNewest_exact (occupiedLevels leaves)

theorem peakLayout_eleven :
    peakLayout 11 = [⟨0, 3, 14⟩, ⟨8, 1, 17⟩, ⟨10, 0, 18⟩] ∧ persistentNodes 11 = 19 := by
  simp [peakLayout, persistentNodes_eq, occupiedLevels, occupiedLevelsFrom, layoutNewest, perfectNodes]

theorem peakLayout_space (bound : cacheCapacity leaves = true) : (peakLayout leaves).length ≤ 32 := by
  simp only [cacheCapacity, decide_eq_true_eq] at bound
  have := persistentNodes_ge_leaves leaves
  rw [peakLayout_length]
  exact occupiedLevelsFrom_length_le 0 leaves 32 (by omega)

theorem SourceFrontier.peakSpace (source : SourceFrontier hash epoch leaves frontier)
    (bound : cacheCapacity frontier.leafCount = true) : frontier.peaks.length ≤ 32 := by
  have layout := congrArg List.length source.geometry.1
  simp only [List.length_map] at layout
  rw [layout]
  exact peakLayout_space bound

theorem SourceFrontier.empty (hash : Interpretation) (epoch : Epoch) :
    SourceFrontier hash epoch [] Frontier.empty := ⟨rfl, .nil⟩

private theorem SourcePeaks.firstHeight (source : SourcePeaks hash epoch lower leaves count peaks) :
    peaks.getLast?.map (fun p => p.node.firstHeight) = leaves.head?.map Node.firstHeight := by
  induction source with
  | nil => rfl
  | @cons _ _ newer node older _ peaks _ tree _ ih =>
    rw [List.getLast?_cons, List.head?_append, Option.map_or, tree.firstHeight, ← ih]
    cases peaks.getLast? <;> rfl

/-- The first peak exposes the height of the oldest source leaf, not a
minimum or a value inferred from the cache's claimed range. -/
theorem SourceFrontier.firstHeight (source : SourceFrontier hash epoch leaves frontier) :
    frontier.peaks.head?.map (fun p => p.node.firstHeight) = leaves.head?.map Node.firstHeight := by
  have height := source.peaks.firstHeight
  rw [List.getLast?_eq_head?_reverse, List.reverse_reverse] at height
  exact height

private theorem eval_bind_ok {α β : Type} (hash : Interpretation)
    (plan : Plan α) (next : α → Plan β) (result : β) :
    Plan.eval hash (plan >>= next) = .ok result ↔
      ∃ a, Plan.eval hash plan = .ok a ∧ Plan.eval hash (next a) = .ok result := by
  rw [Plan.eval_bind]
  change (Plan.eval hash plan).bind (fun a => Plan.eval hash (next a)) = .ok result ↔ _
  cases Plan.eval hash plan <;> simp [Except.bind]

private theorem nodeBytesPlan_ok : Plan.eval hash (nodeBytesPlan epoch node) = .ok bytes ↔
    Node.Fits epoch.format node ∧ bytes = sourceBytes epoch.format node := by
  rw [← encodeNode_eq_ok_iff]
  simp only [nodeBytesPlan, Plan.eval_ofExcept]
  cases encodeNode epoch.format node <;> simp [Except.mapError]

private theorem parentPlan_ok : Plan.eval hash (parentPlan epoch role start leaves left right) = .ok node ↔
    Node.Fits epoch.format left ∧ Node.Fits epoch.format right ∧ node = parentValue hash epoch left right := by
  simp only [parentPlan, eval_bind_ok, nodeBytesPlan_ok, Plan.eval_request, Plan.eval_pure,
    Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨leftFits, rfl⟩, _, ⟨rightFits, rfl⟩, _, rfl, rfl⟩
    exact ⟨leftFits, rightFits, rfl⟩
  · rintro ⟨leftFits, rightFits, rfl⟩
    exact ⟨_, ⟨leftFits, rfl⟩, _, ⟨rightFits, rfl⟩, _, rfl, rfl⟩

private theorem carry_finish_ok (fits : Node.Fits epoch.format right) :
    Plan.eval hash (carryPlan.finish epoch start level count right older) =
      .ok (count, ⟨⟨start, level, count - 1⟩, right⟩ :: older) := by
  simp [carryPlan.finish, fits]

private theorem carry_finish_inv (run : Plan.eval hash (carryPlan.finish epoch start level count right older) = .ok result) :
    result = (count, ⟨⟨start, level, count - 1⟩, right⟩ :: older) := by
  by_cases fits : Node.Fits epoch.format right
  · simpa [carryPlan.finish, fits, eq_comm] using run
  · simp [carryPlan.finish, fits, Plan.eval] at run

private theorem carry_refinement (older : SourcePeaks hash epoch level prior count peaks)
    (right : Perfect hash epoch level recent node) :
    let plan := carryPlan epoch prior.length level (count + perfectNodes level) node peaks
    (∀ result, Plan.eval hash plan = .ok result →
      SourcePeaks hash epoch level (prior ++ recent) result.1 result.2) ∧
    ((∀ peak ∈ peaks, Node.Fits epoch.format peak.node) →
      (∀ earlier segment l n, earlier ++ segment = prior ++ recent →
        Perfect hash epoch l segment n → Node.Fits epoch.format n) →
      ∃ result, Plan.eval hash plan = .ok result) := by
  induction older generalizing recent node with
  | @nil lower =>
    simp only [carryPlan, List.nil_append, List.length_nil, Nat.zero_add]
    constructor
    · intro result run
      rw [carry_finish_inv run]
      simpa only [List.nil_append, List.length_nil, Nat.zero_add] using
        SourcePeaks.cons (Nat.le_refl lower) right SourcePeaks.nil
    · intro _ fits
      exact ⟨_, carry_finish_ok (fits [] recent lower node rfl right)⟩
  | @cons lower leftLevel newer left prior count peaks bound leftTree older ih =>
    by_cases same : leftLevel = lower
    · subst leftLevel
      have stepCount : count + perfectNodes lower + perfectNodes lower + 1 = count + perfectNodes (lower + 1) := by
        rw [perfectNodes_succ]; omega
      have train := ih (.join leftTree right)
      simp only [carryPlan, ↓reduceIte, stepCount, eval_bind_ok, parentPlan_ok]
      constructor
      · intro result run
        obtain ⟨parent, ⟨_, _, rfl⟩, tail⟩ := run
        have next := train.1 result tail
        simpa [List.append_assoc] using next.weaken (Nat.le_succ lower)
      · intro olds fits
        have fLeft := olds _ (List.mem_cons_self ..)
        have fRight := fits (prior ++ newer) recent lower node rfl right
        obtain ⟨result, run⟩ := train.2 (fun p hp => olds p (List.mem_cons_of_mem _ hp))
          (fun p s l n eq tree => fits p s l n (by simpa [List.append_assoc] using eq) tree)
        exact ⟨result, _, ⟨fLeft, fRight, rfl⟩, run⟩
    · simp only [carryPlan, same, ↓reduceIte]
      constructor
      · intro result run
        rw [carry_finish_inv run]
        exact .cons (Nat.le_refl _) right (.cons (by omega) leftTree older)
      · intro _ fits
        exact ⟨_, carry_finish_ok (fits (prior ++ newer) recent lower node rfl right)⟩

/-- Successful execution extends the exact source sequence by one leaf. -/
theorem appendPlan_sound (source : SourceFrontier hash epoch leaves before)
    (run : Plan.eval hash (appendPlan epoch before leaf) = .ok after) :
    SourceFrontier hash epoch (leaves ++ [leaf]) after := by
  unfold appendPlan at run
  by_cases cap : cacheCapacity (before.leafCount + 1) = true
  · simp only [cap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind_ok] at run
    obtain ⟨⟨count, peaks⟩, carried, finished⟩ := run
    simp only [Plan.eval_pure, Except.ok.injEq] at finished
    subst after
    have next := (carry_refinement source.peaks (Perfect.leaf (leaf := leaf))).1 (count, peaks) (by
      simpa only [source.leafCount, perfectNodes_zero] using carried)
    exact ⟨by simp [source.leafCount], by simpa only [List.reverse_reverse] using next⟩
  · simp [cap, Plan.eval] at run

/-- Source-valid, representable inputs construct a frontier; capacity concerns
only the next native cache count. No admission completeness is assumed. -/
theorem appendPlan_complete (source : SourceFrontier hash epoch leaves before)
    (capacity : cacheCapacity (before.leafCount + 1) = true)
    (oldFits : ∀ peak ∈ before.peaks, Node.Fits epoch.format peak.node)
    (fits : AppendFits hash epoch leaves leaf) :
    ∃ after, Plan.eval hash (appendPlan epoch before leaf) = .ok after ∧
      SourceFrontier hash epoch (leaves ++ [leaf]) after := by
  obtain ⟨⟨count, peaks⟩, run⟩ := (carry_refinement source.peaks (Perfect.leaf (leaf := leaf))).2
    (fun peak mem => oldFits peak (List.mem_reverse.mp mem)) fits
  have finish : Plan.eval hash (appendPlan epoch before leaf) =
      .ok ⟨before.leafCount + 1, count, peaks.reverse⟩ := by
    simp only [appendPlan, capacity, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind_ok]
    exact ⟨(count, peaks), by simpa only [source.leafCount, perfectNodes_zero] using run, rfl⟩
  exact ⟨_, finish, appendPlan_sound source finish⟩

private theorem bagPlan_sound (run : Plan.eval hash (bagPlan epoch start acc peaks) = .ok bagged) :
    SourceBag hash epoch acc peaks bagged := by
  induction peaks generalizing acc with
  | nil =>
    simp only [bagPlan, Plan.eval_pure, Except.ok.injEq] at run
    subst bagged
    exact .nil
  | cons peak rest ih =>
    simp only [bagPlan, eval_bind_ok, parentPlan_ok] at run
    obtain ⟨_, ⟨_, _, rfl⟩, run⟩ := run
    exact .cons (ih run)

private theorem bagPlan_complete (fits : BagFits hash epoch acc peaks) (start : Nat) :
    ∃ bagged, Plan.eval hash (bagPlan epoch start acc peaks) = .ok bagged ∧ Node.Fits epoch.format bagged := by
  induction fits with
  | nil fit => exact ⟨_, rfl, fit⟩
  | cons left right _ ih =>
    obtain ⟨bagged, run, fit⟩ := ih
    refine ⟨bagged, ?_, fit⟩
    simp only [bagPlan, eval_bind_ok, parentPlan_ok]
    exact ⟨_, ⟨left, right, rfl⟩, run⟩

/-- The nonempty executable root is the source left bag followed by the
separate serialized-root hash. -/
theorem rootPlan_sound (run : Plan.eval hash (rootPlan epoch frontier) = .ok root) :
    SourceRoot hash epoch frontier root := by
  cases hp : frontier.peaks with
  | nil => simp [rootPlan, hp, Plan.eval] at run
  | cons first rest =>
    simp only [rootPlan, hp, eval_bind_ok, nodeBytesPlan_ok, Plan.eval_request, Plan.eval_pure,
      Except.ok.injEq] at run
    obtain ⟨bagged, bag, bytes, ⟨_, rfl⟩, digest, rfl, rfl⟩ := run
    exact ⟨first, rest, bagged, hp, bagPlan_sound bag, rfl⟩

theorem rootPlan_complete (peaks : frontier.peaks = first :: rest)
    (fits : BagFits hash epoch first.node rest) :
    ∃ root, Plan.eval hash (rootPlan epoch frontier) = .ok root ∧ SourceRoot hash epoch frontier root := by
  obtain ⟨bagged, bag, fit⟩ := bagPlan_complete fits first.layout.start
  have run : Plan.eval hash (rootPlan epoch frontier) =
      .ok (historyDigest hash epoch (sourceBytes epoch.format bagged)) := by
    simp only [rootPlan, peaks, eval_bind_ok, nodeBytesPlan_ok, Plan.eval_request, Plan.eval_pure,
      Except.ok.injEq]
    exact ⟨bagged, bag, _, ⟨fit, rfl⟩, _, rfl, rfl⟩
  exact ⟨_, run, rootPlan_sound run⟩

private theorem carryPlan_accounting
    (run : Plan.eval hash (carryPlan epoch start level count right older) = .ok result) :
    ∃ k peak, k ≤ older.length ∧ result.1 = count + k ∧ result.2 = peak :: older.drop k := by
  induction older generalizing start level count right with
  | nil =>
    rw [carry_finish_inv run]
    exact ⟨0, _, Nat.le_refl _, rfl, rfl⟩
  | cons nearest rest ih =>
    by_cases same : nearest.layout.level = level
    · simp only [carryPlan, same, ↓reduceIte, eval_bind_ok] at run
      obtain ⟨parent, _, continued⟩ := run
      obtain ⟨k, peak, le, nodes, retained⟩ := ih continued
      exact ⟨k + 1, peak, Nat.succ_le_succ le, by omega, retained⟩
    · simp only [carryPlan, same, ↓reduceIte] at run
      rw [carry_finish_inv run]
      exact ⟨0, _, Nat.zero_le _, rfl, rfl⟩

/-- Every carry adds exactly one persistent node and consumes one old peak.
The unaffected chronological prefix is structurally unchanged. -/
theorem appendPlan_accounting (run : Plan.eval hash (appendPlan epoch before leaf) = .ok after) :
    ∃ carries peak, carries ≤ before.peaks.length ∧ after.nodeCount = before.nodeCount + 1 + carries ∧
      after.peaks = before.peaks.take (before.peaks.length - carries) ++ [peak] := by
  by_cases cap : cacheCapacity (before.leafCount + 1) = true
  · simp only [appendPlan, cap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_bind_ok] at run
    obtain ⟨⟨count, peaks⟩, carried, finished⟩ := run
    simp only [Plan.eval_pure, Except.ok.injEq] at finished
    subst after
    obtain ⟨k, peak, le, nodes, retained⟩ := carryPlan_accounting carried
    refine ⟨k, peak, by simpa using le, nodes, ?_⟩
    change peaks = peak :: before.peaks.reverse.drop k at retained
    change peaks.reverse = _
    rw [retained, List.reverse_cons, List.reverse_drop, List.reverse_reverse, List.length_reverse]
  · simp [appendPlan, cap, Plan.eval] at run

/-- A bound for every possible sequence of primitive replies, not only the
sequence from a particular interpretation. -/
inductive HashBound {α : Type} : Nat → Plan α → Prop where
  | done : HashBound n (.done value)
  | fail : HashBound n (.fail error)
  | hash : (∀ digest, HashBound n (resume digest)) → HashBound (n + 1) (.hash call resume)

theorem HashBound.weaken (h : HashBound n (plan : Plan α)) (bound : n ≤ m) : HashBound m plan := by
  induction h generalizing m with
  | done => exact .done
  | fail => exact .fail
  | @hash n resume call _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .hash fun digest => ih digest (by omega)

private theorem HashBound.bind (h : HashBound n (plan : Plan α))
    (next : ∀ a, HashBound m (resume a : Plan β)) : HashBound (n + m) (plan >>= resume) := by
  induction h with
  | done => exact (next _).weaken (by omega)
  | fail => exact .fail
  | @hash n _ _ _ ih =>
    have eq : n + 1 + m = n + m + 1 := by omega
    rw [eq]
    exact .hash ih

private theorem nodeBytesPlan_hashBound : HashBound 0 (nodeBytesPlan epoch node) := by
  unfold nodeBytesPlan
  cases (encodeNode epoch.format node).mapError Error.node with
  | ok => exact .done
  | error => exact .fail

private theorem request_hashBound : HashBound 1 (Plan.request call) :=
  .hash fun _ => .done

private theorem parentPlan_hashBound : HashBound 1 (parentPlan epoch role start leaves left right) := by
  unfold parentPlan
  exact nodeBytesPlan_hashBound.bind fun _ =>
    nodeBytesPlan_hashBound.bind fun _ => request_hashBound.bind fun _ => .done (n := 0)

private theorem carry_finish_hashBound : HashBound n (carryPlan.finish epoch start level count right older) := by
  unfold carryPlan.finish
  split
  · exact .done
  · exact .fail

private theorem carryPlan_hashBound : HashBound older.length (carryPlan epoch start level count right older) := by
  induction older generalizing start level count right with
  | nil => exact carry_finish_hashBound
  | cons nearest rest ih =>
    unfold carryPlan
    split
    · simpa only [List.length_cons, Nat.add_comm] using parentPlan_hashBound.bind (fun _ => ih)
    · exact carry_finish_hashBound

theorem appendPlan_hashBound (epoch : Epoch) (before : Frontier) (leaf : Node) :
    HashBound before.peaks.length (appendPlan epoch before leaf) := by
  dsimp only [appendPlan]
  split
  · exact .fail
  · have length : before.peaks.length = before.peaks.reverse.length + 0 := by simp
    rw [length]
    exact carryPlan_hashBound.bind (fun a => by cases a; exact .done)

private theorem bagPlan_hashBound : HashBound peaks.length (bagPlan epoch start acc peaks) := by
  induction peaks generalizing acc with
  | nil => exact .done
  | cons peak rest ih =>
    unfold bagPlan
    simpa only [List.length_cons, Nat.add_comm] using parentPlan_hashBound.bind (fun _ => ih)

theorem rootPlan_hashBound (epoch : Epoch) (frontier : Frontier) :
    HashBound frontier.peaks.length (rootPlan epoch frontier) := by
  cases hp : frontier.peaks with
  | nil => rw [rootPlan, hp]; exact .fail
  | cons first rest =>
    rw [rootPlan, hp]
    exact bagPlan_hashBound.bind fun _ =>
      nodeBytesPlan_hashBound.bind fun _ => request_hashBound.bind fun _ => .done (n := 0)

end Zcash.Commitments.History
