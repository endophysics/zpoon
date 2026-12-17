module

public import Zcash.Pools.Orchard.NoteTree.Proofs
public import Zcash.Pools.Sapling.NoteTree.CodecProofs
public import Zcash.Pools.Sapling.Statement.Proofs
public import Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
public import Zcash.Validation.Historical.SaplingTreePreparationProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Plan Frontier EmptyRoots Represents capacity interval appendMany appendOne)
open Zcash.Pools.Sapling.Statement (decodeBase encodeBase)
open SaplingTreeOccurrences (Occurrence fromOriginal)
open SaplingTreeStaged (Program Site)

/-- Hash-free checking validates local bytes and geometry, but not ancestry. -/
theorem checkParent_sound {profile : Zcash.Network.Historical.Profile} {parent : NotePoolState}
    {frontier : Frontier Node depth} (ok : checkParent profile parent = .ok frontier) :
    (parent.active = false → parent.current = initialTree profile) ∧
      Codec.Format parent.current.frontier frontier ∧ frontier.count = parent.current.leafCount := by
  by_cases activation : parent.active = false ∧ parent.current ≠ initialTree profile
  · simp [checkParent, activation, bind, Except.bind] at ok
  cases geometry : Codec.decode parent.current.frontier with
  | error error => simp [checkParent, activation, geometry, bind, Except.bind, Except.mapError] at ok
  | ok decoded =>
    by_cases count : decoded.count = parent.current.leafCount
    · have same : decoded = frontier := by
        simpa [checkParent, activation, geometry, count, bind, pure, Except.bind, Except.pure,
          Except.mapError] using ok
      subst frontier
      exact ⟨fun inactive => Classical.byContradiction fun ne => activation ⟨inactive, ne⟩,
        Codec.decode_iff.mp geometry, count⟩
    · simp [checkParent, activation, geometry, count, bind, Except.bind, Except.mapError] at ok

/-- Preparation checks bytes, count, activation and the exact ordered source. -/
theorem prepare_sound {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {input : Input} (ok : prepare prepared projection = .ok input) :
    InputSource prepared projection input ∧
      input.leaves.length ≤ SaplingTreeStaged.maxCommitments := by
  obtain ⟨parent, initial, checked, inactive, leaves, count, bound, resource⟩ := prepare_checks ok
  have cache := checkParent_sound checked
  refine ⟨⟨parent, initial, ?_, inactive, ?_, ?_, ?_, count, bound⟩, resource⟩
  · intro h
    rw [parent]
    exact cache.1 h
  · simpa [parent] using cache.2.1
  · simpa [parent] using cache.2.2
  · simpa [SaplingTreeOccurrences.fromOriginal_ordered] using decodeLeaves_exact leaves

theorem initialTree_represents (pedersen : Pedersen) (profile : Zcash.Network.Historical.Profile)
    (agreement : InitialRootAgreement pedersen profile) :
    TreeRepresents pedersen [] (initialTree profile) := by
  exact ⟨none, agreement.2, rfl, rfl, agreement.1⟩

@[simp] theorem eval_referenceMerge (pedersen : Pedersen) (program : Program α) :
    Plan.eval (fun l : Level => referenceMerge pedersen l.val) program =
      Plan.eval (combine pedersen) program := by
  have agree : (fun l : Level => referenceMerge pedersen l.val) = combine pedersen := by
    funext l a b; simp [referenceMerge, l.isLt]
  rw [agree]

theorem emptyRoots_correct (pedersen : Pedersen) :
    (Plan.eval (combine pedersen) emptyRoots).Correct (referenceMerge pedersen) uncommitted := by
  have law := EmptyRoots.build_correct (d := depth) (referenceMerge pedersen)
    Site.empty uncommitted depth (Nat.le_refl _)
  change (Plan.eval (fun l : Level => referenceMerge pedersen l.val) emptyRoots).Correct
    (referenceMerge pedersen) uncommitted at law
  rwa [eval_referenceMerge] at law

/-- The result of a successful construction represents the ordered extension,
provided only the retained parent has a represented sequence. -/
theorem build_represents {pedersen : Pedersen} {input : Input} {built : TreeState}
    (rep : TreeRepresents pedersen old input.parent)
    (format : Codec.Format input.parent.frontier input.frontier)
    (success : Plan.eval (combine pedersen) (build input) = .ok built) :
    TreeRepresents pedersen (old ++ input.leaves) built := by
  obtain ⟨parent, bytes, count, represents, root⟩ := rep
  have decoded : input.frontier = parent :=
    Except.ok.inj ((Codec.decode_iff.mpr format).symm.trans (Codec.decode_iff.mpr bytes))
  subst parent
  let empty := Plan.eval (combine pedersen) emptyRoots
  have emptyCorrect : empty.Correct (referenceMerge pedersen) uncommitted := emptyRoots_correct pedersen
  have parentRoot : encodeBase (Plan.eval (combine pedersen)
      (input.frontier.root (Site.parent (input.frontier.count - 1)) empty)) = input.parent.root := by
    rw [← eval_referenceMerge, Represents.eval_root represents _ empty emptyCorrect, root]
    rfl
  by_cases initial : encodeBase empty.root = input.initialRoot
  · cases leaves : input.leaves with
    | nil =>
      have same : input.parent = built := by simpa [build, empty, initial, leaves, parentRoot] using success
      simpa [leaves, ← same] using (show TreeRepresents pedersen old input.parent from
        ⟨input.frontier, bytes, count, represents, root⟩)
    | cons leaf rest =>
      cases appended : Plan.eval (combine pedersen) (appendMany Site.append input.frontier input.leaves) with
      | none =>
        rw [leaves] at appended
        simp [build, empty, initial, parentRoot, leaves, appended] at success
      | some next =>
        have same : (⟨encodeBase (Plan.eval (combine pedersen)
            (next.root (Site.next (next.count - 1)) empty)), Codec.encode next, next.count⟩ : TreeState) = built := by
          have step := leaves ▸ appended
          simpa [build, empty, initial, parentRoot, leaves, step] using success
        have advanced := (Zcash.Pools.Orchard.NoteTree.appendMany_represents Site.append represents
          (by simpa only [eval_referenceMerge] using appended)).1
        rw [leaves] at advanced
        refine ⟨next, by rw [← same]; exact Codec.encode_format next,
          by rw [← same]; exact advanced.length.symm, advanced, ?_⟩
        rw [← same]
        change encodeBase (Plan.eval (combine pedersen)
          (next.root (Site.next (next.count - 1)) empty)) = _
        rw [← eval_referenceMerge, Represents.eval_root advanced _ empty emptyCorrect]
        rfl
  · simp [build, empty, initial] at success

/-- Empty append preserves the complete supplied object, including bytes. -/
theorem build_empty {pedersen : Pedersen} {input : Input} {built : TreeState}
    (empty : input.leaves = []) (success : Plan.eval (combine pedersen) (build input) = .ok built) :
    built = input.parent := by
  simp only [build, Plan.eval_bind] at success
  split at success <;> simp_all [Plan.eval_bind, Plan.eval_pure]
  split at success <;> simp_all [Plan.eval_pure]

/-- The successful builder must check the actual parent root against a
computed frontier root even when no historical representation is assumed. -/
theorem build_checkedRoot {pedersen : Pedersen} {input : Input} {built : TreeState}
    (success : Plan.eval (combine pedersen) (build input) = .ok built) :
    encodeBase (Plan.eval (combine pedersen) emptyRoots).root = input.initialRoot ∧
    encodeBase (Plan.eval (combine pedersen) (input.frontier.root
      (Site.parent (input.frontier.count - 1)) (Plan.eval (combine pedersen) emptyRoots))) = input.parent.root := by
  by_cases initial : encodeBase (Plan.eval (combine pedersen) emptyRoots).root = input.initialRoot
  · by_cases parent : encodeBase (Plan.eval (combine pedersen) (input.frontier.root
        (Site.parent (input.frontier.count - 1)) (Plan.eval (combine pedersen) emptyRoots))) = input.parent.root
    · exact ⟨initial, parent⟩
    · simp [build, initial, parent] at success
  · simp [build, initial] at success

/-- Successful nonempty construction publishes exactly the canonical bytes,
count and computed root of the actual appended frontier. This statement needs
no represented parent sequence. -/
theorem build_checkedResult {pedersen : Pedersen} {input : Input} {built : TreeState}
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth)
    (nonempty : input.leaves ≠ [])
    (success : Plan.eval (combine pedersen) (build input) = .ok built) :
    ∃ next : Frontier Node depth,
      Plan.eval (combine pedersen) (appendMany Site.append input.frontier input.leaves) = some next ∧
      Codec.Format built.frontier next ∧
      built.leafCount = input.frontier.count + input.leaves.length ∧
      built.root = encodeBase (Plan.eval (combine pedersen)
        (next.root (Site.next (next.count - 1)) (Plan.eval (combine pedersen) emptyRoots))) := by
  obtain ⟨next, appended, count⟩ :=
    (Zcash.Pools.Orchard.NoteTree.appendMany_exists_iff (combine pedersen)
      Site.append input.frontier input.leaves).mpr bound
  obtain ⟨initial, parent⟩ := build_checkedRoot success
  have same : (⟨encodeBase (Plan.eval (combine pedersen)
      (next.root (Site.next (next.count - 1)) (Plan.eval (combine pedersen) emptyRoots))),
      Codec.encode next, next.count⟩ : TreeState) = built := by
    cases leaves : input.leaves with
    | nil => exact False.elim (nonempty leaves)
    | cons leaf rest =>
      have step := leaves ▸ appended
      simpa [build, initial, parent, leaves, step] using success
  refine ⟨next, appended, ?_, ?_, ?_⟩
  · rw [← same]; exact Codec.encode_format next
  · rw [← same]; exact count
  · rw [← same]

/-- A successful public plan necessarily has successful source preparation,
and the actual prepared input is the one used by the builder. -/
theorem plan_success {pedersen : Pedersen} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {built : TreeState}
    (success : Plan.eval (combine pedersen) (plan prepared projection) = .ok built) :
    ∃ input, prepare prepared projection = .ok input ∧ InputSource prepared projection input ∧
      Plan.eval (combine pedersen) (build input) = .ok built := by
  cases prep : prepare prepared projection with
  | error error => simp [plan, prep] at success
  | ok input =>
    exact ⟨input, rfl, (prepare_sound prep).1, by simpa [plan, prep] using success⟩

/-- A truthful associated staged success has the same local obligations as
pure evaluation; no assumption on a whole-tree native append is used. -/
theorem staged_success {pedersen : Pedersen} {exchange : SaplingTreeStaged.Request →
    Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)}
    (truth : SaplingTreeStaged.Truthful pedersen exchange) (context : SaplingTreeStaged.Context)
    {prepared : Prepared} {projection : MixedBlockProjection.Projection} {built : TreeState}
    (success : SaplingTreeStaged.run (m := Id) exchange context (plan prepared projection) = .ok (.ok built)) :
    ∃ input, prepare prepared projection = .ok input ∧ InputSource prepared projection input ∧
      Plan.eval (combine pedersen) (build input) = .ok built :=
  plan_success (SaplingTreeStaged.run_sound truth context success)

theorem plan_represents {pedersen : Pedersen} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {built : TreeState} {old : List Node}
    (parent : TreeRepresents pedersen old prepared.before.sapling.current)
    (success : Plan.eval (combine pedersen) (plan prepared projection) = .ok built) :
    ∃ input, InputSource prepared projection input ∧
      TreeRepresents pedersen (old ++ input.leaves) built := by
  obtain ⟨input, _, source, constructed⟩ := plan_success success
  have rep : TreeRepresents pedersen old input.parent := by simpa [source.parent] using parent
  exact ⟨input, source, build_represents rep source.format constructed⟩

theorem staged_represents {pedersen : Pedersen} {exchange : SaplingTreeStaged.Request →
    Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)}
    (truth : SaplingTreeStaged.Truthful pedersen exchange) (context : SaplingTreeStaged.Context)
    {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {built : TreeState} {old : List Node}
    (parent : TreeRepresents pedersen old prepared.before.sapling.current)
    (success : SaplingTreeStaged.run (m := Id) exchange context (plan prepared projection) = .ok (.ok built)) :
    ∃ input, InputSource prepared projection input ∧
      TreeRepresents pedersen (old ++ input.leaves) built :=
  plan_represents parent (SaplingTreeStaged.run_sound truth context success)

/-- The generic frontier already proves the exact inclusive capacity and the
composition law independently of the byte codec. -/
theorem append_capacity (pedersen : Pedersen) (frontier : Frontier Node depth) (leaves : List Node) :
    (∃ next, Plan.eval (combine pedersen) (appendMany Site.append frontier leaves) = some next ∧
      next.count = frontier.count + leaves.length) ↔ frontier.count + leaves.length ≤ capacity depth :=
  Zcash.Pools.Orchard.NoteTree.appendMany_exists_iff _ _ _ _

theorem append_composition (pedersen : Pedersen) (frontier : Frontier Node depth)
    (first second : List Node) (bound : frontier.count + (first ++ second).length ≤ capacity depth) :
    Plan.eval (combine pedersen) (appendMany Site.append frontier (first ++ second)) =
      (Plan.eval (combine pedersen) (appendMany Site.append frontier first)).bind fun mid =>
        Plan.eval (combine pedersen) (appendMany Site.append mid second) :=
  Zcash.Pools.Orchard.NoteTree.appendMany_split _ _ _ _ _ bound

theorem append_one_represents {pedersen : Pedersen} {tree next : Frontier Node depth}
    {old : List Node} (value : Node)
    (rep : Represents (referenceMerge pedersen) uncommitted tree old)
    (step : Plan.eval (combine pedersen) (appendOne Site.append tree value) = some next) :
    Represents (referenceMerge pedersen) uncommitted next (old ++ [value]) ∧
      next.count = old.length + 1 :=
  Zcash.Pools.Orchard.NoteTree.appendOne_represents value Site.append rep
    (by simpa only [eval_referenceMerge] using step)

theorem append_empty (pedersen : Pedersen) (frontier : Frontier Node depth) :
    Plan.eval (combine pedersen) (appendMany Site.append frontier []) = some frontier := by
  simp [Zcash.Pools.Orchard.NoteTree.appendMany_nil]

theorem append_over_capacity (pedersen : Pedersen) (frontier : Frontier Node depth)
    (leaves : List Node) (over : capacity depth < frontier.count + leaves.length) :
    Plan.eval (combine pedersen) (appendMany Site.append frontier leaves) = none := by
  simp [appendMany, Nat.not_le_of_gt over]

end Zcash.Validation.Historical.SaplingTreeValidation
