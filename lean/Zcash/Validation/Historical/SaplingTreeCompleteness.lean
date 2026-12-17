module

public import Zcash.Validation.Historical.SaplingTreeValidationProofs
public import Zcash.Validation.Historical.TreeRoundBounds

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeValidation

open Zcash.Pools.Sapling.NoteTree
open Zcash.Pools.Orchard.NoteTree (Plan Frontier Tip EmptyRoots Represents capacity appendMany appendSteps appendUnchecked)
open Zcash.Pools.Sapling.Statement (encodeBase)
open SaplingTreeStaged (Program Site PositionsBounded)
set_option maxHeartbeats 2000000

/-- A represented parent and the inclusive capacity bound suffice for pure
construction. No native whole-tree provider is involved. -/
theorem build_exists (pedersen : Pedersen) (input : Input) (old : List Node)
    (rep : TreeRepresents pedersen old input.parent)
    (format : Codec.Format input.parent.frontier input.frontier)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth)
    (initial : encodeBase (referenceRoot pedersen []) = input.initialRoot) :
    ∃ built, Plan.eval (combine pedersen) (build input) = .ok built ∧
      TreeRepresents pedersen (old ++ input.leaves) built := by
  obtain ⟨parent, bytes, count, represents, root⟩ := rep
  have same : input.frontier = parent :=
    Except.ok.inj ((Codec.decode_iff.mpr format).symm.trans (Codec.decode_iff.mpr bytes))
  subst parent
  let empty := Plan.eval (combine pedersen) emptyRoots
  have emptyRoot : encodeBase empty.root = input.initialRoot := by
    rw [(emptyRoots_correct pedersen).root]
    exact initial
  have parentRoot : encodeBase (Plan.eval (combine pedersen)
      (input.frontier.root (Site.parent (input.frontier.count - 1)) empty)) = input.parent.root := by
    rw [← eval_referenceMerge, Represents.eval_root represents _ empty (emptyRoots_correct pedersen), root]
    rfl
  obtain ⟨next, appended, _⟩ := (append_capacity pedersen input.frontier input.leaves).mpr bound
  have success : ∃ built, Plan.eval (combine pedersen) (build input) = .ok built := by
    cases leaves : input.leaves with
    | nil => exact ⟨input.parent, by simp [build, empty, emptyRoot, parentRoot, leaves]⟩
    | cons leaf rest =>
      refine ⟨⟨encodeBase (Plan.eval (combine pedersen)
        (next.root (Site.next (next.count - 1)) empty)), Codec.encode next, next.count⟩, ?_⟩
      have step : Plan.eval (combine pedersen) (appendMany Site.append
          input.frontier (leaf :: rest)) = some next := by simpa [leaves] using appended
      simp [build, empty, emptyRoot, parentRoot, leaves, step]
  obtain ⟨built, ok⟩ := success
  exact ⟨built, ok, build_represents ⟨input.frontier, bytes, count, represents, root⟩ format ok⟩

/-- Bounded independently of the size of the historical represented prefix. -/
theorem build_cost (pedersen : Pedersen) (input : Input) :
    Plan.cost (combine pedersen) (build input) ≤ depth * (3 + input.leaves.length) := by
  let empty := Plan.eval (combine pedersen) emptyRoots
  have initial : Plan.cost (combine pedersen) emptyRoots = depth := EmptyRoots.build_cost _ _ _ _ _
  have parent := Frontier.root_cost (combine pedersen)
    (Site.parent (input.frontier.count - 1)) empty input.frontier
  dsimp [empty] at parent
  have append := Zcash.Pools.Orchard.NoteTree.appendMany_cost (combine pedersen) Site.append input.frontier input.leaves
  rw [Nat.mul_comm input.leaves.length] at append
  simp only [build, Plan.cost_bind, initial, Nat.mul_add]
  split
  · simp only [Plan.cost_pure]; omega
  · simp only [Plan.cost_bind]
    split
    · simp only [Plan.cost_pure]; omega
    · split
      · simp only [Plan.cost_pure]; omega
      · simp only [Plan.cost_bind]
        split
        · simp only [Plan.cost_pure]; omega
        · rename_i next _
          have root := Frontier.root_cost (combine pedersen) (Site.next (next.count - 1)) empty next
          dsimp [empty] at root
          simp only [Plan.cost_bind, Plan.cost_pure, Nat.add_zero]
          omega

theorem build_positions (s : Pedersen) (input : Input)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth) :
    PositionsBounded s (build input) := by
  apply TreeRoundBounds.bind (combine s) _ emptyRoots _
    (TreeRoundBounds.empty (combine s) _ Site.empty (by simp [Site.position, capacity, depth])
      uncommitted depth (Nat.le_refl depth))
  split
  · trivial
  · apply TreeRoundBounds.bind (combine s) _ _ _ (TreeRoundBounds.root (combine s) _ _ (by
      simp only [Site.position]; have h := input.frontier.count_le
      have p := Zcash.Pools.Orchard.NoteTree.capacity_pos depth; omega) _ _)
    split
    · trivial
    · split
      · trivial
      · apply TreeRoundBounds.bind (combine s) _ _ _ (TreeRoundBounds.many (combine s) _
          Site.append (by intro position h; simpa [Site.position] using h) _ _ bound)
        split
        · trivial
        · rename_i next _
          apply TreeRoundBounds.bind (combine s) _ _ _ (TreeRoundBounds.root (combine s) _ _ (by
            simp only [Site.position]; have h := next.count_le
            have p := Zcash.Pools.Orchard.NoteTree.capacity_pos depth; omega) _ _)
          trivial

/-- Truthful ideal exchanges complete inside the explicit resource budget. -/
theorem build_run_ideal (s : Pedersen) (context : SaplingTreeStaged.Context)
    (job : context.job < 2 ^ 64) (input : Input)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth)
    (resource : input.leaves.length ≤ SaplingTreeStaged.maxCommitments) :
    SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange s) context (build input) =
      .ok (Plan.eval (combine s) (build input)) := by
  apply SaplingTreeStaged.run_ideal s context job _ (build_positions s input bound)
  have cost := build_cost s input
  unfold SaplingTreeStaged.maxRounds
  exact Nat.le_trans cost (Nat.mul_le_mul_left depth (by omega))

theorem prepare_run_ideal (s : Pedersen) (context : SaplingTreeStaged.Context)
    (job : context.job < 2 ^ 64) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (input : Input)
    (ok : prepare prepared projection = .ok input) :
    SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange s) context (plan prepared projection) =
      .ok (Plan.eval (combine s) (plan prepared projection)) := by
  obtain ⟨source, resource⟩ := prepare_sound ok
  simpa [plan, ok] using build_run_ideal s context job input source.capacity resource

theorem plan_exists (s : Pedersen) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (input : Input) (old : List Node)
    (ok : prepare prepared projection = .ok input)
    (rep : TreeRepresents s old input.parent)
    (initial : InitialRootAgreement s prepared.before.profile) :
    ∃ built, Plan.eval (combine s) (plan prepared projection) = .ok built ∧
      TreeRepresents s (old ++ input.leaves) built := by
  obtain ⟨source, _⟩ := prepare_sound ok
  have root : encodeBase (referenceRoot s []) = input.initialRoot := by
    rw [source.initialRoot, initial.1]
  obtain ⟨built, constructed, represents⟩ :=
    build_exists s input old rep source.format source.capacity root
  exact ⟨built, by simpa [plan, ok] using constructed, represents⟩

end Zcash.Validation.Historical.SaplingTreeValidation
