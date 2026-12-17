module

public import Zcash.Pools.Orchard.NoteTree.Proofs
public import Zcash.Pools.Orchard.NoteTree.CodecProofs
public import Zcash.Pools.Orchard.NoteTree.CompressionProofs
public import Zcash.Validation.Historical.NoteTreeReadbackProofs
public import Zcash.Validation.Historical.NoteTreeValidation

@[expose] public section

namespace Zcash.Validation.Historical.NoteTreeValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (decodeBase encodeBase)
open NoteTreeOccurrences (Pool Occurrence fromOriginal)
open NoteTreeStaged (Program Site)
/-- Successful hash-free cache checking establishes canonical encoding,
derived count, and the activation-parent constraint, without a root claim. -/
theorem checkParent_sound {pool : Pool} {parent : NotePoolState} {frontier : Frontier Node depth}
    (ok : checkParent pool parent = .ok frontier) :
    (parent.active = false → parent.current = emptyOrchardState.current) ∧
      Codec.Format parent.current.frontier frontier ∧ frontier.count = parent.current.leafCount := by
  by_cases activation : parent.active = false ∧ parent.current ≠ emptyOrchardState.current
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

/-- A canonical frontier with a different stored count is local corruption,
not a candidate capacity failure. -/
theorem checkParent_wrongCount {pool : Pool} {parent : NotePoolState} {frontier : Frontier Node depth}
    (activation : ¬(parent.active = false ∧ parent.current ≠ emptyOrchardState.current))
    (geometry : Codec.decode parent.current.frontier = .ok frontier)
    (count : frontier.count ≠ parent.current.leafCount) :
    checkParent pool parent = .error (.parentCount pool) := by
  simp [checkParent, activation, geometry, count, bind, Except.bind, Except.mapError, throw,
    MonadExceptOf.throw]
  rfl
/-- Each selected pool has a checked canonical frontier and derived count. -/
theorem preflight_sound {state : State} {orchard ironwood : Bool}
    (ok : preflight state orchard ironwood = .ok ()) :
    (orchard = true → ∃ frontier, checkParent .orchard state.orchard = .ok frontier) ∧
      (ironwood = true → ∃ frontier, checkParent .ironwood state.ironwood = .ok frontier) := by
  cases orchard <;> cases ironwood <;>
    cases a : checkParent .orchard state.orchard <;>
    cases i : checkParent .ironwood state.ironwood <;>
    simp [preflight, a, i, bind, pure, Except.bind, Except.pure] at ok ⊢
/-- The first selected pool's local failure is propagated unchanged. -/
theorem preflight_orchard_error {state : State} {ironwood : Bool} {error : Error}
    (failed : checkParent .orchard state.orchard = .error error) :
    preflight state true ironwood = .error error := by
  simp [preflight, failed, bind, Except.bind]

/-- Ironwood's local failure is propagated after any selected Orchard check. -/
theorem preflight_ironwood_error {state : State} {orchard : Bool} {error : Error}
    (prior : orchard = true → ∃ frontier, checkParent .orchard state.orchard = .ok frontier)
    (failed : checkParent .ironwood state.ironwood = .error error) :
    preflight state orchard true = .error error := by
  cases orchard with
  | false => simp [preflight, failed, bind, Except.bind]
  | true =>
    obtain ⟨frontier, checked⟩ := prior rfl
    simp [preflight, checked, failed, bind, Except.bind]




private theorem decodeLeaves_exact {occurrences : List Occurrence} {nodes : List Node}
    (decoded : occurrences.mapM decodeLeaf = .ok nodes) :
    nodes.map encodeBase = occurrences.map Occurrence.value := by
  induction occurrences generalizing nodes with
  | nil => cases decoded; rfl
  | cons occurrence rest ih =>
    cases head : decodeBase occurrence.value with
    | none => simp [List.mapM_cons, decodeLeaf, head, bind, Except.bind] at decoded
    | some node =>
      cases tail : rest.mapM decodeLeaf with
      | error error => simp [List.mapM_cons, decodeLeaf, head, tail, bind, Except.bind] at decoded
      | ok leaves =>
        have same : node :: leaves = nodes := by
          simpa [List.mapM_cons, decodeLeaf, head, tail, bind, pure, Except.bind, Except.pure] using decoded
        subst nodes
        simp only [List.map_cons, encodeBase_of_decodeBase head, ih tail]

theorem preparePool_active {pool : Pool} {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {input : Option Input} (ok : preparePool pool prepared projection = .ok input)
    (active : Pool.active pool prepared = true) :
    ∃ launched, input = some launched ∧ InputSource pool prepared projection launched := by
  let parent := Pool.parent pool prepared.before
  by_cases activation : parent.active = false ∧ parent.current ≠ emptyOrchardState.current
  · simp [preparePool, checkParent, active, parent, activation, bind, Except.bind] at ok
  cases geometry : Codec.decode parent.current.frontier with
  | error error => simp [preparePool, checkParent, active, parent, activation, geometry, bind, Except.bind, Except.mapError] at ok
  | ok frontier =>
    by_cases count : frontier.count = parent.current.leafCount
    · let occurrences := fromOriginal pool parent.current.leafCount projection
      by_cases sourceCount : occurrences.length = Pool.commitments pool prepared
      · by_cases fits : Pool.commitments pool prepared + parent.current.leafCount ≤ capacity depth
        · cases leavesEq : occurrences.mapM decodeLeaf with
          | error error =>
            simp [preparePool, checkParent, active, parent, activation, geometry, count, occurrences, sourceCount,
              Nat.not_lt.mpr fits, leavesEq, bind, pure, Except.bind, Except.pure, Except.mapError] at ok
          | ok leaves =>
            have same : some (⟨pool, parent.current, frontier, leaves⟩ : Input) = input := by
              simpa [preparePool, checkParent, active, parent, activation, geometry, count, occurrences, sourceCount,
                Nat.not_lt.mpr fits, leavesEq, bind, pure, Except.bind, Except.pure, Except.mapError] using ok
            have exactLeaves := decodeLeaves_exact leavesEq
            have length : leaves.length = occurrences.length := by simpa using congrArg List.length exactLeaves
            refine ⟨_, same.symm, ⟨rfl, rfl, ?_, Codec.decode_iff.mp geometry, count, ?_, ?_, ?_⟩⟩
            · intro inactive
              exact Decidable.byContradiction fun ne => activation ⟨inactive, ne⟩
            · simpa only [occurrences, NoteTreeOccurrences.fromOriginal_ordered] using exactLeaves
            · exact length.trans sourceCount
            · change frontier.count + leaves.length ≤ capacity depth
              rw [count, length, sourceCount, Nat.add_comm]
              exact fits
        · simp [preparePool, checkParent, active, parent, activation, geometry, count, occurrences, sourceCount,
            Nat.lt_of_not_ge fits, bind, pure, Except.bind, Except.pure, Except.mapError] at ok
      · simp [preparePool, checkParent, active, parent, activation, geometry, count, occurrences, sourceCount,
          bind, pure, Except.bind, Except.pure, Except.mapError] at ok
    · simp [preparePool, checkParent, active, parent, activation, geometry, count, bind, Except.bind, Except.mapError] at ok

theorem prepare_pools {prepared : Prepared} {projection : MixedBlockProjection.Projection} {inputs : Inputs}
    (ok : prepare prepared projection = .ok inputs) :
    preparePool .orchard prepared projection = .ok inputs.orchard ∧
      preparePool .ironwood prepared projection = .ok inputs.ironwood := by
  unfold prepare at ok
  split at ok
  · cases ok
  · cases a : preparePool .orchard prepared projection <;>
      cases i : preparePool .ironwood prepared projection <;>
      simp [a, i, bind, pure, Except.bind, Except.pure] at ok
    cases ok
    exact ⟨rfl, rfl⟩

theorem initialTree (sinsemilla : Sinsemilla) (root : InitialRootAgreement sinsemilla) :
    TreeRepresents sinsemilla [] emptyOrchardState.current := by
  exact ⟨none, Codec.encode_format none, rfl, rfl, root.symm⟩

@[simp] theorem eval_referenceMerge (sinsemilla : Sinsemilla) (program : Program α) :
    Plan.eval (fun l : Level => referenceMerge sinsemilla l.val) program =
      Plan.eval (combine sinsemilla) program := by
  have agree : (fun l : Level => referenceMerge sinsemilla l.val) = combine sinsemilla := by
    funext l a b; exact referenceMerge_fin sinsemilla l a b
  rw [agree]

theorem emptyRoots_correct (sinsemilla : Sinsemilla) :
    (Plan.eval (combine sinsemilla) emptyRoots).Correct (referenceMerge sinsemilla) uncommitted := by
  have law := EmptyRoots.build_correct (d := depth) (referenceMerge sinsemilla)
    NoteTreeStaged.Site.empty uncommitted depth (Nat.le_refl _)
  change (Plan.eval (fun l : Level => referenceMerge sinsemilla l.val) emptyRoots).Correct
    (referenceMerge sinsemilla) uncommitted at law
  rwa [eval_referenceMerge] at law

theorem compareTrees_eq {native built : Completion} {orchard ironwood : TreeState}
    (ok : compareTrees native orchard ironwood = .ok built) :
    built = native ∧ built.orchard = orchard ∧ built.ironwood = ironwood := by
  unfold compareTrees at ok
  split at ok
  · cases ok
  · rename_i orchardSame
    split at ok
    · cases ok
    · rename_i ironwoodSame
      have a : orchard = native.orchard := Decidable.byContradiction orchardSame
      have i : ironwood = native.ironwood := Decidable.byContradiction ironwoodSame
      subst orchard
      subst ironwood
      cases native
      cases Except.ok.inj ok
      exact ⟨rfl, rfl, rfl⟩

theorem plan_success {sinsemilla : Sinsemilla} {inputs : Inputs} {native built : Completion}
    (ok : Plan.eval (combine sinsemilla) (plan inputs native) = .ok built) :
    built = native ∧
      (∀ input, inputs.orchard = some input →
        Plan.eval (combine sinsemilla) (buildPool
          (Plan.eval (combine sinsemilla) emptyRoots) input) =
          .ok built.orchard) ∧
      (∀ input, inputs.ironwood = some input →
        Plan.eval (combine sinsemilla) (buildPool
          (Plan.eval (combine sinsemilla) emptyRoots) input) =
          .ok built.ironwood) := by
  let empty := Plan.eval (combine sinsemilla) emptyRoots
  by_cases absent : inputs.orchard.isNone && inputs.ironwood.isNone
  · have same : native = built := by simpa [plan, absent] using ok
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at absent
    simp [same, absent.1, absent.2]
  · by_cases root : encodeBase empty.root = Zcash.Pools.Orchard.Historical.emptyRoot
    · cases orchard : Plan.eval (combine sinsemilla) (usePool empty native.orchard inputs.orchard) with
      | error error => simp [plan, absent, empty, root, orchard] at ok
      | ok a =>
        cases ironwood : Plan.eval (combine sinsemilla) (usePool empty native.ironwood inputs.ironwood) with
        | error error => simp [plan, absent, empty, root, orchard, ironwood] at ok
        | ok i =>
          have compared : compareTrees native a i = .ok built := by
            simpa [plan, absent, empty, root, orchard, ironwood] using ok
          obtain ⟨same, aEq, iEq⟩ := compareTrees_eq compared
          exact ⟨same, fun input active => by simpa [active, usePool, ← aEq] using orchard,
            fun input active => by simpa [active, usePool, ← iEq] using ironwood⟩
    · simp [plan, absent, empty, root] at ok

theorem buildPool_represents {sinsemilla : Sinsemilla} {input : Input} {built : TreeState}
    (rep : TreeRepresents sinsemilla old input.parent)
    (bound : Codec.decode input.parent.frontier = .ok input.frontier)
    (success : Plan.eval (combine sinsemilla) (buildPool
      (Plan.eval (combine sinsemilla) emptyRoots) input) = .ok built) :
    TreeRepresents sinsemilla (old ++ input.leaves) built := by
  obtain ⟨parent, bytes, count, represents, root⟩ := rep
  have decoded : input.frontier = parent := Except.ok.inj (bound.symm.trans (Codec.decode_iff.mpr bytes))
  subst parent
  let merge := referenceMerge sinsemilla
  let empty := Plan.eval (combine sinsemilla) emptyRoots
  have emptyCorrect : empty.Correct merge uncommitted := emptyRoots_correct sinsemilla
  have parentRoot : encodeBase (Plan.eval (combine sinsemilla)
      (input.frontier.root (Site.parent input.pool (input.frontier.count - 1)) empty)) = input.parent.root := by
    rw [← eval_referenceMerge, Represents.eval_root represents _ empty emptyCorrect, root]
  cases leaves : input.leaves with
  | nil =>
    have same : input.parent = built := by simpa [buildPool, empty, leaves, parentRoot] using success
    simpa [leaves, ← same] using (show TreeRepresents sinsemilla old input.parent from
      ⟨input.frontier, bytes, count, represents, root⟩)
  | cons leaf rest =>
    cases appended : Plan.eval (combine sinsemilla) (appendMany (Site.append input.pool) input.frontier input.leaves) with
    | none =>
      rw [leaves] at appended
      simp [buildPool, empty, parentRoot, leaves, appended] at success
    | some next =>
      have same : (⟨encodeBase (Plan.eval (combine sinsemilla)
          (next.root (Site.next input.pool (next.count - 1)) empty)), Codec.encode next, next.count⟩ : TreeState) = built := by
        have step := leaves ▸ appended
        simpa [buildPool, empty, parentRoot, leaves, step] using success
      have advanced := (appendMany_represents (Site.append input.pool) represents
        (by simpa only [eval_referenceMerge] using appended)).1
      rw [leaves] at advanced
      refine ⟨next, by rw [← same]; exact Codec.encode_format next,
        by rw [← same]; exact advanced.length.symm, advanced, ?_⟩
      rw [← same]
      change encodeBase (Plan.eval (combine sinsemilla)
        (next.root (Site.next input.pool (next.count - 1)) empty)) = _
      rw [← eval_referenceMerge, Represents.eval_root advanced _ empty emptyCorrect]

/-- Covers the successful and early-error paths. No hashing work depends on
the number of historical leaves represented by the parent frontier. -/
theorem buildPool_cost (sinsemilla : Sinsemilla) (empty : EmptyRoots Node depth) (input : Input) :
    Plan.cost (combine sinsemilla) (buildPool empty input) ≤ depth * (2 + input.leaves.length) := by
  have parent := Frontier.root_cost (combine sinsemilla)
    (Site.parent input.pool (input.frontier.count - 1)) empty input.frontier
  have append := appendMany_cost (combine sinsemilla) (Site.append input.pool) input.frontier input.leaves
  rw [Nat.mul_comm input.leaves.length] at append
  simp only [buildPool, Plan.cost_bind, Nat.mul_add]
  split
  · simp only [Plan.cost_pure]
    omega
  · split
    · simp only [Plan.cost_pure]
      omega
    · simp only [Plan.cost_bind]
      split
      · simp only [Plan.cost_pure]
        omega
      · rename_i next _
        have root := Frontier.root_cost (combine sinsemilla) (Site.next input.pool (next.count - 1)) empty next
        simp only [Plan.cost_bind, Plan.cost_pure, Nat.add_zero]
        omega

def leavesOf (input : Option Input) : Nat := input.elim 0 (·.leaves.length)

private theorem usePool_cost (sinsemilla : Sinsemilla) (empty : EmptyRoots Node depth)
    (native : TreeState) (input : Option Input) :
    Plan.cost (combine sinsemilla) (usePool empty native input) ≤ depth * (2 + leavesOf input) := by
  cases input with
  | none => simp [usePool, leavesOf]
  | some input => exact buildPool_cost sinsemilla empty input

theorem plan_cost (sinsemilla : Sinsemilla) (inputs : Inputs) (native : Completion) :
    Plan.cost (combine sinsemilla) (plan inputs native) ≤
      depth * (5 + leavesOf inputs.orchard + leavesOf inputs.ironwood) := by
  have initial : Plan.cost (combine sinsemilla) emptyRoots = depth := EmptyRoots.build_cost _ _ _ _ _
  have orchard := usePool_cost sinsemilla (Plan.eval (combine sinsemilla) emptyRoots) native.orchard inputs.orchard
  have ironwood := usePool_cost sinsemilla (Plan.eval (combine sinsemilla) emptyRoots) native.ironwood inputs.ironwood
  simp only [Nat.mul_add] at orchard ironwood
  simp only [plan, Nat.mul_add]
  split
  · simp only [Plan.cost_pure, Nat.zero_le]
  · simp only [Plan.cost_bind, initial]
    split
    · simp only [Plan.cost_pure]
      omega
    · simp only [Plan.cost_bind]
      split
      · simp only [Plan.cost_pure]
        omega
      · simp only [Plan.cost_bind]
        split <;> simp only [Plan.cost_pure] <;> omega

end Zcash.Validation.Historical.NoteTreeValidation
