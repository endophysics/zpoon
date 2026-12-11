import Zcash.Validation.Historical.NoteTreeValidationProofs

namespace Zcash.Validation.Historical.NoteTreeValidation

open Zcash.Pools.Orchard.NoteTree
open Zcash.Pools.Orchard.Statement (encodeBase)
set_option maxHeartbeats 2000000

open NoteTreeStaged (Program Site PositionsBounded)

private theorem bounded_bind (s : Sinsemilla) (p : Program α) (f : α → Program β)
    (hp : PositionsBounded s p) (hf : PositionsBounded s (f (Plan.eval (combine s) p))) :
    PositionsBounded s (p >>= f) := by
  induction p with
  | done a => exact hf
  | call r k ih => exact ⟨hp.1, ih _ hp.2 hf⟩

private theorem bounded_request (s : Sinsemilla) (role : Site) (level : Level) (a b : Node)
    (h : role.position < capacity depth) : PositionsBounded s (Plan.request role level a b) :=
  ⟨h, trivial⟩

private theorem bounded_empty (s : Sinsemilla) (h : Nat) (bound : h ≤ depth) :
    PositionsBounded s (EmptyRoots.build Site.empty uncommitted h bound) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    apply bounded_bind s _ _ (ih (by omega))
    apply bounded_bind s
    · exact bounded_request s _ _ _ _ (by simp [Site.position, capacity, depth])
    · trivial

private theorem bounded_tipRoot (s : Sinsemilla) (role : Site) (pos : role.position < capacity depth)
    (tip : Tip Node h) (bound : h ≤ depth) (empty : EmptyRoots Node h) :
    PositionsBounded s (tip.root role bound empty) := by
  induction tip with
  | leaf => trivial
  | left child ih =>
    cases empty with
    | fork _ rest =>
      apply bounded_bind s _ _ (ih (by omega) rest)
      exact bounded_request s _ _ _ _ pos
  | right _ child ih =>
    cases empty with
    | fork _ rest =>
      apply bounded_bind s _ _ (ih (by omega) rest)
      exact bounded_request s _ _ _ _ pos

private theorem bounded_root (s : Sinsemilla) (role : Site) (pos : role.position < capacity depth)
    (tree : Frontier Node depth) (empty : EmptyRoots Node depth) :
    PositionsBounded s (tree.root role empty) := by
  cases tree with
  | none => trivial
  | some tip => exact bounded_tipRoot s role pos tip _ empty

private theorem bounded_push (s : Sinsemilla) (role : Site) (pos : role.position < capacity depth)
    (value : Node) (tip : Tip Node h) (bound : h ≤ depth) :
    PositionsBounded s (tip.push role value bound) := by
  induction tip with
  | leaf => trivial
  | left child ih =>
    apply bounded_bind s _ _ (ih (by omega))
    split <;> trivial
  | right _ child ih =>
    apply bounded_bind s _ _ (ih (by omega))
    split
    · apply bounded_bind s
      · exact bounded_request s _ _ _ _ pos
      · trivial
    · trivial

private theorem bounded_unchecked (s : Sinsemilla) (role : Site) (pos : role.position < capacity depth)
    (tree : Frontier Node depth) (value : Node) :
    PositionsBounded s (appendUnchecked role tree value) := by
  cases tree with
  | none => trivial
  | some tip =>
    apply bounded_bind s _ _ (bounded_push s role pos value tip _)
    split <;> trivial

private theorem bounded_steps (s : Sinsemilla) (pool : NoteTreeOccurrences.Pool) (position : Nat)
    (tree : Frontier Node depth) (leaves : List Node)
    (bound : position + leaves.length ≤ capacity depth) :
    PositionsBounded s (appendSteps (Site.append pool) position tree leaves) := by
  induction leaves generalizing tree position with
  | nil => trivial
  | cons value rest ih =>
    apply bounded_bind s _ _ (bounded_unchecked s _ (by simp [Site.position] ; simp at bound; omega) tree value)
    split
    · trivial
    · apply ih
      simp at bound ⊢
      omega

private theorem bounded_many (s : Sinsemilla) (input : Input)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth) :
    PositionsBounded s (appendMany (Site.append input.pool) input.frontier input.leaves) := by
  simp only [appendMany, bound, ↓reduceIte]
  exact bounded_steps s input.pool input.frontier.count input.frontier input.leaves bound

private theorem bounded_pool (s : Sinsemilla) (empty : EmptyRoots Node depth) (input : Input)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth) :
    PositionsBounded s (buildPool empty input) := by
  apply bounded_bind s _ _ (bounded_root s _ (by
    simp only [Site.position]; have h := input.frontier.count_le; have p := capacity_pos depth; omega) _ _)
  split
  · trivial
  · split
    · trivial
    · apply bounded_bind s _ _ (bounded_many s input bound)
      split
      · trivial
      · rename_i next _
        apply bounded_bind s _ _ (bounded_root s _ (by
          simp only [Site.position]; have h := next.count_le; have p := capacity_pos depth; omega) _ _)
        trivial

def leafCount (input : Option Input) : Nat := input.elim 0 (·.leaves.length)

private theorem bounded_use (s : Sinsemilla) (empty : EmptyRoots Node depth) (native : TreeState)
    (input : Option Input) (bound : ∀ i, input = some i → i.frontier.count + i.leaves.length ≤ capacity depth) :
    PositionsBounded s (usePool empty native input) := by
  cases input with
  | none => trivial
  | some i => exact bounded_pool s empty i (bound i rfl)

/-- The actual production plan issues only representable positions, including
full-tree empty appends. The capacity premise is inclusive. -/
theorem plan_positions (s : Sinsemilla) (inputs : Inputs) (native : Completion)
    (orchard : ∀ i, inputs.orchard = some i → i.frontier.count + i.leaves.length ≤ capacity depth)
    (ironwood : ∀ i, inputs.ironwood = some i → i.frontier.count + i.leaves.length ≤ capacity depth) :
    PositionsBounded s (plan inputs native) := by
  have emptyBound := bounded_empty s depth (Nat.le_refl depth)
  unfold plan
  split
  · trivial
  · apply bounded_bind s emptyRoots _
    · exact emptyBound
    · split
      · trivial
      · apply bounded_bind s _ _ (bounded_use s _ _ _ orchard)
        split
        · trivial
        · apply bounded_bind s _ _ (bounded_use s _ _ _ ironwood)
          split <;> trivial

/-- Resource and geometry contracts independently discharge the generic ideal
scheduler. `none` from the primitive is its mathematical exceptional value,
not a transport refusal. -/
theorem plan_run_ideal (s : Sinsemilla) (context : NoteTreeStaged.Context)
    (job : context.job < 2 ^ 64) (inputs : Inputs) (native : Completion)
    (orchard : ∀ i, inputs.orchard = some i → i.frontier.count + i.leaves.length ≤ capacity depth)
    (ironwood : ∀ i, inputs.ironwood = some i → i.frontier.count + i.leaves.length ≤ capacity depth)
    (resource : leafCount inputs.orchard + leafCount inputs.ironwood ≤ NoteTreeStaged.maxCommitments) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange s) context (plan inputs native) =
      .ok (Plan.eval (combine s) (plan inputs native)) := by
  apply NoteTreeStaged.run_ideal s context job _ (plan_positions s inputs native orchard ironwood)
  have cost := plan_cost s inputs native
  unfold NoteTreeStaged.maxRounds
  change Plan.cost (combine s) (plan inputs native) ≤
    depth * (5 + leafCount inputs.orchard + leafCount inputs.ironwood) at cost
  exact Nat.le_trans cost (Nat.mul_le_mul_left depth (by omega))

/-- The production preparation resource check is an inclusive bound. -/
theorem prepare_resource {prepared : Prepared} {projection : MixedBlockProjection.Projection}
    {inputs : Inputs} (ok : prepare prepared projection = .ok inputs) :
    prepared.orchardCommitments + prepared.ironwoodCommitments ≤ NoteTreeStaged.maxCommitments := by
  unfold prepare at ok
  split at ok
  · cases ok
  · omega

/-- A separately certified source supplies both geometry and the exact
prepared count; absent pools contribute no commitments to the plan. -/
theorem plan_run_certified (s : Sinsemilla) (context : NoteTreeStaged.Context)
    (job : context.job < 2 ^ 64) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (inputs : Inputs) (native : Completion)
    (orchard : ∀ i, inputs.orchard = some i → InputSource .orchard prepared projection i)
    (ironwood : ∀ i, inputs.ironwood = some i → InputSource .ironwood prepared projection i)
    (resource : prepared.orchardCommitments + prepared.ironwoodCommitments ≤ NoteTreeStaged.maxCommitments) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange s) context (plan inputs native) =
      .ok (Plan.eval (combine s) (plan inputs native)) := by
  apply plan_run_ideal s context job inputs native
    (fun i h => (orchard i h).capacity) (fun i h => (ironwood i h).capacity)
  have a : leafCount inputs.orchard ≤ prepared.orchardCommitments := by
    cases h : inputs.orchard with
    | none => simp [leafCount, h]
    | some i => simpa [leafCount, h, Pool.commitments, (orchard i h).needed]
  have b : leafCount inputs.ironwood ≤ prepared.ironwoodCommitments := by
    cases h : inputs.ironwood with
    | none => simp [leafCount, h]
    | some i => simpa [leafCount, h, Pool.commitments, (ironwood i h).needed]
  omega
/-- Successful production preparation supplies both certified sources and the
resource bound consumed by the ideal scheduler. -/
theorem prepare_run_ideal (s : Sinsemilla) (context : NoteTreeStaged.Context)
    (job : context.job < 2 ^ 64) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (inputs : Inputs) (native : Completion)
    (ok : prepare prepared projection = .ok inputs) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange s) context (plan inputs native) =
      .ok (Plan.eval (combine s) (plan inputs native)) := by
  obtain ⟨a, b⟩ := prepare_pools ok
  apply plan_run_certified s context job prepared projection inputs native _ _ (prepare_resource ok)
  · intro i present
    cases active : Pool.active .orchard prepared with
    | false => simp [preparePool, active, pure, Except.pure] at a; rw [← a] at present; cases present
    | true =>
      obtain ⟨launched, same, source⟩ := preparePool_active a active
      rw [present] at same
      cases same
      exact source
  · intro i present
    cases active : Pool.active .ironwood prepared with
    | false => simp [preparePool, active, pure, Except.pure] at b; rw [← b] at present; cases present
    | true =>
      obtain ⟨launched, same, source⟩ := preparePool_active b active
      rw [present] at same
      cases same
      exact source


/-- In the supported inclusive geometry, parent representation and canonical
decoding suffice for the construction of each active pool. -/
theorem buildPool_exists (s : Sinsemilla) (input : Input) (old : List Node)
    (rep : TreeRepresents s old input.parent)
    (format : Codec.Format input.parent.frontier input.frontier)
    (bound : input.frontier.count + input.leaves.length ≤ capacity depth) :
    ∃ built, Plan.eval (combine s) (buildPool (Plan.eval (combine s) emptyRoots) input) = .ok built ∧
      TreeRepresents s (old ++ input.leaves) built := by
  obtain ⟨parent, bytes, count, represents, root⟩ := rep
  have same : input.frontier = parent :=
    Except.ok.inj ((Codec.decode_iff.mpr format).symm.trans (Codec.decode_iff.mpr bytes))
  subst parent
  let empty := Plan.eval (combine s) emptyRoots
  have parentRoot : encodeBase (Plan.eval (combine s)
      (input.frontier.root (Site.parent input.pool (input.frontier.count - 1)) empty)) = input.parent.root := by
    rw [← eval_referenceMerge, Represents.eval_root represents _ empty (emptyRoots_correct s), root]
  obtain ⟨next, appended, _⟩ :=
    (appendMany_exists_iff (combine s) (Site.append input.pool) input.frontier input.leaves).mpr bound
  have success : ∃ built, Plan.eval (combine s) (buildPool empty input) = .ok built := by
    cases leaves : input.leaves with
    | nil => exact ⟨input.parent, by simp [buildPool, parentRoot, leaves]⟩
    | cons leaf rest =>
      refine ⟨⟨encodeBase (Plan.eval (combine s)
        (next.root (Site.next input.pool (next.count - 1)) empty)), Codec.encode next, next.count⟩, ?_⟩
      have step : Plan.eval (combine s) (appendMany (Site.append input.pool)
          input.frontier (leaf :: rest)) = some next := by simpa [leaves] using appended
      simp [buildPool, parentRoot, leaves, step]
  obtain ⟨built, ok⟩ := success
  refine ⟨built, ok, buildPool_represents ?_ (Codec.decode_iff.mpr format) ok⟩
  exact ⟨input.frontier, bytes, count, represents, root⟩

private theorem usePool_agrees (s : Sinsemilla) (input : Option Input) (native : TreeState)
    (geometry : ∀ i, input = some i → Codec.Format i.parent.frontier i.frontier ∧
      i.frontier.count + i.leaves.length ≤ capacity depth)
    (provider : ∀ i, input = some i → ∃ old, TreeRepresents s old i.parent ∧
      ∀ built, TreeRepresents s (old ++ i.leaves) built → native = built) :
    Plan.eval (combine s) (usePool (Plan.eval (combine s) emptyRoots) native input) = .ok native := by
  cases input with
  | none => rfl
  | some i =>
    obtain ⟨format, bound⟩ := geometry i rfl
    obtain ⟨old, rep, agreement⟩ := provider i rfl
    obtain ⟨built, ok, represented⟩ := buildPool_exists s i old rep format bound
    have same := agreement built represented
    simpa [usePool, same] using ok

/-- Agreement is stated against represented mathematical trees, not a
successful result from the production plan. It includes all tree-state bytes
and count, and makes no claim that a native provider responds. -/
theorem plan_construct (s : Sinsemilla) (inputs : Inputs) (native : Completion)
    (initial : InitialRootAgreement s)
    (orchardGeometry : ∀ i, inputs.orchard = some i → Codec.Format i.parent.frontier i.frontier ∧
      i.frontier.count + i.leaves.length ≤ capacity depth)
    (ironwoodGeometry : ∀ i, inputs.ironwood = some i → Codec.Format i.parent.frontier i.frontier ∧
      i.frontier.count + i.leaves.length ≤ capacity depth)
    (orchardProvider : ∀ i, inputs.orchard = some i → ∃ old, TreeRepresents s old i.parent ∧
      ∀ built, TreeRepresents s (old ++ i.leaves) built → native.orchard = built)
    (ironwoodProvider : ∀ i, inputs.ironwood = some i → ∃ old, TreeRepresents s old i.parent ∧
      ∀ built, TreeRepresents s (old ++ i.leaves) built → native.ironwood = built) :
    Plan.eval (combine s) (plan inputs native) = .ok native := by
  have root : encodeBase (Plan.eval (combine s) emptyRoots).root =
      Zcash.Pools.Orchard.Historical.emptyRoot := by
    rw [(emptyRoots_correct s).root]
    exact initial
  have a := usePool_agrees s inputs.orchard native.orchard orchardGeometry orchardProvider
  have b := usePool_agrees s inputs.ironwood native.ironwood ironwoodGeometry ironwoodProvider
  by_cases absent : inputs.orchard.isNone && inputs.ironwood.isNone
  · simp [plan, absent]
  · simp [plan, absent, root, a, b, compareTrees]
/-- Conditional supported-domain construction through the actual staged
plan. The outer success is scheduler transport; the inner success is tree
construction and exact redundant comparison. -/
theorem run_construct_certified (s : Sinsemilla) (context : NoteTreeStaged.Context)
    (job : context.job < 2 ^ 64) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (inputs : Inputs) (native : Completion)
    (initial : InitialRootAgreement s)
    (orchard : ∀ i, inputs.orchard = some i → InputSource .orchard prepared projection i)
    (ironwood : ∀ i, inputs.ironwood = some i → InputSource .ironwood prepared projection i)
    (resource : prepared.orchardCommitments + prepared.ironwoodCommitments ≤ NoteTreeStaged.maxCommitments)
    (orchardProvider : ∀ i, inputs.orchard = some i → ∃ old, TreeRepresents s old i.parent ∧
      ∀ built, TreeRepresents s (old ++ i.leaves) built → native.orchard = built)
    (ironwoodProvider : ∀ i, inputs.ironwood = some i → ∃ old, TreeRepresents s old i.parent ∧
      ∀ built, TreeRepresents s (old ++ i.leaves) built → native.ironwood = built) :
    NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange s) context (plan inputs native) =
      .ok (.ok native) := by
  rw [plan_run_certified s context job prepared projection inputs native orchard ironwood resource]
  rw [plan_construct s inputs native initial
    (fun i h => ⟨(orchard i h).format, (orchard i h).capacity⟩)
    (fun i h => ⟨(ironwood i h).format, (ironwood i h).capacity⟩)
    orchardProvider ironwoodProvider]



end Zcash.Validation.Historical.NoteTreeValidation
