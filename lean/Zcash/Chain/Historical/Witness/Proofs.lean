module

public import Zcash.Chain.Historical.Witness.PathProofs
public import Zcash.Chain.Historical.Witness.Retained
public import Zcash.Chain.Historical.Witness.ObserverProofs

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Primitives.Historical UtxoProvenance ShieldedHistory ShieldedEvents
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.NoteTree (Node Sinsemilla capacity depth uncommitted referenceMerge)
open Zcash.Pools.Orchard.Statement (encodeBase)
open NoteTreeValidation (InitialRootAgreement)
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- The selected deployment and exact complete originals are fixed by a checked
branch, not by a supplied map or root. The same interpretation is required
for every step. This carries the existing staged resource and truth premises. -/
structure Accepted (p : Branch.Interpreters) (scope : Scope p.sinsemilla) (state : State) : Prop where
  deployment : scope.profile = state.profile
  history : FixedNoteHistory p.sha p.blake p.sinsemilla scope.blocks state

variable {p : Branch.Interpreters} {c : Branch.Controller} {pool : Pool} {owner : Nat}
  {scope : Scope p.sinsemilla} {state : State} {i : Nat} {t : Tracked p.sinsemilla}

theorem accepted_current {path : Branch.Path} (history : Branch.Certified p path) (pool : Pool) :
    Accepted p (current p.sinsemilla pool path) path.state := ⟨rfl, history.note⟩

/-- Current roots are registered even when an unsupported transition keeps
a dormant pool untouched. The proof does not choose a cut by finding a key. -/
private theorem registration_invariant {sha hash xs}
    (history : SourceHistory sha hash xs state) (pool : Pool) :
    validDeployment state.profile = true ∧
    (poolState pool state).current.root ∈ anchorValues pool state.profile.consensus xs := by
  induction history with
  | @genesis _ _ genesis source =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, o, i, _⟩ := source.2.2.2.2.2.2.2
    have same : poolState pool genesis = emptyOrchardState := by cases pool <;> assumption
    exact ⟨by rw [source.1]; exact source.2.2.2.2.2.2.1, by simp [same, anchorValues]⟩
  | @step xs before raw time after projection receipts _ _ transition ih =>
    obtain ⟨prepared, step⟩ := transition
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, effects, _⟩ := step.completion
    have profile : after.profile = before.profile := effects.1.trans (congrArg State.profile step.binding.1)
    have root : poolRoot pool (PoolRoots.ofState after) = (poolState pool after).current.root := by
      cases pool <;> rfl
    rw [profile]
    refine ⟨ih.1, ?_⟩
    cases active : supported pool prepared.era with
    | true => simp [anchorValues, registration, step.admission.eraSelected, active, root]
    | false =>
      have same : poolState pool after = poolState pool before := by
        simpa [active] using pool_lifecycle step pool
      have old := ih.2
      simp only [anchorValues, List.mem_cons] at old
      rw [same, anchorValues, List.filterMap_append, List.mem_cons, List.mem_append]
      exact old.imp_right Or.inl

theorem Accepted.coordinates (accepted : Accepted p scope state) :
    validDeployment scope.profile = true ∧ scope.cut = state.height ∧ CheckedHistory.Chronological scope.blocks := by
  have source := accepted.history.mixed.sourceShieldedHistory
  rw [accepted.deployment]
  exact ⟨(registration_invariant source scope.pool).1, source.chronological⟩

theorem Accepted.bound (accepted : Accepted p scope state) :
    (events scope.pool scope.blocks).length ≤ capacity depth := by
  have source := accepted.history.mixed.sourceShieldedHistory
  have bound := source.capacity scope.pool
  rwa [(source.inventory scope.pool).leafCount, commitments, List.length_map] at bound

/-- With complete retained originals there is no further oracle for missing
siblings. Capacity and index bounds are independent of successful execution. -/
theorem Accepted.track_iff (accepted : Accepted p scope state) (initial : InitialRootAgreement p.sinsemilla) :
    (∃ t, track scope i = some t) ↔ i < (events scope.pool scope.blocks).length := by
  constructor
  · rintro ⟨t, issued⟩
    exact (List.getElem?_eq_some_iff.mp (Witness.track_iff.mp issued).2.2.1).1
  · intro valid
    obtain ⟨_, encoded, _⟩ := accepted.history.checkedTrees initial scope.pool
    exact track_complete encoded ⟨valid, accepted.bound⟩

/-- The source leaf, its canonical path, the registered anchor and the
original wire row all refer to the same event. No injectivity is used. -/
theorem Accepted.inclusion (accepted : Accepted p scope state) (initial : InitialRootAgreement p.sinsemilla)
    (issued : track scope i = some t) :
    t.scope = scope ∧ Canonical scope i t.witness ∧
    encodeBase t.witness.path.root = (poolState scope.pool state).current.root ∧
    (poolState scope.pool state).anchors[encodeBase t.witness.path.root]? = some (encodeBase t.witness.path.root) ∧
    ∃ hit : Counterexample scope.pool scope.blocks 0 scope.cut t.witness.event.action.nullifier,
      hit.event = t.witness.event ∧ hit.event.height = hit.blockIndex + 1 := by
  obtain ⟨same, _, ok⟩ := Witness.track_iff.mp issued
  obtain ⟨leaves, encoded, _, _, _, _, root⟩ := accepted.history.checkedTrees initial scope.pool
  obtain ⟨original, source, incl⟩ := ok.2.2
  have unique := Option.some.inj (((decode_iff _ _).mpr source).symm.trans ((decode_iff _ _).mpr encoded))
  subst original
  have agree := incl.root
  have eq := (congrArg encodeBase agree).trans root.symm
  have source := accepted.history.mixed.sourceShieldedHistory
  obtain ⟨hit, event⟩ := ok.origin
  refine ⟨same, ok, eq, ?_, hit, event, (hit.sourceReadback source).1⟩
  rw [eq, (source.inventory scope.pool).anchors.contains_iff]
  exact (registration_invariant source scope.pool).2

/-- An eligible past anchor need not be refreshed to the latest root. -/
theorem Accepted.historicalAnchor {later : Scope p.sinsemilla} {tip : State}
    (accepted : Accepted p scope state) (active : Accepted p later tip)
    (ancestry : Shared scope later scope.cut) (initial : InitialRootAgreement p.sinsemilla)
    (issued : track scope i = some t) :
    (poolState later.pool tip).anchors[encodeBase t.witness.path.root]? = some (encodeBase t.witness.path.root) := by
  have inv := (active.history.mixed.shieldedInventories later.pool).anchors
  rw [inv.contains_iff, ← active.deployment, ← ancestry.1, ← ancestry.2.1,
    accepted.deployment, (accepted.inclusion initial issued).2.2.1]
  have prefixEq : scope.blocks = later.blocks.take scope.cut := by simpa [Scope.cut] using ancestry.2.2.2.2
  have old := (registration_invariant accepted.history.mixed.sourceShieldedHistory scope.pool).2
  rw [prefixEq] at old
  rw [← List.take_append_drop scope.cut later.blocks, anchorValues, List.filterMap_append,
    List.mem_cons, List.mem_append]
  rw [anchorValues, List.mem_cons] at old
  exact old.imp_right Or.inl

/-- The newly checked Action occupies its owning pool's next global position.
The authorization/anchor/freshness readback still concerns that same Action;
this statement does not turn a circuit witness into validator membership. -/
theorem action_path {parent : Branch.Path} {issued input result}
    (history : Branch.Certified p parent)
    (edge : Branch.Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, input, parent.state, result⟩)
    (initial : InitialRootAgreement p.sinsemilla) (pool : Pool)
    {txIndex actionIndex : Nat} {tx : Transaction} {bundle : Historical.Bundle} {action : Historical.Action}
    (atTx : result.commitments.projection.block.transactions[txIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action) :
    let next : Branch.Path := ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩
    let scope := current p.sinsemilla pool next
    let index := (events pool (Branch.occurrences parent)).length + candidatePosition pool
      (parent.state.height + 1) result.commitments.projection.block txIndex actionIndex
    ActionHistoryAt p.sha p.blake (Branch.occurrences parent) parent.state input.raw result pool
      txIndex actionIndex tx bundle action ∧
    ∃ t, track scope index = some t ∧ t.witness.event = ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩ ∧
      Canonical scope index t.witness ∧ encodeBase t.witness.path.root = (poolState pool result.after).current.root ∧
      (poolState pool result.after).anchors[encodeBase t.witness.path.root]? = some (encodeBase t.witness.path.root) := by
  intro next target index
  have accepted := accepted_current (p := p) (path := next) (.step history edge) pool
  have event : (events target.pool target.blocks)[index]? =
      some ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩ := by
    have split : events target.pool target.blocks = events pool (Branch.occurrences parent) ++
        blockEvents pool (parent.state.height + 1) result.commitments.projection.block := by
      simp [target, current, next, Branch.occurrences, Branch.occurrence, events, List.flatMap_append]
    unfold index candidatePosition
    rw [split, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      blockEvents_at pool _ _ atTx selected atAction]
  obtain ⟨tracked, made⟩ := (accepted.track_iff initial).mpr (List.getElem?_eq_some_iff.mp event).1
  obtain ⟨_, canonical, root, anchor, _⟩ := accepted.inclusion initial made
  exact ⟨edge.note.observation.shieldedActionAt history.mixed pool atTx selected atAction,
    tracked, made, Option.some.inj (canonical.1.symm.trans event), canonical, root, anchor⟩

/-- Refresh against an actual successful checked edge. No API accepts the
claimed cmx list of an unrelated transaction as this update's evidence. -/
theorem update_checked {parent : Branch.Path} {issued input result}
    (history : Branch.Certified p parent)
    (edge : Branch.Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, input, parent.state, result⟩)
    (initial : InitialRootAgreement p.sinsemilla)
    (made : track (current p.sinsemilla pool parent) i = some t) :
    let e : Branch.Edge := ⟨issued, input, parent.state, result⟩
    let child : Branch.Path := ⟨result.after, e :: parent.records⟩
    ∃ updated, t.update [Branch.occurrence e] = some updated ∧
      track (current p.sinsemilla pool child) i = some updated ∧
      updated.witness.event = t.witness.event ∧ updated.witness.path.index = i ∧
      encodeBase updated.witness.path.root = (poolState pool result.after).current.root := by
  intro e child
  have registered := accepted_current (p := p) (path := child) (.step history edge) pool
  have more : Branch.occurrences child = Branch.occurrences parent ++ [Branch.occurrence e] := by
    simp [child, Branch.occurrences]
  have same := (Branch.journal_of_source edge.source).profile_preserved
  have transition : current p.sinsemilla pool child =
      { current p.sinsemilla pool parent with blocks := Branch.occurrences parent ++ [Branch.occurrence e] } := by
    change result.after.profile = parent.state.profile at same
    simp only [current, child, same, Branch.occurrences, List.reverse_cons, List.map_append, List.map_singleton]
  have found := (Witness.track_iff.mp made).2.2.1
  have strict := (List.getElem?_eq_some_iff.mp found).1
  have grows : events pool (Branch.occurrences child) =
      events pool (Branch.occurrences parent) ++ events pool [Branch.occurrence e] := by
    simp [more, events, List.flatMap_append]
  change i < (events pool (Branch.occurrences parent)).length at strict
  obtain ⟨updated, resultEq⟩ := (registered.track_iff (i := i) initial).mpr (by
    change i < (events pool (Branch.occurrences child)).length
    rw [grows, List.length_append]; omega)
  obtain ⟨_, ok, root, _⟩ := registered.inclusion initial resultEq
  obtain ⟨_, _, path⟩ := ok.2.2
  refine ⟨updated, ?_, resultEq, ?_, path.index, root⟩
  · rw [update_eq_track made, ← resultEq, transition]; rfl
  · have atNew := ok.1
    change (events pool (Branch.occurrences child))[i]? = some updated.witness.event at atNew
    rw [grows, List.getElem?_append_left strict] at atNew
    exact Option.some.inj (atNew.symm.trans found)

/-- Iterating the actual one-block pushes from genesis yields exactly the
single-build source snapshot (including failures). -/
theorem reconstruct_eq_rebuild (s : Sinsemilla) (pool : Pool) (xs : List AcceptedOccurrence) :
    Observer.reconstruct (seed s) (push s pool) xs = rebuild s pool xs := by
  have go (extra prior : List AcceptedOccurrence) :
      ((rebuild s pool prior).bind fun tree => extra.foldlM (push s pool) tree) =
        rebuild s pool (prior ++ extra) := by
    induction extra generalizing prior with
    | nil => simp
    | cons x xs ih =>
      have eq := ih (prior ++ [x])
      rw [← rebuild_append s pool prior [x], List.append_assoc, List.singleton_append] at eq
      rw [← eq]
      cases rebuild s pool prior <;> rfl
  simpa [Observer.reconstruct, seed, rebuild, commitments, events] using go xs []

theorem retain_available (history : Branch.Certified p c.active) (initial : InitialRootAgreement p.sinsemilla)
    (pool : Pool) (owner : Nat) : ∃ store, retain p.sinsemilla pool owner c = some store := by
  obtain ⟨leaves, encoded, _⟩ := history.note.checkedTrees initial pool
  have bound := (accepted_current history pool).bound
  have count : leaves.length = (events pool (Branch.occurrences c.active)).length := by
    simpa [commitments] using congrArg List.length encoded
  obtain ⟨tree, made⟩ := (NoteTree.Witness.build_exists_iff (referenceMerge p.sinsemilla) uncommitted depth leaves).2
    (by rw [count]; exact bound)
  rw [← Option.isSome_iff_exists, retain, Observer.build_available_iff, reconstruct_eq_rebuild,
    rebuild_iff.mpr ⟨leaves, encoded, made⟩]
  rfl

/-- Selecting a retained cut supplies provenance, the correct profile and
the exact cache, not a caller premise about the selected snapshot. -/
theorem view_at_cut (history : Branch.Certified p c.active)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    {k : Nat} (within : k ≤ c.active.records.length) :
    ∃ v state, view store k = some v ∧ Accepted p v.scope state ∧ v.scope.cut = k ∧
      v.scope.pool = pool ∧ v.scope.blocks = (Branch.occurrences c.active).take k ∧
      rebuild p.sinsemilla pool v.scope.blocks = some v.tree ∧ ∀ i, v.atPosition i = track v.scope i := by
  obtain ⟨base, _, tree, cert, _, height, profile, originals, selected, replay⟩ :=
    Observer.select_certified history exact within
  rw [reconstruct_eq_rebuild] at replay
  let source := current p.sinsemilla pool base
  have eq : (current p.sinsemilla pool c.active).select k = some source := by
    have cut : (current p.sinsemilla pool c.active).cut = c.active.records.length := by
      simp [Scope.cut, current, Branch.occurrences]
    rw [Scope.select, cut, ite_eq_left within]
    simp only [source, current, profile, originals]
  refine ⟨⟨source, tree⟩, base.state, by simp [view, selected, eq], accepted_current cert pool,
    by simp [source, current, Scope.cut, Branch.occurrences, height], rfl, originals, replay, ?_⟩
  intro j
  simp only [View.atPosition, track, source, current, replay, bind, Option.bind_some]

/-- The same fixed interpretation and exact ancestors justify the snapshot
after publication. Even an unsuccessful replacement retires the old handle. -/
theorem follow_published {check : Branch.Checker Id} (sound : Branch.Refines p check)
    (history : Branch.Certified p c.active) (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    (keys : List Branch.Handle) (blocks : List Branch.Candidate) :
    let result := Branch.switchM check c keys blocks
    Branch.Certified p result.published.active ∧
      ∃ next, Observer.follow store keys result = some next ∧ Observer.Exact next ∧
        ∀ k, liveView next (Observer.liveHandle store k) = none := by
  intro result
  have certified : Branch.Certified p result.published.active := by
    by_cases ok : (Branch.switchM check c keys blocks).failure = none
    · exact (Branch.switch_success sound history ok).1
    · unfold result; rw [Branch.atomic_failure ok]; exact history
  obtain ⟨next, made⟩ := retain_available (c := result.published) certified initial pool owner
  refine ⟨certified, next, (Observer.follow_switch sound history exact keys blocks).trans made,
    Observer.build_eq_some_iff.mp made, ?_⟩
  intro k
  have retired : c.generation ≠ result.published.generation := Nat.ne_of_lt (Branch.switch_fresh check c keys blocks)
  simp [liveView, Observer.live, Observer.liveHandle, retired]

theorem transport_available {s : Sinsemilla} {left right : Scope s} {a b key}
    (cert : Certificate left.pool left.blocks a b key) :
    (transport left right cert).isSome = true ↔ Shared left right b := by
  unfold transport
  split <;> simp_all

/-- Derive the exact prefix identity needed for certificate transport across
a real replacement. Suffixes require a new query unless separately justified. -/
theorem shared_after_switch {check : Branch.Checker Id} (sound : Branch.Refines p check)
    (history : Branch.Certified p c.active) {keys blocks}
    (success : (Branch.switchM check c keys blocks).failure = none)
    {k : Nat} (within : k ≤ c.active.records.length - keys.length) (pool : Pool) :
    Shared (current p.sinsemilla pool c.active)
      (current p.sinsemilla pool (Branch.switchM check c keys blocks).published.active) k := by
  obtain ⟨base, _, _, height, profile, newProfile, old, fresh⟩ := Observer.switch_shared_prefix sound history success
  rw [← height] at within
  have lengths := congrArg List.length fresh
  rw [List.length_take] at lengths
  have count : (Branch.occurrences base).length = base.records.length := by simp [Branch.occurrences]
  refine ⟨profile.symm.trans newProfile, rfl, ?_, ?_, ?_⟩
  · simp [current, Scope.cut, Branch.occurrences]; omega
  · change k ≤ (Branch.occurrences _).length; omega
  · have eq := congrArg (List.take k) (old.trans fresh.symm)
    simpa only [current, List.take_take, Nat.min_eq_left within] using eq

end Zcash.Chain.Historical.Witness
