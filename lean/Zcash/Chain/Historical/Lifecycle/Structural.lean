module

public import Zcash.Chain.Historical.Witness.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Types Zcash.Validation.Historical Zcash.Validation.Historical.UtxoProvenance
open Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard
open ActionAuthorization (Pool)
open CheckedHistory (PoolRoots)
open NoteTreeValidation (InitialRootAgreement)
open ShieldedHistory ShieldedInventory ShieldedEvents

/-- An eligible root is either the prescribed initial root or the registration
of the last original at this positive cut. In particular equal roots at
separate eligible cuts do not identify their source occurrences. -/
def AnchorPolicy (parent : Branch.Path) (pool : Pool) (anchor : Hash32) (k : Nat) : Prop :=
  (k = 0 ∧ anchor = emptyOrchardState.current.root) ∨
    ∃ i occurrence, k = i + 1 ∧ ((Branch.occurrences parent).take k)[i]? = some occurrence ∧
      registration pool parent.state.profile.consensus occurrence = some anchor

/-- A mathematical certificate for one accepted, eligible prefix of the
owning parent. Its root is the actual installed root under the fixed
interpretation. There is no old-note leaf or path premise. -/
structure ParentCut (p : Branch.Interpreters) (parent : Branch.Path) (pool : Pool)
    (anchor : Hash32) (k : Nat) : Prop where
  within : k ≤ parent.records.length
  eligible : AnchorPolicy parent pool anchor k
  accepted : ∃ state,
    Witness.Accepted p ⟨parent.state.profile, pool, (Branch.occurrences parent).take k⟩ state ∧
    CheckedTree p.sinsemilla pool ((Branch.occurrences parent).take k) state ∧
    (poolState pool state).current.root = anchor

variable {p : Branch.Interpreters} {parent : Branch.Path} {pool : Pool} {anchor : Hash32} {k : Nat}

theorem ParentCut.tree (cut : ParentCut p parent pool anchor k) :
    ∃ leaves : List NoteTree.Node,
      leaves.map Statement.encodeBase = commitments pool ((Branch.occurrences parent).take k) ∧
      leaves.length ≤ NoteTree.capacity NoteTree.depth ∧
      Statement.encodeBase (NoteTree.interval (NoteTree.referenceMerge p.sinsemilla)
        NoteTree.uncommitted NoteTree.depth leaves) = anchor := by
  obtain ⟨state, accepted, ⟨leaves, encoded, _, _, count, _, root⟩, installed⟩ := cut.accepted
  have bound := accepted.history.mixed.sourceShieldedHistory.capacity pool
  rw [count] at bound
  exact ⟨leaves, encoded, bound, root.symm.trans installed⟩

private theorem cut_root {blocks state} (history : FixedNoteHistory p.sha p.blake p.sinsemilla blocks state)
    (pool : Pool) : (poolState pool state).current.root =
      (blocks.getLast?.map (fun prior => poolRoot pool prior.roots)).getD emptyOrchardState.current.root := by
  cases history with
  | @genesis profile block receipt state initialized =>
    have origin := initializeGenesis_success_origin profile block receipt state initialized
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := origin.2.2.2.2.2.2.2
    cases pool <;> simp [poolState, orchard, ironwood]
  | step _ _ => cases pool <;> simp [poolState, poolRoot, PoolRoots.ofState]

private theorem AnchorPolicy.lookupRoot (policy : AnchorPolicy parent pool anchor k)
    (within : k ≤ parent.records.length) :
    (((Branch.occurrences parent).take k).getLast?.map (fun prior => poolRoot pool prior.roots)).getD
      emptyOrchardState.current.root = anchor := by
  rcases policy with ⟨rfl, rfl⟩ | ⟨i, occurrence, rfl, found, registered⟩
  · rfl
  · have length : ((Branch.occurrences parent).take (i + 1)).length = i + 1 :=
      List.length_take_of_le (by simpa [Branch.occurrences] using within)
    rw [List.getLast?_eq_getElem?, length, Nat.add_sub_cancel, found]
    unfold registration at registered
    split at registered <;> simp_all

open Witness

/-- Select an eligible cut using the real retained checkpoint and a handle
scoped to the current controller, pool, and owner. No path position has to
be occupied, so genesis and empty-pool checkpoints are available as well. -/
theorem select_parent_cut {c : Branch.Controller} {owner : Nat}
    (history : Branch.Certified p c.active) (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    (within : k ≤ c.active.records.length) (policy : AnchorPolicy c.active pool anchor k) :
    ∃ v, Witness.liveView store (Observer.liveHandle store k) = some v ∧
      v.scope = ⟨c.active.state.profile, pool, (Branch.occurrences c.active).take k⟩ ∧
      Witness.rebuild p.sinsemilla pool v.scope.blocks = some v.tree ∧
      ParentCut p c.active pool anchor k := by
  obtain ⟨base, _, tree, cert, _, _, profile, originals, selected, replay⟩ :=
    Observer.select_certified history exact within
  let scope : Witness.Scope p.sinsemilla := ⟨c.active.state.profile, pool, (Branch.occurrences c.active).take k⟩
  have foundScope : (Witness.current p.sinsemilla pool c.active).select k = some scope := by
    have bound : k ≤ (Witness.current p.sinsemilla pool c.active).cut := by
      simpa [Witness.current, Witness.Scope.cut, Branch.occurrences] using within
    rw [Witness.Scope.select, ite_eq_left bound]
    rfl
  have root := cut_root cert.note pool
  rw [originals, policy.lookupRoot within] at root
  refine ⟨⟨scope, tree⟩, ?_, rfl, ?_, ⟨within, policy, base.state, ?_, ?_, root⟩⟩
  · simp [Witness.liveView, Observer.live_iff, Observer.liveHandle, Witness.view, selected, foundScope]
  · rwa [Witness.reconstruct_eq_rebuild, originals] at replay
  · exact ⟨profile.symm, by simpa only [originals] using cert.note⟩
  · simpa only [originals] using cert.note.checkedTrees initial pool

private theorem policy_of_origin {c : Branch.Controller}
    (origin : anchor = emptyOrchardState.current.root ∨
      ∃ occurrence ∈ Branch.occurrences c.active,
        registration pool c.active.state.profile.consensus occurrence = some anchor) :
    ∃ k, k ≤ c.active.records.length ∧ AnchorPolicy c.active pool anchor k := by
  rcases origin with initial | ⟨occurrence, member, registered⟩
  · exact ⟨0, Nat.zero_le _, .inl ⟨rfl, initial⟩⟩
  · obtain ⟨i, found⟩ := List.getElem?_of_mem member
    have bound := (List.getElem?_eq_some_iff.mp found).1
    refine ⟨i + 1, by simpa [Branch.occurrences] using Nat.succ_le_of_lt bound,
      .inr ⟨i, occurrence, rfl, ?_, registered⟩⟩
    rwa [List.getElem?_take_of_lt (Nat.lt_succ_self _)]

/-- An actual parent anchor lookup can be served by its retained, live view.
The map is not searched for matching roots in a candidate-side suffix. -/
theorem parent_anchor_available {c : Branch.Controller} {owner : Nat}
    (history : Branch.Certified p c.active) (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    (lookup : (poolState pool c.active.state).anchors[anchor]? = some anchor) :
    ∃ k v, Witness.liveView store (Observer.liveHandle store k) = some v ∧
      v.scope = ⟨c.active.state.profile, pool, (Branch.occurrences c.active).take k⟩ ∧
      Witness.rebuild p.sinsemilla pool v.scope.blocks = some v.tree ∧
      ParentCut p c.active pool anchor k := by
  have known := (history.modernAnchorLookup pool anchor).mp lookup
  obtain ⟨k, within, policy⟩ := policy_of_origin (c := c) (by
    simpa [anchorValues, List.mem_filterMap] using known)
  obtain ⟨v, served, scope, replay, cut⟩ := select_parent_cut history initial exact within policy
  exact ⟨k, v, served, scope, replay, cut⟩

/-- The selected fresh insert is made into the actual ordered candidate map.
The suffix starts from the single insertion and ends at the installed map. -/
def Insertion (parent : Branch.Path) (result : MixedBlockValidation.Accepted) (pool : Pool)
    (txIndex actionIndex : Nat) (key : Hash32) : Prop :=
  let height := parent.state.height + 1
  let block := result.commitments.projection.block
  let leading := Witness.precedingCandidate pool height block txIndex actionIndex
  let trailing := (blockEvents pool height block).drop (Witness.candidatePosition pool height block txIndex actionIndex + 1)
  ∃ cut : HashSet,
    SourceFreshEntries (poolState pool parent.state).nullifiers (leading.map (·.action.nullifier)) cut ∧
    Exact cut ((events pool (Branch.occurrences parent) ++ leading).map (·.action.nullifier)) ∧
    cut[key]? = none ∧ (cut.insert key key)[key]? = some key ∧
    SourceFreshEntries (cut.insert key key) (trailing.map (·.action.nullifier)) (poolState pool result.after).nullifiers ∧
    (poolState pool result.after).nullifiers[key]? = some key

/-- One observed Action, with consensus-only effects. The tracked path names
its new output, not the old note to which the circuit witness may refer. -/
structure Structural (p : Branch.Interpreters) (parent : Branch.Path) (issued : Nat)
    (input : Branch.Input) (result : MixedBlockValidation.Accepted) (pool : Pool)
    (txIndex actionIndex : Nat) (tx : Transaction) (bundle : Historical.Bundle) (action : Historical.Action) : Prop where
  atTx : result.commitments.projection.block.transactions[txIndex]? = some tx
  selected : pool.projected tx = some bundle
  atAction : bundle.actions[actionIndex]? = some action
  historyAt : ActionHistoryAt p.sha p.blake (Branch.occurrences parent) parent.state input.raw result pool
    txIndex actionIndex tx bundle action
  anchor : ∃ k, ParentCut p parent pool bundle.anchor k
  parentFresh : Witness.Absent pool (Branch.occurrences parent) 0 (Branch.occurrences parent).length action.nullifier
  precedingFresh : action.nullifier ∉ (Witness.precedingCandidate pool (parent.state.height + 1)
    result.commitments.projection.block txIndex actionIndex).map (·.action.nullifier)
  insertion : Insertion parent result pool txIndex actionIndex action.nullifier
  output :
    let next : Branch.Path := ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩
    let scope := Witness.current p.sinsemilla pool next
    let index := (events pool (Branch.occurrences parent)).length + Witness.candidatePosition pool
      (parent.state.height + 1) result.commitments.projection.block txIndex actionIndex
    ∃ t, Witness.track scope index = some t ∧
      t.witness.event = ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩ ∧
      Witness.Canonical scope index t.witness ∧
      Statement.encodeBase t.witness.path.root = (poolState pool result.after).current.root ∧
      (poolState pool result.after).anchors[Statement.encodeBase t.witness.path.root]? =
        some (Statement.encodeBase t.witness.path.root)
  authorization : ∃ (source : ActionAuthorization.Occurrence) (receipt : Receipt)
      (row : ActionAuthorization.ActionView) (signature : Zcash.Encoding.Fields.Span),
    source.Original result.prepared result.commitments.projection input.raw ∧
    source.pool = pool ∧ source.job.txIndex = txIndex ∧ bundle.valueBalance = source.tail.balance ∧
    (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
    SourceReceiptShape result.prepared source.job receipt ∧
    source.component.actions[actionIndex]? = some row ∧ source.tail.actionSigs[actionIndex]? = some signature ∧
    row.nullifier = action.nullifier ∧ row.cmx = action.commitment ∧ source.tail.anchor = bundle.anchor ∧
    (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -bundle.valueBalance
  accounting : PoolLedger.SourceMixedPoolComposition p.sha p.blake parent.state input.raw input.receivedAt result

private theorem sourceFresh {input : Branch.Input} {result : MixedBlockValidation.Accepted}
    (composition : PoolLedger.SourceMixedPoolComposition p.sha p.blake parent.state input.raw input.receivedAt result)
    (active : supported pool result.prepared.era = true) :
    SourceFreshEntries (poolState pool parent.state).nullifiers
      ((blockEvents pool (parent.state.height + 1) result.commitments.projection.block).map (·.action.nullifier))
      (poolState pool result.after).nullifiers := by
  obtain ⟨completion, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := composition.composition.effects
  have binding := composition.accepted.binding
  have keys := blockEvents_nullifiers pool (parent.state.height + 1) result.commitments.projection.block
  cases pool with
  | orchard =>
    change result.prepared.era.hasOrchard = true at active
    have installed := orchard.installed.2.2
    simp only [active, ite_true] at installed
    simp only [Pool.projected] at keys
    have fresh := orchard.fresh
    rw [orchard.readback.1, binding.1, binding.2.1, ← keys] at fresh
    simpa only [poolState, installed.2.2.2.1] using fresh
  | ironwood =>
    change result.prepared.era.hasIronwood = true at active
    have installed := ironwood.installed.2.2
    simp only [active, ite_true] at installed
    simp only [Pool.projected] at keys
    have fresh := ironwood.fresh
    rw [ironwood.readback.1, binding.1, binding.2.1, ← keys] at fresh
    simpa only [poolState, installed.2.2.2.1] using fresh

/-- All consequences refer to the same original accepted occurrence selected
by `Witness.action_path`. No extraction or binding premise is needed. -/
theorem structural {issued input result}
    (history : Branch.Certified p parent)
    (edge : Branch.Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, input, parent.state, result⟩)
    (initial : InitialRootAgreement p.sinsemilla) (pool : Pool)
    {txIndex actionIndex : Nat} {tx : Transaction} {bundle : Historical.Bundle} {action : Historical.Action}
    (atTx : result.commitments.projection.block.transactions[txIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[actionIndex]? = some action) :
    Structural p parent issued input result pool txIndex actionIndex tx bundle action := by
  obtain ⟨readback, output⟩ := Witness.action_path history edge initial pool atTx selected atAction
  have observation := edge.note.observation
  have composed := (observation.poolComposition history.mixed.poolHistory.1).1
  obtain ⟨source, receipt, original, owner, ordinal, balance, _, paired, shape⟩ :=
    observation.actionAuthorizationOwner history.mixed.poolHistory.1 atTx selected
  have selectedRevision := original.selected.revision
  rw [owner] at selectedRevision
  have active : supported pool result.prepared.era = true := by
    cases pool with
    | orchard =>
      cases era : result.prepared.era <;>
        simp [era, supported, Pool.revision, Era.orchardCircuit, Era.hasOrchard] at selectedRevision ⊢
    | ironwood =>
      change (if result.prepared.era.hasIronwood then some .postNu63 else none) = some source.revision at selectedRevision
      split at selectedRevision <;> simp_all [supported]
  have actionHistory := readback
  obtain ⟨⟨txView, projectionPlan, component, tail, row, atView, planned, _, atComponent, atTail,
    atRow, nullifier, cmx, anchor⟩, ⟨_, _, _, installed⟩, _, origin⟩ := readback
  have sourceTx := original.original
  rw [ordinal] at sourceTx
  have sameTx := planned.trans (Option.some.inj (atView.symm.trans sourceTx))
  have sourceComponent := original.selected.region
  rw [owner] at sourceComponent
  have sameComponent := Option.some.inj
    (atComponent.symm.trans ((component_of_view projectionPlan source.transaction pool sameTx).trans sourceComponent))
  subst component
  have sameTail := Option.some.inj (atTail.symm.trans original.selected.tail)
  subst tail
  have sigBound : actionIndex < source.tail.actionSigs.length := by
    rw [original.signed_and_signatures.2]
    exact (List.getElem?_eq_some_iff.mp atRow).1
  let signature := source.tail.actionSigs[actionIndex]
  have atSignature : source.tail.actionSigs[actionIndex]? = some signature := List.getElem?_eq_getElem sigBound
  let c : Branch.Controller := ⟨parent, issued⟩
  obtain ⟨store, retained⟩ := Witness.retain_available (c := c) history initial pool 0
  have exactStore := Observer.build_eq_some_iff.mp retained
  have lookup := (history.modernAnchorLookup pool bundle.anchor).mpr (by
    simpa [anchorValues, List.mem_filterMap] using origin)
  obtain ⟨k, _, _, _, _, cut⟩ := parent_anchor_available history initial exactStore lookup
  let stream := blockEvents pool (parent.state.height + 1) result.commitments.projection.block
  let localIndex := Witness.candidatePosition pool (parent.state.height + 1)
    result.commitments.projection.block txIndex actionIndex
  let event : ShieldedEvents.Event := ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩
  have atEvent : stream[localIndex]? = some event := blockEvents_at pool _ _ atTx selected atAction
  obtain ⟨within, found⟩ := List.getElem?_eq_some_iff.mp atEvent
  have split : stream.take localIndex ++ event :: stream.drop (localIndex + 1) = stream := by
    rw [← found, ← List.drop_eq_getElem_cons within, List.take_append_drop]
  have fresh := sourceFresh (parent := parent) (input := input) composed active
  change SourceFreshEntries _ (stream.map (·.action.nullifier)) _ at fresh
  rw [← split, List.map_append, List.map_cons] at fresh
  obtain ⟨middle, leading, absent, trailing⟩ := fresh_cut fresh
  have beforeInv := history.mixed.shieldedInventories pool
  have exactMiddle := (fresh_exact_nodup leading beforeInv.nullifiers beforeInv.unique).1
  rw [← List.map_append] at exactMiddle
  have freshKeys := (exactMiddle.absent_iff action.nullifier).mp absent
  rw [List.map_append, List.mem_append] at freshKeys
  have parentFresh : Witness.Absent pool (Branch.occurrences parent) 0
      (Branch.occurrences parent).length action.nullifier := by
    refine ⟨Nat.zero_le _, Nat.le_refl _, ?_⟩
    intro _ occurrence _ _ atBlock prior inBlock same
    exact freshKeys (Or.inl (List.mem_map.mpr ⟨prior,
      List.mem_flatMap.mpr ⟨occurrence, List.mem_of_getElem? atBlock, inBlock⟩, same⟩))
  have inserted : (middle.insert action.nullifier action.nullifier)[action.nullifier]? = some action.nullifier := by
    simp
  have flow : (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -bundle.valueBalance := by
    rw [pool.source_flow PoolEffects.sourceContributions_sound, Zcash.Accounting.PoolEffects.Flow.ofBalance_delta, selected]
    rfl
  exact ⟨atTx, selected, atAction, actionHistory, ⟨k, cut⟩, parentFresh, fun bad => freshKeys (.inr bad),
    ⟨middle, leading, exactMiddle, absent, inserted, trailing, installed⟩, output,
    ⟨source, receipt, row, signature, original, owner, ordinal, balance, paired, shape,
      atRow, atSignature, nullifier.symm, cmx.symm, anchor.symm, flow⟩, composed⟩

/-- Transport the mathematical cut only along exact shared accepted sources
in the same deployment and pool. Operational handles are separate. -/
theorem ParentCut.transport {tip : Branch.Path} (cut : ParentCut p parent pool anchor k)
    (shared : Shared (current p.sinsemilla pool parent) (current p.sinsemilla pool tip) k) :
    ParentCut p tip pool anchor k := by
  obtain ⟨profile, _, _, within, originals⟩ := shared
  change parent.state.profile = tip.state.profile at profile
  change (Branch.occurrences parent).take k = (Branch.occurrences tip).take k at originals
  refine ⟨by simpa [current, Scope.cut, Branch.occurrences] using within, ?_, ?_⟩
  · simpa only [AnchorPolicy, ← profile, ← originals] using cut.eligible
  · simpa only [← profile, ← originals] using cut.accepted

theorem ParentCut.extend {tip : Branch.Path} {edges : List Branch.Edge} (cut : ParentCut p parent pool anchor k)
    (ext : Branch.Extension p parent edges tip) : ParentCut p tip pool anchor k := by
  apply cut.transport
  have within : k ≤ tip.records.length := by
    rw [ext.records, List.length_append]
    exact Nat.le_trans cut.within (Nat.le_add_left _ _)
  have originals := congrArg (List.take k) (Observer.extension_prefix ext)
  simp only [List.take_take, Nat.min_eq_left cut.within] at originals
  refine ⟨(Observer.extension_profile ext).symm, rfl, ?_, ?_, originals.symm⟩
  · simpa [current, Scope.cut, Branch.occurrences] using cut.within
  · simpa [current, Scope.cut, Branch.occurrences] using within

/-- The selected cut's eligibility entails its owning parent's actual map
entry, without an injectivity premise or a uniqueness claim about the cut. -/
theorem ParentCut.lookup (cut : ParentCut p parent pool anchor k) (history : Branch.Certified p parent) :
    (poolState pool parent.state).anchors[anchor]? = some anchor := by
  apply (history.modernAnchorLookup pool anchor).2
  simp only [anchorValues, List.mem_cons, List.mem_filterMap]
  rcases cut.eligible with ⟨_, initial⟩ | ⟨i, occurrence, length, found, registered⟩
  · exact .inl initial
  · rw [List.getElem?_take_of_lt (by omega : i < k)] at found
    exact .inr ⟨occurrence, List.mem_of_getElem? found, registered⟩

/-- A published alternative is served from its actual rebuilt source. Old
handles stay stale even on an atomic failure or an equal-byte replacement. -/
theorem follow_parent_anchors {c : Branch.Controller} {owner : Nat} {check : Branch.Checker Id}
    (sound : Branch.Refines p check) (history : Branch.Certified p c.active)
    (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    (keys : List Branch.Handle) (blocks : List Branch.Candidate) :
    let result := Branch.switchM check c keys blocks
    ∃ next, Observer.follow store keys result = some next ∧ Observer.Exact next ∧
      (∀ j, Witness.liveView next (Observer.liveHandle store j) = none) ∧
      ∀ key, (poolState pool result.published.active.state).anchors[key]? = some key →
        ∃ j v, Witness.liveView next (Observer.liveHandle next j) = some v ∧
          v.scope = ⟨result.published.active.state.profile, pool, (Branch.occurrences result.published.active).take j⟩ ∧
          Witness.rebuild p.sinsemilla pool v.scope.blocks = some v.tree ∧
          ParentCut p result.published.active pool key j := by
  intro result
  obtain ⟨certified, next, followed, fresh, stale⟩ := follow_published sound history initial exact keys blocks
  exact ⟨next, followed, fresh, stale, fun _ lookup => parent_anchor_available certified initial fresh lookup⟩

/-- After a successful switch, an eligible cut wholly in the actual common
prefix gets the same logical view under a newly issued live handle. -/
theorem follow_shared_parent_cut {c : Branch.Controller} {owner : Nat} {check : Branch.Checker Id}
    (sound : Branch.Refines p check) (history : Branch.Certified p c.active)
    (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store)
    {keys blocks} (success : (Branch.switchM check c keys blocks).failure = none)
    (cut : ParentCut p c.active pool anchor k) (within : k ≤ c.active.records.length - keys.length) :
    let result := Branch.switchM check c keys blocks
    ∃ next v, Observer.follow store keys result = some next ∧
      Witness.liveView store (Observer.liveHandle store k) = some v ∧
      Witness.liveView next (Observer.liveHandle store k) = none ∧
      Witness.liveView next (Observer.liveHandle next k) = some v ∧
      ParentCut p result.published.active pool anchor k := by
  intro result
  obtain ⟨certified, next, followed, fresh, stale⟩ := follow_published sound history initial exact keys blocks
  have shared := shared_after_switch sound history success within pool
  have transported := cut.transport shared
  obtain ⟨prior, oldLive, oldScope, oldReplay, _⟩ := select_parent_cut history initial exact cut.within cut.eligible
  obtain ⟨new, newLive, newScope, newReplay, _⟩ :=
    select_parent_cut certified initial fresh transported.within transported.eligible
  have scopeEq : prior.scope = new.scope := by
    have profile := shared.1
    have originals := shared.2.2.2.2
    dsimp only [current] at profile originals
    rw [oldScope, newScope, profile, originals]
  have treeEq : prior.tree = new.tree :=
    Option.some.inj (oldReplay.symm.trans (by simpa only [scopeEq] using newReplay))
  have same : prior = new := by cases prior; cases new; cases scopeEq; cases treeEq; rfl
  exact ⟨next, new, followed, same ▸ oldLive, stale k, newLive, transported⟩

variable {issued : Nat} {input : Branch.Input} {result : MixedBlockValidation.Accepted}
  {txIndex actionIndex : Nat} {tx : Transaction} {bundle : Historical.Bundle} {action : Historical.Action}

/-- Serve the very same witnessed parent cut from a caller's retained
controller. This does not substitute a different cut with the same root. -/
theorem Structural.live_anchor {c : Branch.Controller} {owner : Nat}
    (joined : Structural p c.active issued input result pool txIndex actionIndex tx bundle action)
    (history : Branch.Certified p c.active) (initial : InitialRootAgreement p.sinsemilla)
    {store : Retained p.sinsemilla pool owner c} (exact : Observer.Exact store) :
    ∃ j v, Witness.liveView store (Observer.liveHandle store j) = some v ∧
      v.scope = ⟨c.active.state.profile, pool, (Branch.occurrences c.active).take j⟩ ∧
      Witness.rebuild p.sinsemilla pool v.scope.blocks = some v.tree ∧
      ParentCut p c.active pool bundle.anchor j := by
  obtain ⟨j, cut⟩ := joined.anchor
  obtain ⟨v, served, scope, replay, _⟩ := select_parent_cut history initial exact cut.within cut.eligible
  exact ⟨j, v, served, scope, replay, cut⟩

theorem Structural.parent_certificate
    (joined : Structural p parent issued input result pool txIndex actionIndex tx bundle action) :
    ∃ cert, Witness.query pool (Branch.occurrences parent) 0 (Branch.occurrences parent).length
      action.nullifier = .absent cert :=
  Witness.query_absent_iff.mpr joined.parentFresh

theorem Structural.inserted
    (joined : Structural p parent issued input result pool txIndex actionIndex tx bundle action) :
    (poolState pool result.after).nullifiers[action.nullifier]? = some action.nullifier := by
  obtain ⟨_, _, _, _, _, _, found⟩ := joined.insertion
  exact found

/-- Later accepted extensions preserve the installed nullifier in this pool.
This does not transfer a spent key across a fork without its source event. -/
theorem Structural.persists
    (joined : Structural p parent issued input result pool txIndex actionIndex tx bundle action)
    (history : Branch.Certified p parent)
    (edge : Branch.Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, input, parent.state, result⟩)
    {tip : Branch.Path} {edges : List Branch.Edge}
    (ext : Branch.Extension p ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩ edges tip) :
    (poolState pool tip.state).nullifiers[action.nullifier]? = some action.nullifier := by
  have child : Branch.Certified p ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩ :=
    .step history edge
  have source := ((child.inventories.2 pool).nullifiers.contains_iff _).1 joined.inserted
  apply (((ext.history child).inventories.2 pool).nullifiers.contains_iff _).2
  rw [Observer.extension_occurrences ext, events, List.flatMap_append, List.map_append]
  exact List.mem_append_left _ source

/-- Later accepted appends keep the output at its original source position,
while its authentication path describes the later installed root. -/
theorem Structural.output_persists
    (joined : Structural p parent issued input result pool txIndex actionIndex tx bundle action)
    (history : Branch.Certified p parent)
    (edge : Branch.Observed p.sha p.blake p.sinsemilla p.pedersen ⟨issued, input, parent.state, result⟩)
    (initial : InitialRootAgreement p.sinsemilla)
    {tip : Branch.Path} {edges : List Branch.Edge}
    (ext : Branch.Extension p ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩ edges tip) :
    let index := (events pool (Branch.occurrences parent)).length + Witness.candidatePosition pool
      (parent.state.height + 1) result.commitments.projection.block txIndex actionIndex
    ∃ t, Witness.track (Witness.current p.sinsemilla pool tip) index = some t ∧
      t.witness.event = ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩ ∧
      Statement.encodeBase t.witness.path.root = (poolState pool tip.state).current.root := by
  intro index
  let child : Branch.Path := ⟨result.after, ⟨issued, input, parent.state, result⟩ :: parent.records⟩
  let event : ShieldedEvents.Event := ⟨pool, parent.state.height + 1, txIndex, actionIndex, action⟩
  obtain ⟨prior, _, priorEvent, canonical, _, _⟩ := joined.output
  have atChild : (events pool (Branch.occurrences child))[index]? = some event :=
    canonical.1.trans (congrArg some priorEvent)
  have atTip : (events pool (Branch.occurrences tip))[index]? = some event := by
    rw [Observer.extension_occurrences ext, events, List.flatMap_append]
    change (events pool (Branch.occurrences child) ++ events pool (edges.map Branch.occurrence))[index]? = some event
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atChild).1]
  have accepted := Witness.accepted_current (ext.history (.step history edge)) pool
  obtain ⟨t, tracked⟩ := accepted.track_iff initial |>.2 (List.getElem?_eq_some_iff.mp atTip).1
  obtain ⟨_, canonical, root, _⟩ := accepted.inclusion initial tracked
  exact ⟨t, tracked, Option.some.inj (canonical.1.symm.trans atTip), root⟩

end Zcash.Chain.Historical.Lifecycle
