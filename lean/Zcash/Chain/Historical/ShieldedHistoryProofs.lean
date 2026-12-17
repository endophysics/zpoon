module

public import Zcash.Validation.Historical.ShieldedEvents
public import Zcash.Validation.Historical.ShieldedInventory
public import Zcash.Validation.Historical.PoolStateEffectsProofs
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Chain.Historical.ShieldedHistory

open Zcash.Types Zcash.Primitives.Historical Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open ActionAuthorization (Pool)
open PoolStateEffects ShieldedEvents ShieldedInventory
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- The selected pool owns its state even when raw keys or roots are equal. -/
def poolState : Pool → State → NotePoolState
  | .orchard => State.orchard
  | .ironwood => State.ironwood

def supported : Pool → Era → Bool
  | .orchard => Era.hasOrchard
  | .ironwood => Era.hasIronwood

def poolRoot : Pool → PoolRoots → Hash32
  | .orchard => PoolRoots.orchard
  | .ironwood => PoolRoots.ironwood

/-- All positive-height occurrences, not the current MMR epoch. -/
def events (pool : Pool) (blocks : List AcceptedOccurrence) : List Event :=
  blocks.flatMap fun block => blockEvents pool block.height block.block

def commitments (pool : Pool) (blocks : List AcceptedOccurrence) : List Hash32 :=
  (events pool blocks).map (fun event => event.action.commitment)

def registration (pool : Pool) (consensus : Consensus) (occurrence : AcceptedOccurrence) : Option Hash32 :=
  match sourceEraAt consensus occurrence.height with
  | none => none
  | some era => if supported pool era then some (poolRoot pool occurrence.roots) else none

/-- A list of registration values, not an assertion that the runtime map has
one entry per cut. Repeated values need not have unique origins. -/
def anchorValues (pool : Pool) (consensus : Consensus) (blocks : List AcceptedOccurrence) : List Hash32 :=
  emptyOrchardState.current.root :: blocks.filterMap (registration pool consensus)

/-- The certificate uses the full original projection and the exact installed
step. It interprets stored roots as registration values, not as proved
representations of a note tree. -/
inductive SourceHistory (sha : Zcash.Primitives.Sha256.Interpretation)
    (hash : Zcash.Primitives.Blake2b256.Interpretation) : List AcceptedOccurrence → State → Prop where
  | genesis : GenesisOrigin profile block state → SourceHistory sha hash [] state
  | step {blocks before raw receivedAt after projection receipts} :
      SourceHistory sha hash blocks before →
      MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection →
      SourceBlockTransition before projection.block receivedAt receipts after →
      SourceHistory sha hash (blocks ++ [⟨raw, projection.block, before.height + 1,
        PoolRoots.ofState after⟩]) after

structure Inventory (pool : Pool) (blocks : List AcceptedOccurrence) (state : State) : Prop where
  nullifiers : Exact (poolState pool state).nullifiers
    ((events pool blocks).map (fun event => event.action.nullifier))
  unique : ((events pool blocks).map (fun event => event.action.nullifier)).Nodup
  leafCount : (poolState pool state).current.leafCount = (commitments pool blocks).length
  anchors : Exact (poolState pool state).anchors (anchorValues pool state.profile.consensus blocks)

private theorem no_pool_when_unsupported {pool : Pool} {era : Era} {consensus : Consensus}
    {height time : Nat} {tx : Transaction} (inactive : supported pool era = false)
    (live : era ≠ .unsupportedNu7) (txSource : SourceTransaction consensus era height time tx) :
    pool.projected tx = none := by
  have format := txSource.2.1
  have auth := txSource.2.2.1
  clear txSource
  cases pool <;> cases era <;>
    simp [supported, Era.hasOrchard, Era.hasIronwood, ActionAuthorization.Pool.projected,
      SourceTransactionFormat, SourceBranchAuthorization, SourceModernAuthorization] at inactive live format auth ⊢ <;>
    split at auth <;> grind

private structure InstalledStep (active : Bool) (old new : NotePoolState) (stream : List Event) : Prop where
  freshness : SourceFreshEntries old.nullifiers (stream.map (fun event => event.action.nullifier)) new.nullifiers
  count : new.current.leafCount = old.current.leafCount + stream.length
  anchors : new.anchors = if active then old.anchors.insert new.current.root new.current.root else old.anchors
  lifecycle : if active then new.active = true else new = old

private theorem installed_step {before : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {after : State}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) (pool : Pool) :
    InstalledStep (supported pool prepared.era) (poolState pool before) (poolState pool after)
      (blockEvents pool (before.height + 1) block) := by
  obtain ⟨completion, _, orchardEvents, ironwoodEvents, _, _, _, _, _, orchard, ironwood, _⟩ :=
    step.poolStateEffects
  have noPool (inactive : supported pool prepared.era = false) :
      ∀ tx ∈ block.transactions, pool.projected tx = none :=
    fun tx member => no_pool_when_unsupported inactive step.admission.supportedNext.1 (step.transactions tx member)
  cases pool with
  | orchard =>
      have stream : (blockEvents .orchard (before.height + 1) block).map
          (fun event => event.action.commitment) = orchardEvents.commitments := by
        rw [blockEvents, map_blockEventsFrom, orchard.readback.2, step.binding.2.1]
        congr 1
        funext tx
        cases h : tx.orchard <;> simp [ActionAuthorization.Pool.projected, h]
      have length := congrArg List.length stream
      simp only [List.length_map] at length
      have keys := blockEvents_nullifiers .orchard (before.height + 1) block
      simp only [ActionAuthorization.Pool.projected] at keys
      have fresh := orchard.fresh
      rw [orchard.readback.1, step.binding.1, step.binding.2.1, ← keys] at fresh
      cases active : prepared.era.hasOrchard with
      | false =>
          have frame := orchard.dormant active
          rw [step.binding.1] at frame
          obtain ⟨noCommitments, _, noNullifiers⟩ := orchard.noBundles (step.binding.2.1.symm ▸ noPool active)
          refine ⟨?_, ?_, ?_, by simpa [supported, active, poolState] using frame⟩
          · simpa only [poolState, frame, noNullifiers, step.binding.1] using fresh
          · simp [poolState, frame, length, noCommitments]
          · simp [poolState, supported, frame, active]
      | true =>
          have frame : after.orchard.active = true ∧ after.orchard.current = completion.orchard ∧
              after.orchard.anchors = prepared.before.orchard.anchors.insert completion.orchard.root completion.orchard.root ∧
              after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
              after.orchard.valueBalance = prepared.before.orchard.valueBalance + prepared.orchardDelta := by
            simpa [SourceOrchardEffects, active] using orchard.installed.2.2
          refine ⟨?_, ?_, ?_, by simpa [supported, active, poolState] using frame.1⟩
          · simpa only [poolState, frame.2.2.2.1] using fresh
          · simpa only [poolState, frame.2.1, step.binding.1, length] using orchard.treeCount
          · simpa [poolState, supported, active, frame.2.1, step.binding.1] using frame.2.2.1
  | ironwood =>
      have stream : (blockEvents .ironwood (before.height + 1) block).map
          (fun event => event.action.commitment) = ironwoodEvents.commitments := by
        rw [blockEvents, map_blockEventsFrom, ironwood.readback.2, step.binding.2.1]
        congr 1
        funext tx
        cases h : tx.ironwood <;> simp [ActionAuthorization.Pool.projected, h]
      have length := congrArg List.length stream
      simp only [List.length_map] at length
      have keys := blockEvents_nullifiers .ironwood (before.height + 1) block
      simp only [ActionAuthorization.Pool.projected] at keys
      have fresh := ironwood.fresh
      rw [ironwood.readback.1, step.binding.1, step.binding.2.1, ← keys] at fresh
      cases active : prepared.era.hasIronwood with
      | false =>
          have frame := ironwood.dormant active
          rw [step.binding.1] at frame
          obtain ⟨noCommitments, _, noNullifiers⟩ := ironwood.noBundles (step.binding.2.1.symm ▸ noPool active)
          refine ⟨?_, ?_, ?_, by simpa [supported, active, poolState] using frame⟩
          · simpa only [poolState, frame, noNullifiers, step.binding.1] using fresh
          · simp [poolState, frame, length, noCommitments]
          · simp [poolState, supported, frame, active]
      | true =>
          have frame : after.ironwood.active = true ∧ after.ironwood.current = completion.ironwood ∧
              after.ironwood.anchors = prepared.before.ironwood.anchors.insert completion.ironwood.root completion.ironwood.root ∧
              after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
              after.ironwood.valueBalance = prepared.before.ironwood.valueBalance + prepared.ironwoodDelta := by
            simpa [SourceIronwoodEffects, active] using ironwood.installed.2.2
          refine ⟨?_, ?_, ?_, by simpa [supported, active, poolState] using frame.1⟩
          · simpa only [poolState, frame.2.2.2.1] using fresh
          · simpa only [poolState, frame.2.1, step.binding.1, length] using ironwood.treeCount
          · simpa [poolState, supported, active, frame.2.1, step.binding.1] using frame.2.2.1

/-- Activity is chosen by source admission at the successor height. An
unsupported pool retains its complete prior slice, not just its root. -/
theorem pool_lifecycle {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) (pool : Pool) :
    if supported pool prepared.era then (poolState pool after).active = true
    else poolState pool after = poolState pool before :=
  (installed_step step pool).lifecycle

private theorem genesis_inventory {profile block state} (genesis : GenesisOrigin profile block state)
    (pool : Pool) : Inventory pool [] state := by
  have prescribed := genesis.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := prescribed
  have initial : poolState pool state = emptyOrchardState := by cases pool <;> assumption
  refine ⟨?_, by simp [events], ?_, ?_⟩
  · simpa [initial, events, emptyOrchardState] using exact_empty
  · simp [initial, commitments, events, emptyOrchardState]
  · simpa [initial, anchorValues, emptyOrchardState] using exact_empty.insert emptyOrchardState.current.root

private theorem completion_coordinates {before block receivedAt prepared receipts after}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.profile = before.profile ∧ after.height = before.height + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, effects, _⟩ := step.completion
  simpa only [step.binding.1] using And.intro effects.1 effects.2.1

/-- Every recorded height is the ordinal plus one, including before and after
epoch changes. Genesis itself contributes no positive-height occurrence. -/
theorem SourceHistory.chronological {sha hash blocks state} (history : SourceHistory sha hash blocks state) :
    blocks.length = state.height ∧ CheckedHistory.Chronological blocks := by
  induction history with
  | genesis source => exact ⟨by simp [source.2.1], by simp [CheckedHistory.Chronological]⟩
  | @step blocks before raw receivedAt after projection receipts _ _ transition ih =>
      obtain ⟨_, step⟩ := transition
      refine ⟨by simp [(completion_coordinates step).2, ih.1], ?_⟩
      intro index occurrence found
      by_cases prior : index < blocks.length
      · rw [List.getElem?_append_left prior] at found
        exact ih.2 index occurrence found
      · rw [List.getElem?_append_right (Nat.le_of_not_gt prior), List.getElem?_singleton] at found
        split at found
        · rename_i last
          cases found
          simp only
          omega
        · contradiction

/-- Every source certificate reads the original block at the recorded index,
not an equally sized transaction list or a hash-selected replacement. -/
theorem SourceHistory.originalAt {sha hash blocks state} (history : SourceHistory sha hash blocks state)
    {index : Nat} {occurrence : AcceptedOccurrence} (found : blocks[index]? = some occurrence) :
    ∃ projection, projection.block = occurrence.block ∧
      MixedBlockProjection.Source sha hash ⟨occurrence.raw, 0, occurrence.raw.size⟩ projection := by
  induction history with
  | genesis _ => simp at found
  | @step blocks _ _ _ _ projection _ _ original _ ih =>
      by_cases prior : index < blocks.length
      · rw [List.getElem?_append_left prior] at found
        exact ih found
      · rw [List.getElem?_append_right (Nat.le_of_not_gt prior), List.getElem?_singleton] at found
        split at found
        · cases found
          exact ⟨projection, rfl, original⟩
        · contradiction

/-- Exact per-pool nullifiers, duplicate freedom, counts, and registered root
values for this chronological source sequence. No verifier truth, append
truth, or cryptographic security premise is used. -/
theorem SourceHistory.inventory {sha hash blocks state} (history : SourceHistory sha hash blocks state)
    (pool : Pool) : Inventory pool blocks state := by
  induction history with
  | genesis source => exact genesis_inventory source pool
  | @step blocks before raw receivedAt after projection receipts _ _ transition ih =>
      obtain ⟨prepared, step⟩ := transition
      have profile := (completion_coordinates step).1
      have installation := installed_step step pool
      have root : poolRoot pool (PoolRoots.ofState after) = (poolState pool after).current.root := by
        cases pool <;> rfl
      obtain ⟨nullifiers, unique⟩ := fresh_exact_nodup installation.freshness ih.nullifiers ih.unique
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [events, List.flatMap_append] using nullifiers
      · simpa [events, List.flatMap_append] using unique
      · rw [commitments, events, List.flatMap_append, List.map_append, List.length_append, installation.count,
          ih.leafCount]
        simp [commitments, events]
      · intro key value
        have newest : registration pool before.profile.consensus
            ⟨raw, projection.block, before.height + 1, PoolRoots.ofState after⟩ =
              (if supported pool prepared.era then some (poolState pool after).current.root else none) := by
          simp only [registration, step.admission.eraSelected, root]
        cases active : supported pool prepared.era with
        | false =>
            simpa [installation.anchors, active, anchorValues, profile, newest] using ih.anchors key value
        | true =>
            have inserted := ih.anchors.insert (poolState pool after).current.root
            simpa [installation.anchors, active, anchorValues, profile, newest,
              or_assoc, or_left_comm, or_comm] using inserted key value

theorem SourceHistory.capacity {sha hash blocks state} (history : SourceHistory sha hash blocks state)
    (pool : Pool) : (poolState pool state).current.leafCount ≤ 2 ^ 32 := by
  induction history with
  | genesis source => rw [(genesis_inventory source pool).leafCount]; simp [commitments, events]
  | @step blocks before raw receivedAt after projection receipts _ _ transition ih =>
      obtain ⟨prepared, step⟩ := transition
      have installation := installed_step step pool
      cases active : supported pool prepared.era with
      | false =>
          have frame : poolState pool after = poolState pool before := by
            simpa [active] using installation.lifecycle
          simpa [frame] using ih
      | true =>
          have count := blockEventsFrom_count pool (before.height + 1) 0 0 projection.block.transactions
          simp only [Nat.zero_add] at count
          rw [installation.count, blockEvents, ← count]
          cases pool with
          | orchard =>
              change prepared.era.hasOrchard = true at active
              simpa [poolState, ActionAuthorization.Pool.projected, SourceOrchardTreeCapacity, active]
                using step.admission.orchardCapacity
          | ironwood =>
              change prepared.era.hasIronwood = true at active
              simpa [poolState, ActionAuthorization.Pool.projected, SourceIronwoodTreeCapacity, active]
                using step.admission.ironwoodCapacity

/-- A stored nullifier selects one sequence position in its own pool. The
event at that position retains its original occurrence coordinates. -/
theorem Inventory.nullifier_origin {pool blocks state} (inv : Inventory pool blocks state)
    {key value : Hash32} (found : (poolState pool state).nullifiers[key]? = some value) :
    value = key ∧ ∃ (index : Nat) (event : Event), (events pool blocks)[index]? = some event ∧
      event.action.nullifier = key ∧ ∀ (other : Nat) (otherEvent : Event),
        (events pool blocks)[other]? = some otherEvent →
        otherEvent.action.nullifier = key → other = index := by
  obtain ⟨valueEq, inKeys⟩ := (inv.nullifiers key value).mp found
  obtain ⟨event, member, fromEvent⟩ := List.mem_map.mp inKeys
  obtain ⟨index, atEvent⟩ := List.getElem?_of_mem member
  let keys := (events pool blocks).map (fun event => event.action.nullifier)
  have atKey : keys[index]? = some key := by simp [keys, List.getElem?_map, atEvent, fromEvent]
  refine ⟨valueEq, index, event, atEvent, fromEvent, ?_⟩
  intro other otherEvent atOther same
  have atOtherKey : keys[other]? = some key := by simp [keys, List.getElem?_map, atOther, same]
  exact (inv.unique.getElem?_inj (List.getElem?_eq_some_iff.mp atOtherKey).1).mp
    (atOtherKey.trans atKey.symm)

/-- The nullifier insertion cut includes the entire parent and precisely the
earlier Actions in the owning candidate stream. -/
theorem accepted_nullifier_cut {sha hash blocks before block receivedAt prepared receipts after}
    (history : SourceHistory sha hash blocks before)
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (pool : Pool) {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    let height := before.height + 1
    let localIndex := (blockEventsFrom pool height 0 (block.transactions.take transactionIndex)).length + index
    let stream := blockEvents pool height block
    ∃ cut : HashSet,
      Exact cut (((events pool blocks) ++ stream.take localIndex).map (fun event => event.action.nullifier)) ∧
      cut[action.nullifier]? = none ∧ (poolState pool after).nullifiers[action.nullifier]? = some action.nullifier := by
  intro height localIndex stream
  let event : Event := ⟨pool, height, transactionIndex, index, action⟩
  have atEvent : stream[localIndex]? = some event := blockEvents_at pool height block atTx selected atAction
  obtain ⟨within, found⟩ := List.getElem?_eq_some_iff.mp atEvent
  have split : stream.take localIndex ++ event :: stream.drop (localIndex + 1) = stream := by
    rw [← found, ← List.drop_eq_getElem_cons within, List.take_append_drop]
  have beforeInv := history.inventory pool
  have fresh := (installed_step step pool).freshness
  change SourceFreshEntries _ (stream.map (fun event => event.action.nullifier)) _ at fresh
  have installed := (fresh_exact_nodup fresh beforeInv.nullifiers beforeInv.unique).1
  rw [← split, List.map_append, List.map_cons] at fresh
  obtain ⟨cut, leading, absent, _⟩ := fresh_cut fresh
  have exactCut := (fresh_exact_nodup leading beforeInv.nullifiers beforeInv.unique).1
  refine ⟨cut, by simpa only [List.map_append] using exactCut, absent, ?_⟩
  apply (installed.contains_iff action.nullifier).2
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? atEvent))

/-- An Action's global commitment position counts earlier blocks and Actions
in the owning pool only. It is independent of root values and payload equality. -/
theorem commitment_at_next {blocks : List AcceptedOccurrence} {next : AcceptedOccurrence}
    (pool : Pool) {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : next.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    (commitments pool (blocks ++ [next]))[
      (events pool blocks).length +
        ((blockEventsFrom pool next.height 0 (next.block.transactions.take transactionIndex)).length + index)]? =
      some action.commitment := by
  have appended : events pool (blocks ++ [next]) =
      events pool blocks ++ blockEvents pool next.height next.block := by simp [events, List.flatMap_append]
  rw [commitments, appended, List.getElem?_map, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, blockEvents_at pool next.height next.block atTx selected atAction]
  rfl

/-- A present bundle's source anchor comes from its owning parent inventory.
There is no allowance for roots first registered by this candidate. -/
theorem accepted_parent_anchor {sha hash blocks before block receivedAt prepared receipts after}
    (history : SourceHistory sha hash blocks before)
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (pool : Pool) {tx : Transaction} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (member : tx ∈ block.transactions) (selected : pool.projected tx = some bundle) :
    bundle.anchor = emptyOrchardState.current.root ∨
    ∃ prior ∈ blocks, registration pool before.profile.consensus prior = some bundle.anchor := by
  have inventory := (history.inventory pool).anchors
  obtain ⟨_, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := step.poolStateEffects
  have owns : (poolState pool before).anchors.contains bundle.anchor = true := by
    have transaction : tx ∈ prepared.block.transactions := step.binding.2.1.symm ▸ member
    cases pool with
    | orchard =>
        change tx.orchard = some bundle at selected
        simpa [poolState, ActionAuthorization.Pool.projected, SourceOrchardBundleAnchor,
          SourceKnownOrchardBundleAnchor, selected, step.binding.1] using orchard.parentAnchors tx transaction
    | ironwood =>
        change tx.ironwood = some bundle at selected
        simpa [poolState, ActionAuthorization.Pool.projected, SourceIronwoodBundleAnchor,
          SourceKnownIronwoodBundleAnchor, selected, step.binding.1] using ironwood.parentAnchors tx transaction
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at owns
  cases found : (poolState pool before).anchors[bundle.anchor]? with
  | none => simp [found] at owns
  | some value =>
      have known := ((inventory bundle.anchor value).mp found).2
      simpa [anchorValues, List.mem_filterMap] using known

end Zcash.Chain.Historical.ShieldedHistory
