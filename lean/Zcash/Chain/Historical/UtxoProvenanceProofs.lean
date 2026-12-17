module

public import Zcash.Chain.Historical.UtxoProvenanceSpec
public import Zcash.Validation.Historical.UtxoProvenanceProofs
public import Zcash.Validation.Historical.HistoryChainProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Network.Historical (Consensus Profile)
open Zcash.Primitives.Historical (Block HistoricalPrimitives Receipt)
open Zcash.Chain.Historical (SourcePreparedStep AcceptedHistory)

/-- The prescribed genesis supplies the empty inventory, not any of its
serialized coinbase outputs. -/
theorem genesis_inventory {profile : Profile} {block : Block} {state : State}
    (origin : GenesisOrigin profile block state) : Inventory [] state.utxos := by
  obtain ⟨_, _, _, _, _, _, _, fields⟩ := origin
  obtain ⟨_, _, _, _, table, _⟩ := fields
  rw [table]
  exact Inventory.empty

/-- Recover exactly the coordinates used by provenance from the independent
completion relation. No result depends on the MMR window or its reset. -/
private theorem installed_coordinates {before after : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt}
    (step : SourcePreparedStep before block receivedAt prepared receipts after) :
    after.profile = before.profile ∧ after.height = before.height + 1 ∧
      after.utxos = prepared.candidateUtxos ∧ after.prefix = before.prefix.insert (before.height + 1)
        { height := before.height + 1, blockHash := block.hash, rawSha256 := block.rawSha256 } := by
  obtain ⟨completion, _, rules⟩ := step.completion
  obtain ⟨_, _, _, _, _, _, _, _, _, effects, _⟩ := rules
  obtain ⟨profile, height, _, _, _, coins, _, _, _, _, _, _, _, _, _, _, _, retained, _⟩ := effects
  exact ⟨profile.trans (congrArg State.profile step.binding.1),
    by simpa only [step.binding.1] using height, coins,
    by simpa only [step.binding.1, step.binding.2.1] using retained⟩

/-- Preservation is a consequence of the source step, not of executable
success treated as the definition of the intended inventory. -/
theorem source_step_inventory {before after : State} {block : Block} {receivedAt : Nat}
    {prepared : Prepared} {receipts : List Receipt} {initial : Trace}
    (step : SourcePreparedStep before block receivedAt prepared receipts after)
    (parent : Inventory initial before.utxos) :
    ∃ final contexts, BlockTrace before.profile.consensus (before.height + 1) initial block.transactions final contexts ∧
      Inventory final after.utxos ∧
      prepared.scriptContexts = contexts.map (List.map fun origin => origin.coin.output) := by
  obtain ⟨final, contexts, events, candidate, ordered⟩ :=
    prepared_provenance step.transactionEffects step.freshInsertions parent
  exact ⟨final, contexts, events, (installed_coordinates step).2.2.1.symm ▸ candidate, ordered⟩

theorem OrdinaryTrace.live_unique {consensus : Consensus} {height ordinal : Nat}
    {before after : Trace} {txs : List Transaction} {contexts : List (List Creation)}
    (trace : OrdinaryTrace consensus height ordinal before txs after contexts) (initial : LiveUnique before) :
    LiveUnique after := by
  induction trace with
  | empty => exact initial
  | cons spent inserted _ ih => exact ih (inserted.live_unique (spent.live_unique initial))

private theorem OrdinaryTrace.deterministic {consensus : Consensus} {height ordinal : Nat}
    {before after other : Trace} {txs : List Transaction} {contexts contexts' : List (List Creation)}
    (a : OrdinaryTrace consensus height ordinal before txs after contexts)
    (b : OrdinaryTrace consensus height ordinal before txs other contexts') (initial : LiveUnique before) :
    after = other ∧ contexts = contexts' := by
  induction a generalizing other contexts' with
  | empty => cases b; exact ⟨rfl, rfl⟩
  | cons spent inserted rest ih =>
    cases b with
    | cons spent' inserted' rest' =>
      obtain ⟨rfl, rfl⟩ := spent.deterministic spent' initial
      cases inserted.deterministic inserted'
      obtain ⟨rfl, rfl⟩ := ih rest' (inserted.live_unique (spent.live_unique initial))
      exact ⟨rfl, rfl⟩

theorem BlockTrace.live_unique {consensus : Consensus} {height : Nat}
    {before after : Trace} {txs : List Transaction} {contexts : List (List Creation)}
    (trace : BlockTrace consensus height before txs after contexts) (initial : LiveUnique before) : LiveUnique after := by
  cases trace with
  | block coinbase rest => exact rest.live_unique (coinbase.live_unique initial)

theorem BlockTrace.deterministic {consensus : Consensus} {height : Nat}
    {before after other : Trace} {txs : List Transaction} {contexts contexts' : List (List Creation)}
    (a : BlockTrace consensus height before txs after contexts)
    (b : BlockTrace consensus height before txs other contexts') (initial : LiveUnique before) :
    after = other ∧ contexts = contexts' := by
  cases a with
  | block coinbase rest =>
    cases b with
    | block coinbase' rest' =>
      cases coinbase.deterministic coinbase'
      obtain ⟨rfl, rfl⟩ := rest.deterministic rest' (coinbase.live_unique initial)
      exact ⟨rfl, rfl⟩

private theorem HistorySegment.unique {consensus : Consensus} {height : Nat}
    {start after : Trace} {blocks : List RecordedBlock}
    (history : HistorySegment consensus height start blocks after) (initial : LiveUnique start) : LiveUnique after := by
  induction history with
  | empty => exact initial
  | cons _ first _ ih => exact ih (first.live_unique initial)

private theorem HistorySegment.deterministic {consensus : Consensus} {height : Nat}
    {start after other : Trace} {blocks : List RecordedBlock}
    (a : HistorySegment consensus height start blocks after) (b : HistorySegment consensus height start blocks other)
    (initial : LiveUnique start) : after = other := by
  induction a generalizing other with
  | empty => cases b; rfl
  | cons _ effects _ ih =>
    cases b with
    | cons _ effects' rest' =>
      obtain ⟨rfl, _⟩ := effects.deterministic effects' initial
      exact ih rest' (effects.live_unique initial)

/-- The fixed accepted sequence determines its event trace. This is not a
choice of a meaning for an already-populated table. -/
theorem HistoryTrace.deterministic {consensus : Consensus} {blocks : List RecordedBlock}
    {events other : Trace} (a : HistoryTrace consensus blocks events) (b : HistoryTrace consensus blocks other) :
    events = other :=
  HistorySegment.deterministic a b (by intro a b live; cases live)

theorem HistoryTrace.live_unique {consensus : Consensus} {blocks : List RecordedBlock}
    {events : Trace} (history : HistoryTrace consensus blocks events) : LiveUnique events :=
  HistorySegment.unique history (by intro a b live; cases live)

private theorem HistorySegment.snoc {consensus : Consensus} {height : Nat}
    {start parent final : Trace} {blocks : List RecordedBlock} {occurrence : RecordedBlock}
    {contexts : List (List Creation)}
    (history : HistorySegment consensus height start blocks parent)
    (ordinal : occurrence.height = height + blocks.length)
    (effects : BlockTrace consensus (height + blocks.length) parent occurrence.block.transactions final contexts) :
    HistorySegment consensus height start (blocks ++ [occurrence]) final := by
  induction history with
  | empty => exact .cons ordinal effects .empty
  | @cons earlier _ _ _ remaining _ _ aligned first _ ih =>
    have same : earlier + 1 + remaining.length = earlier + (remaining.length + 1) := by omega
    exact .cons aligned first (ih (by simpa only [List.length_cons, same] using ordinal)
      (by simpa only [List.length_cons, same] using effects))

private theorem HistorySegment.at_height {consensus : Consensus} {height : Nat}
    {start after : Trace} {blocks : List RecordedBlock}
    (history : HistorySegment consensus height start blocks after) {index : Nat} {occurrence : RecordedBlock}
    (found : blocks[index]? = some occurrence) : occurrence.height = height + index := by
  induction history generalizing index with
  | empty => simp at found
  | cons aligned _ _ ih =>
    cases index with
    | zero =>
      simp at found
      subst occurrence
      simpa using aligned
    | succ index =>
      have later := ih (by simpa using found)
      omega

private theorem HistorySegment.live_origin {consensus : Consensus} {height : Nat}
    {start after : Trace} {blocks : List RecordedBlock} {origin : Creation}
    (history : HistorySegment consensus height start blocks after) (live : Live after origin) :
    Live start origin ∨ ∃ (index : Nat) (occurrence : RecordedBlock), blocks[index]? = some occurrence ∧
      CreatedIn occurrence.height occurrence.block.transactions origin := by
  induction history with
  | empty => exact .inl live
  | cons aligned first _ ih =>
    obtain earlier | ⟨index, occurrence, found, made⟩ := ih live
    · obtain old | made := first.live_origin earlier
      · exact .inl old
      · exact .inr ⟨0, _, rfl, aligned.symm ▸ made⟩
    · exact .inr ⟨index + 1, occurrence, by simpa using found, made⟩

/-- Every live coin selects an exact member of the given positive-height
sequence, preserving original creator coordinates. -/
theorem HistoryTrace.live_creator {consensus : Consensus} {blocks : List RecordedBlock} {events : Trace}
    {origin : Creation} (history : HistoryTrace consensus blocks events) (live : Live events origin) :
    RecordedCreator blocks origin := by
  obtain impossible | ⟨index, occurrence, found, made⟩ := HistorySegment.live_origin history live
  · cases impossible
  · exact ⟨index, occurrence, found, by simpa [Nat.add_comm] using HistorySegment.at_height history found, made⟩

/-- The independent history determines all installed coins and their exact
recorded occurrence identities, starting at genesis. -/
theorem projected_history_inventory {blocks : List RecordedBlock} {state : State}
    (history : ProjectedHistory blocks state) :
    blocks.length = state.height ∧ HistoricalInventory blocks state ∧ RecordedPrefix blocks state := by
  induction history with
  | genesis origin => exact ⟨origin.2.1.symm, ⟨[], .empty, genesis_inventory origin⟩, by simp [RecordedPrefix]⟩
  | @step blocks before block receivedAt prepared receipts after raw _ step ih =>
    obtain ⟨height, ⟨events, history, inventory⟩, oldPrefix⟩ := ih
    obtain ⟨final, contexts, source, table, _⟩ := source_step_inventory step inventory
    obtain ⟨profile, nextHeight, _, installedPrefix⟩ := installed_coordinates step
    have traced : HistoryTrace after.profile.consensus
        (blocks ++ [⟨raw, block, before.height + 1⟩]) final := by
      rw [profile]
      apply HistorySegment.snoc history
      · simp [height, Nat.add_comm]
      · simpa [height, Nat.add_comm] using source
    refine ⟨by simp [nextHeight, height], ⟨final, traced, table⟩, ?_⟩
    intro index occurrence found
    by_cases earlier : index < blocks.length
    · rw [List.getElem?_append_left earlier] at found
      have seen := HistorySegment.at_height history found
      have different : occurrence.height ≠ before.height + 1 := by omega
      rw [installedPrefix, Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        exact (different (Std.LawfulEqCmp.eq_of_compare eq).symm).elim
      · exact oldPrefix index occurrence found
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at found
      split at found
      · cases found
        simp [installedPrefix]
      · contradiction

/-- Every exact positive-height occurrence binds the positional flag to its
actual transaction classifier through the independent admission and fold. -/
theorem ProjectedHistory.creator_layout {blocks : List RecordedBlock} {state : State}
    (history : ProjectedHistory blocks state) {index : Nat} {occurrence : RecordedBlock}
    (found : blocks[index]? = some occurrence) : CreatorLayout occurrence.block.transactions := by
  induction history generalizing index with
  | genesis => simp at found
  | @step blocks before block receivedAt prepared receipts after raw _ step ih =>
    by_cases earlier : index < blocks.length
    · rw [List.getElem?_append_left earlier] at found
      exact ih found
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier), List.getElem?_singleton] at found
      split at found
      · cases found
        exact prepared_creator_layout step.admission step.transactionEffects
      · contradiction

/-- Forget only the installed pool roots from the real checked-MMR sequence.
The original raw buffer, block record, and actual height are unchanged. -/
def recordedBlock (block : CheckedHistory.AcceptedOccurrence) : RecordedBlock :=
  ⟨block.raw, block.block, block.height⟩

/-- Compose with the checked route without reintroducing opaque MMR truth.
This theorem uses precisely the steps observed in `ExecutionHistory`. -/
theorem checked_history_projected {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : CheckedHistory.ExecutionHistory hash primitives blocks state) :
    AcceptedHistory state ∧ StateInvariant state ∧ ProjectedHistory (blocks.map recordedBlock) state := by
  induction observed with
  | genesis raw profile block receipt state initialized _ _ =>
    exact ⟨.genesis profile block receipt state initialized,
      initializeGenesis_stateInvariant profile block receipt state initialized,
      .genesis (initializeGenesis_success_origin profile block receipt state initialized)⟩
  | step raw blocks before block receivedAt prepared receipts after _ preparedOk accepted _ _ ih =>
    obtain ⟨reachable, _, projected⟩ := ih
    obtain ⟨source, invariant⟩ := CheckedHistory.finalize_prepared_step reachable preparedOk accepted
    refine ⟨.step before block receivedAt prepared receipts after reachable preparedOk (CheckedHistory.finalize_refines accepted),
      invariant, ?_⟩
    simpa [List.map_append, recordedBlock] using ProjectedHistory.step raw projected source

theorem checked_history_inventory {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : CheckedHistory.ExecutionHistory hash primitives blocks state) :
    HistoricalInventory (blocks.map recordedBlock) state ∧ RecordedPrefix (blocks.map recordedBlock) state :=
  (projected_history_inventory (checked_history_projected observed).2.2).2

/-- Rejected preparation returns the original installed state; a healthy
replacement appends just its own occurrence to the same parent sequence. -/
theorem rejected_prepare_replaced {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {before after : State} {rejected block : Block} {badTime receivedAt : Nat}
    {stage : Stage} {reason : RejectReason} {prepared : Prepared} {receipts : List Receipt} {raw : ByteArray}
    (observed : CheckedHistory.ExecutionHistory hash primitives blocks before)
    (failed : prepareBlock before rejected badTime = .error (.rejected stage reason))
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (accepted : CheckedHistory.finalize hash prepared receipts = .ok after)
    (wire : Zcash.Primitives.Historical.FaithfulBlockProjection primitives raw block)
    (native : CheckedHistory.RemainingNativeContract primitives raw prepared receipts) :
    (workerPrepare (.ready before none) rejected badTime).1 = .ready before none ∧
      HistoricalInventory (blocks.map recordedBlock) before ∧
      HistoricalInventory (blocks.map recordedBlock ++ [⟨raw, block, before.height + 1⟩]) after := by
  have continued := CheckedHistory.ExecutionHistory.step raw blocks before block receivedAt prepared receipts after
    observed preparation accepted wire native
  exact ⟨by simp [workerPrepare, failed], (checked_history_inventory observed).1,
    by simpa [List.map_append, recordedBlock] using (checked_history_inventory continued).1⟩

end Zcash.Validation.Historical.UtxoProvenance
