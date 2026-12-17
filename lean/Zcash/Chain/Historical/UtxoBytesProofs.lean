module

public import Zcash.Chain.Historical.UtxoBytesSpec
public import Zcash.Chain.Historical.UtxoProvenanceProofs
public import Zcash.Validation.Historical.UtxoOriginalProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Primitives
open Zcash.Primitives.Historical (Block HistoricalPrimitives)
open Zcash.Transaction
open Zcash.Types (OutPoint)

/-- The actual, full-buffer V1–V6 computed source at each recorded occurrence
supplies the byte boundary. -/
theorem certifiedBlocks_of_mixedSources {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock}
    (computed : ∀ (index : Nat) (occurrence : RecordedBlock), blocks[index]? = some occurrence →
      ∃ projection, MixedBlockProjection.Source sha hash ⟨occurrence.raw, 0, occurrence.raw.size⟩ projection ∧
        projection.block = occurrence.block) :
    CertifiedBlocks sha hash blocks := by
  intro index occurrence found
  obtain ⟨projection, source, same⟩ := computed index occurrence found
  exact same ▸ originalBlock_of_mixedSource source

/-- The baseline checked route can use separately supplied concrete byte
certificates. The mixed route derives them from its own preparation. -/
theorem checked_history_certified_parent {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock)) :
    CertifiedParent sha hash (blocks.map recordedBlock) state := by
  obtain ⟨_, invariant, projected⟩ := checked_history_projected observed
  exact ⟨projected, certified, invariant⟩

private theorem OriginalTransaction.bindCreation {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {raw : ByteArray} {view : Zcash.Block.Supported.View} {ordinal height : Nat}
    {wire : Supported.View} {tx : Transaction} {origin : Creation}
    (source : OriginalTransaction sha hash raw view ordinal wire tx)
    (classified : isCoinbase tx = (ordinal == 0))
    (created : CreatedBy height ordinal (ordinal == 0) tx origin) :
    OriginalCreation sha hash raw view tx origin := by
  obtain ⟨index, output, bounded, found, keep, rfl⟩ := created
  obtain ⟨wireOutput, wireFound, eq⟩ := source.originalOutputAt found
  exact ⟨⟨index, output, bounded, found, keep, rfl⟩, wire, wireOutput, source,
    classified.symm.trans source.coinbase, wireFound, eq⟩

private theorem RecordedCreator.original {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State} {origin : Creation}
    (created : RecordedCreator blocks origin) (length : blocks.length = state.height)
    (installed : RecordedPrefix blocks state) (certified : CertifiedBlocks sha hash blocks)
    (layout : ∀ (index : Nat) (occurrence : RecordedBlock), blocks[index]? = some occurrence →
      CreatorLayout occurrence.block.transactions) :
    OriginalRecordedCreator sha hash blocks state origin := by
  obtain ⟨index, occurrence, atBlock, atHeight, ordinal, tx, atTx, made⟩ := created
  have historical := certified index occurrence atBlock
  obtain ⟨view, wireTx, exactBlock, originalTx⟩ := historical.originalTransactionAt atTx
  have bound := (List.getElem?_eq_some_iff.mp atBlock).1
  have location := made.location_eq
  refine ⟨index, occurrence, tx, view, atBlock, atHeight, location.1, by omega,
    installed index occurrence atBlock, ?_, historical, exactBlock,
    originalTx.bindCreation (layout index occurrence atBlock ordinal tx atTx) made⟩
  simpa only [location.2] using atTx

/-- Full parent-table correspondence, augmented with original records at the
same accepted prefix. The reverse implication still requires the coin to be
live in the history, not just serialized somewhere. -/
theorem CertifiedParent.original_inventory {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State} (parent : CertifiedParent sha hash blocks state) :
    ∃ events, HistoryTrace state.profile.consensus blocks events ∧
      Inventory events state.utxos ∧ ∀ (key : OutPoint) (coin : Utxo),
        state.utxos[key]? = some coin ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          origin.coin = coin ∧ OriginalRecordedCreator sha hash blocks state origin := by
  obtain ⟨projected, certified, _⟩ := parent
  obtain ⟨length, ⟨events, history, inventory⟩, installed⟩ :=
    projected_history_inventory projected
  refine ⟨events, history, inventory, fun key coin => ⟨?_, ?_⟩⟩
  · intro found
    obtain ⟨origin, live, point, value⟩ := (inventory.lookup key coin).mp found
    exact ⟨origin, live, point, value, (history.live_creator live).original length installed certified
      (fun _ _ found => projected.creator_layout found)⟩
  · rintro ⟨origin, live, point, value, _⟩
    exact (inventory.lookup key coin).mpr ⟨origin, live, point, value⟩

theorem checked_original_inventory {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (observed : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock)) :
    ∃ events, HistoryTrace state.profile.consensus (blocks.map recordedBlock) events ∧
      Inventory events state.utxos ∧ ∀ (key : OutPoint) (coin : Utxo),
        state.utxos[key]? = some coin ↔ ∃ origin, Live events origin ∧ origin.coin.point = key ∧
          origin.coin = coin ∧ OriginalRecordedCreator sha hash (blocks.map recordedBlock) state origin :=
  (checked_history_certified_parent observed certified).original_inventory

/-- Actual prepare success gets the no-overwrite premise from admission and
vacancy, not from caller promises about the candidate table. -/
theorem prepare_history_trace {state : State} {block : Block} {receivedAt : Nat} {prepared : Prepared}
    {events : Trace} (invariant : StateInvariant state) (inventory : Inventory events state.utxos)
    (preparation : prepareBlock state block receivedAt = .ok prepared) :
    PreparedTrace events state block prepared ∧ CreatorLayout block.transactions := by
  obtain ⟨folded, _, _, _⟩ := prepareBlock_success_foldInvariant state block receivedAt prepared invariant preparation
  have admission := prepareBlock_success_admission state block receivedAt prepared preparation
  have vacancy := prepareBlock_success_vacant state block receivedAt prepared preparation
  exact ⟨prepared_provenance folded
    (sourcePreparedFold_no_output_overwrite state block prepared folded vacancy admission.shape.2.2.2) inventory,
    prepared_creator_layout admission folded⟩

/-- Bind each selected creator to the actual original occurrence. The prefix
premise names only earlier candidate DTOs and requires no certificate for any
unselected suffix. -/
theorem prepared_certified_parent_context {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State}
    {raw : ByteArray} {block : Block} {blockView : Zcash.Block.Supported.View} {receivedAt ordinal : Nat}
    {tx : Transaction} {prepared : Prepared} {previous : List Output}
    (parent : CertifiedParent sha hash blocks state)
    (preparation : prepareBlock state block receivedAt = .ok prepared)
    (atTx : block.transactions[ordinal]? = some tx) (atVector : prepared.scriptContexts[ordinal]? = some previous)
    (earlier : ∀ (index : Nat), index < ordinal → ∀ (tx : Transaction), block.transactions[index]? = some tx →
      ∃ view, OriginalTransaction sha hash raw blockView index view tx) :
    HistoryDerivedContext sha hash blocks state raw block blockView ordinal tx previous := by
  obtain ⟨projected, certified, invariant⟩ := parent
  obtain ⟨length, ⟨events, history, inventory⟩, installed⟩ := projected_history_inventory projected
  obtain ⟨traced, layout⟩ := prepare_history_trace invariant inventory preparation
  obtain ⟨actual, coins, found, cut, outputs⟩ := traced.contextAt atVector
  have same := Option.some.inj (found.symm.trans atTx)
  subst actual
  refine ⟨events, coins, history, inventory, cut, outputs, ?_⟩
  intro input origin selected
  have member := List.mem_of_getElem? selected
  obtain parent | ⟨ordinal', before, creator, found, made⟩ := cut.live_origin member
  · exact .inl ⟨parent, (history.live_creator parent).original length installed certified
      (fun _ _ found => projected.creator_layout found)⟩
  · obtain ⟨view, original⟩ := earlier ordinal' before creator found
    have position := made.location_eq
    refine .inr ⟨position.1, position.2.symm ▸ before, creator, ?_,
      original.bindCreation (layout ordinal' creator found) made⟩
    simpa only [position.2] using found

/-- Ordinary inputs and previous outputs have equal cardinality and coincide
at each serialized input ordinal. Maturity and liveness hold at the cut after
all earlier inputs of the same transaction were consumed. -/
theorem HistoryDerivedContext.ordinaryInput {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State} {raw : ByteArray} {block : Block}
    {view : Zcash.Block.Supported.View} {ordinal index : Nat} {tx : Transaction} {previous : List Output}
    {input : TxInput}
    (derived : HistoryDerivedContext sha hash blocks state raw block view ordinal tx previous)
    (ordinary : 0 < ordinal) (atInput : tx.inputs[index]? = some input) :
    previous.length = tx.inputs.length ∧ ∃ events origin before cut coins,
      HistoryTrace state.profile.consensus blocks events ∧
      BlockContext state.profile.consensus (state.height + 1) events block.transactions ordinal tx coins ∧
      coins[index]? = some origin ∧ previous[index]? = some origin.coin.output ∧
      Resolve state.profile.consensus (state.height + 1) ordinal 0 before
        (tx.inputs.take index) cut (coins.take index) ∧
      (∀ other, Live cut other → other.coin.point = input.point → other = origin) ∧
      Live cut origin ∧ origin.coin.point = input.point ∧ SourceMature state.profile.consensus (state.height + 1) origin.coin ∧
      ByteOrigin sha hash blocks state raw block view ordinal events origin := by
  obtain ⟨events, coins, history, inventory, context, rfl, original⟩ := derived
  have atContext := context
  obtain ⟨zero, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, added, earlier, resolved⟩ := context
  · omega
  obtain ⟨origin, cut, selected, consumed, live, point, mature⟩ := resolved.input_at_exists atInput
  have unique := consumed.live_unique (earlier.live_unique (added.live_unique history.live_unique))
  refine ⟨by simpa only [List.length_map] using resolved.length,
    events, origin, _, cut, coins, history, atContext, selected, by simp [List.getElem?_map, selected],
    consumed, ?_, live, point, mature, original index origin selected⟩
  exact fun other valid key => unique valid live (key.trans point.symm)

/-- In particular, a shielded-only ordinary transaction has no previous
outputs. The vector length is not conditional on selecting a transparent input. -/
theorem HistoryDerivedContext.ordinaryLength {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State} {raw : ByteArray} {block : Block}
    {view : Zcash.Block.Supported.View} {ordinal : Nat} {tx : Transaction} {previous : List Output}
    (derived : HistoryDerivedContext sha hash blocks state raw block view ordinal tx previous)
    (ordinary : 0 < ordinal) : previous.length = tx.inputs.length := by
  obtain ⟨_, _, _, _, context, rfl, _⟩ := derived
  obtain ⟨zero, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, resolved⟩ := context
  · omega
  · simpa only [List.length_map] using resolved.length

/-- Coinbase has no resolved previous-output vector even though its wire
transaction contains the serialized null input. -/
theorem HistoryDerivedContext.coinbase {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {blocks : List RecordedBlock} {state : State} {raw : ByteArray} {block : Block}
    {view : Zcash.Block.Supported.View} {tx : Transaction} {previous : List Output}
    (derived : HistoryDerivedContext sha hash blocks state raw block view 0 tx previous) : previous = [] := by
  obtain ⟨events, coins, _, _, context, rfl, _⟩ := derived
  obtain ⟨_, _, rfl⟩ | ⟨_, _, offset, _, _, _, _, _, zero, _⟩ := context
  · rfl
  · omega

end Zcash.Validation.Historical.UtxoProvenance
