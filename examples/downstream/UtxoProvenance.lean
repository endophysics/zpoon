module

public import Zcash.Spec
public import Zcash.Proofs

public section

/-! A source-derived table has two-sided equality with its live inventory.
The mixed execution itself supplies the original creator bytes needed for
prepared signing; no separate ancestor source certificate is required. -/

open Zcash.Primitives.Historical (Block)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance

example {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (executed : MixedExecutionHistory sha hash blocks state) :
    ∃ events, HistoryTrace state.profile.consensus (blocks.map recordedBlock) events ∧
      ∀ key coin, state.utxos[key]? = some coin ↔
        ∃ origin, Live events origin ∧ origin.coin.point = key ∧ origin.coin = coin ∧
          OriginalRecordedCreator sha hash (blocks.map recordedBlock) state origin := by
  obtain ⟨events, history, _, lookup⟩ := mixed_original_inventory executed
  exact ⟨events, history, lookup⟩

example {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    {raw : ByteArray} {block : Block} {receivedAt index : Nat} {request : V5SignatureDigest.TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (executed : MixedExecutionHistory sha hash blocks state)
    (signed : V5SignatureDigest.preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view blockView tx previous,
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view
        (V5SignatureDigest.transparentContext request previous) signature := by
  obtain ⟨view, _, previous, blockView, tx, _, derived, _, _, _, _, digest, _⟩ :=
    V5SignatureDigest.preparedTransparentAtRaw_certified_parent (mixed_history_certified_parent executed) signed
  exact ⟨view, blockView, tx, previous, derived, digest⟩

example {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    {raw : ByteArray} {block : Block} {receivedAt index : Nat} {use : V6SignatureDigest.ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (executed : MixedExecutionHistory sha hash blocks state)
    (signed : V6SignatureDigest.preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view blockView tx previous,
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
        (V6SignatureDigest.shieldedContext previous) signature := by
  obtain ⟨view, _, previous, blockView, tx, _, _, _, _, _, derived, _, _, _, _, _, _, _, _, _, _, _, digest⟩ :=
    V6SignatureDigest.preparedShieldedUseAtRaw_certified_parent (mixed_history_certified_parent executed) signed
  exact ⟨view, blockView, tx, previous, derived, digest⟩
