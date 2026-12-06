import Zcash.Spec
import Zcash.Proofs

/-! A source-derived table has two-sided equality with its live inventory.
Prepared signing can strengthen this to original creator bytes only for the
same recorded chain with a concrete certificate at each recorded occurrence. -/

open Zcash.Primitives.Historical (Block HistoricalPrimitives)
open Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance

example {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    (executed : CheckedHistory.ExecutionHistory hash primitives blocks state) :
    ∃ events, HistoryTrace state.profile.consensus (blocks.map recordedBlock) events ∧
      ∀ key coin, state.utxos[key]? = some coin ↔
        ∃ origin, Live events origin ∧ origin.coin.point = key ∧ origin.coin = coin := by
  obtain ⟨events, history, inventory⟩ := (checked_history_inventory executed).1
  exact ⟨events, history, inventory.lookup⟩

example {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    {raw : ByteArray} {block : Block} {receivedAt index : Nat} {request : V5SignatureDigest.TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (executed : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (source : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (signed : V5SignatureDigest.preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view blockView tx previous,
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view
        (V5SignatureDigest.transparentContext request previous) signature := by
  obtain ⟨view, _, previous, blockView, tx, _, derived, _, _, _, _, digest, _⟩ :=
    V5SignatureDigest.preparedTransparentAtRaw_history executed source signed
  exact ⟨view, blockView, tx, previous, derived, digest⟩

example {sha : Zcash.Primitives.Sha256.Interpretation} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence} {state : State}
    {raw : ByteArray} {block : Block} {receivedAt index : Nat} {use : V6SignatureDigest.ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (executed : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (source : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (signed : V6SignatureDigest.preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view blockView tx previous,
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
        (V6SignatureDigest.shieldedContext previous) signature := by
  obtain ⟨view, _, previous, blockView, tx, _, _, _, _, _, derived, _, _, _, _, _, _, _, _, _, _, _, digest⟩ :=
    V6SignatureDigest.preparedShieldedUseAtRaw_history executed source signed
  exact ⟨view, blockView, tx, previous, derived, digest⟩
