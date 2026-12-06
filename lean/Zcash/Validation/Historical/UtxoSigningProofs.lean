import Zcash.Chain.Historical.UtxoBytesProofs
import Zcash.Validation.Historical.V5PreparedEndpointProofs
import Zcash.Validation.Historical.V6SignatureDigestProofs

namespace Zcash.Validation.Historical

open Zcash.Encoding.Fields (BytesSpec)
open Zcash.Primitives.Historical (Block HistoricalPrimitives)
open UtxoProvenance

namespace V5SignatureDigest

open Zcash.Transaction.SignatureDigest.V5 (DigestSpec LegalHashType)

/-- The selected original transaction and every earlier creator are tied to
this candidate's exact bytes. Accepted parent creators are tied to the same
recorded checked execution, not authenticated by the candidate prefix. -/
theorem preparedContextAtRaw_history {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {view : Zcash.Transaction.V5.View}
    {prepared : Prepared} {previous : List Output}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (selected : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView tx, V5BlockOccurrence hash raw block blockView index view tx ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous := by
  obtain ⟨blockView, tx, occurrence, prefixProof, preparation, indexed⟩ := preparedContextAtRaw_source selected
  refine ⟨blockView, tx, occurrence,
    prepared_history_context parent certified preparation occurrence.projected indexed ?_⟩
  intro before earlier creator atTx
  obtain ⟨wire, actual, predecessor⟩ := prefixProof.atIndex before earlier
  have same := Option.some.inj (predecessor.dtoAt.symm.trans atTx)
  subst actual
  rcases predecessor.projection with legacy | ⟨v5, rfl, modern⟩
  · exact ⟨wire, originalTransaction_of_legacyPredecessor prefixProof.source predecessor.wireAt legacy⟩
  · exact ⟨.v5 v5, originalTransaction_of_v5BlockComputed modern⟩

/-- The independent ZIP 244 digest and the history-derived provenance both
use `previous`. The selected input and mode remain those of `DigestSpec`;
this does not turn ANYONECANPAY into a commitment to all resolved outputs. -/
theorem preparedTransparentAtRaw_history {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous blockView tx,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      V5BlockOccurrence hash raw block blockView index view tx ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      DigestSpec hash view (transparentContext request previous) signature ∧
      (∀ check, FaithfulTransparentRequest check view request →
        request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
          LegalHashType (Int.ofNat request.hashTypeByte.toNat)) := by
  obtain ⟨view, prepared, previous, selected, digest⟩ :=
    preparedTransparentAtRaw_spec_with_context (checked_history_projected parent).2.1 accepted
  obtain ⟨blockView, tx, occurrence, derived⟩ := preparedContextAtRaw_history parent certified selected
  exact ⟨view, prepared, previous, blockView, tx, selected, derived, occurrence, digest⟩

/-- Shielded signing derives the same whole previous-output vector even
though it has no selected transparent input. -/
theorem preparedShieldedUseAtRaw_history {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous blockView tx,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      V5BlockOccurrence hash raw block blockView index view tx ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧ RealShieldedUse view use ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, selected, digest⟩ :=
    preparedShieldedUseAtRaw_spec_with_context (checked_history_projected parent).2.1 accepted
  obtain ⟨blockView, tx, occurrence, derived⟩ := preparedContextAtRaw_history parent certified selected
  exact ⟨view, prepared, previous, blockView, tx, selected, derived, occurrence, digest⟩

end V5SignatureDigest

namespace V6SignatureDigest

open Zcash.Transaction.SignatureDigest.V6 (ContextValid DigestSpec LegalHashType)

/-- The V6 path preserves the actual restricted selected view and accepts
only checked predecessor occurrences, including V6 predecessors. -/
theorem preparedContextAtRaw_history {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {view : Zcash.Transaction.V6.View}
    {prepared : Prepared} {previous : List Output}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (selected : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView tx original, V6BlockOccurrence hash raw block blockView index original view tx ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous := by
  obtain ⟨blockView, tx, original, occurrence, prefixProof, preparation, _, _, indexed⟩ := preparedContextAtRaw_source selected
  refine ⟨blockView, tx, original, occurrence,
    prepared_history_context parent certified preparation occurrence.projected indexed ?_⟩
  intro before earlier creator atTx
  obtain ⟨wire, actual, predecessor⟩ := prefixProof.atIndex before earlier
  have same := Option.some.inj (predecessor.dtoAt.symm.trans atTx)
  subst actual
  rcases predecessor.projection with legacy | ⟨v5, rfl, modern⟩ | ⟨v6, _, rfl, modern⟩
  · exact ⟨wire, originalTransaction_of_legacyPredecessor prefixProof.source predecessor.wireAt legacy⟩
  · exact ⟨.v5 v5, originalTransaction_of_v5BlockComputed modern⟩
  · exact ⟨.v6 v6, originalTransaction_of_v6BlockComputed modern⟩

/-- Both the independently specified ZIP 229 digest and the provenance
conclusion consume the same actual ordered vector, without changing hash
modes, request framing, or the effective branch policy. -/
theorem preparedTransparentAtRaw_history {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous blockView tx original,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      V6BlockOccurrence hash raw block blockView index original view tx ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
      request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
      request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
      LegalHashType request.hashType ∧ ContextValid view (transparentContext request previous) ∧
      DigestSpec hash view (transparentContext request previous) signature := by
  obtain ⟨view, prepared, previous, selected, digest⟩ :=
    preparedTransparentAtRaw_semantics_with_context (checked_history_projected parent).2.1 accepted
  obtain ⟨blockView, tx, original, occurrence, derived⟩ := preparedContextAtRaw_history parent certified selected
  exact ⟨view, prepared, previous, blockView, tx, original, selected, derived, occurrence, digest⟩

/-- The selected shielded authorization remains source-located. The digest
uses the same complete previous-output vector, including for a shielded use
of a transaction that also spends transparent coins. -/
theorem preparedShieldedUseAtRaw_history {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {primitives : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {state : State} {block : Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (parent : CheckedHistory.ExecutionHistory hash primitives blocks state)
    (certified : CertifiedBlocks sha hash (blocks.map recordedBlock))
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous blockView tx original span first last,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      HistoryDerivedContext sha hash (blocks.map recordedBlock) state raw block blockView index tx previous ∧
      V6BlockOccurrence hash raw block blockView index original view tx ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧ ShieldedUseAllowed view prepared use ∧
      preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span ∧
      ShieldedAuthorizationAt view use span ∧ BytesSpec 64 first span last ∧
      first.bytes = raw ∧ first.limit = view.cursor.limit ∧ ContextValid view (shieldedContext previous) ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, span, first, last, selected, digest⟩ :=
    preparedShieldedUseAtRaw_semantics_with_context (checked_history_projected parent).2.1 accepted
  obtain ⟨blockView, tx, original, occurrence, derived⟩ := preparedContextAtRaw_history parent certified selected
  exact ⟨view, prepared, previous, blockView, tx, original, span, first, last, selected, derived, occurrence, digest⟩

end V6SignatureDigest
end Zcash.Validation.Historical
