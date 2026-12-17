module

public import Zcash.Validation.Historical.SupportedBlockProjectionProofs

public section

namespace Downstream.OverwinterBlock

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.SupportedBlockProjection

/-- From exact whole-payload supported decoding, a consumer obtains an indexed
V3 occurrence, all retained V3 discriminators and expiry, and the exact size
and transaction-ID preimage without supplying transaction boundaries.  This is
independent of native parsing, expiry admission, and digest implementation. -/
theorem v3_occurrence_from_payload (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Supported.View)
    (index : Nat) (sourceView : Zcash.Transaction.V3.View)
    (decoded : decodeExact digests ⟨raw, 0, raw.size⟩ = .ok (block, view))
    (indexed : view.transactions[index]? = some (.v3 sourceView)) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
        digests.transactionId raw index sourceView.span transaction ∧
      transaction.hash = digests.transactionId (sourceView.span.extract raw) ∧
      transaction.rawSize = (sourceView.span.extract raw).size ∧
      transaction.version = Int.ofNat sourceView.version.raw ∧
      transaction.overwintered = sourceView.version.overwintered ∧
      transaction.versionGroupId = sourceView.groupId.toNat ∧
      transaction.expiryHeight = sourceView.expiryHeight.toNat ∧
      transaction.consensusBranchId = none ∧ transaction.authDigest = none := by
  have source := (decodeExact_iff digests ⟨raw, 0, raw.size⟩ block view).mp decoded
  obtain ⟨wire, fields, _⟩ := source
  obtain ⟨transaction, lookup, derived⟩ := fields.at indexed
  have cursorEq := restrictedCursor_eq_of_block wire indexed
  have projection := derived.toSupportedProjection
  have binding := transaction_binding derived
  have v3Fields := derived.v3_fields_binding
  refine ⟨transaction, lookup, ?_, ?_, ?_, v3Fields⟩
  · refine ⟨⟨view, .v3 sourceView, wire, indexed, rfl⟩, ?_⟩
    simpa [cursorEq, Zcash.Transaction.Supported.View.span] using
      (show Zcash.Validation.Historical.SupportedProjection.SourceFields digests.transactionId
        (restrictedCursor (.v3 sourceView)) transaction from
          ⟨restrictedView (.v3 sourceView), projection⟩)
  · simpa [cursorEq, Zcash.Transaction.Supported.View.span,
      Zcash.Validation.Historical.LegacyProjection.originalBytes,
      Zcash.Encoding.Fields.Span.extract] using binding.2.1
  · simpa [cursorEq, Zcash.Transaction.Supported.View.span,
      Zcash.Validation.Historical.LegacyProjection.originalBytes,
      Zcash.Encoding.Fields.Span.extract] using binding.2.2

end Downstream.OverwinterBlock
