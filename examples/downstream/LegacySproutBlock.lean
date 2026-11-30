import Zcash.Validation.Historical.LegacyBlockProjectionProofs

namespace Downstream.LegacySproutBlock

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.LegacyBlockProjection

/-- Given an exact whole-payload mixed-block derivation and a selected
Effective-V2 entry, the consumer obtains its historical fields and exact
digest/input source binding without supplying a transaction boundary. This is a
source-framing theorem only: it assumes the mixed decoder result and makes no
claim about native parsing, amount admission, or hash implementation. -/
theorem effectiveV2_occurrence_from_payload (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Legacy.View)
    (index : Nat) (sourceView : Zcash.Transaction.EffectiveV2.View)
    (decoded : decodeExact digests ⟨raw, 0, raw.size⟩ = .ok (block, view))
    (indexed : view.transactions[index]? = some (.effectiveV2 sourceView)) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.LegacyProjection.AtBlockIndex Zcash.Block.Legacy.Occurs
        digests.transactionId raw index sourceView.span transaction ∧
      transaction.hash = digests.transactionId (sourceView.span.extract raw) ∧
      transaction.rawSize = (sourceView.span.extract raw).size := by
  have framed := (decodeExact_iff digests ⟨raw, 0, raw.size⟩ block view).mp decoded
  obtain ⟨transaction, lookup, occurrence⟩ := atBlockIndex_binding framed indexed
  obtain ⟨_, source⟩ := occurrence.2
  obtain ⟨_, identifier, extent⟩ :=
    Zcash.Validation.Historical.LegacyProjection.original_binding source
  exact ⟨transaction, lookup, occurrence, identifier, extent⟩

end Downstream.LegacySproutBlock
