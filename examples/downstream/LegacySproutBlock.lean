module

public import Zcash.Validation.Historical.LegacyBlockProjectionProofs

public section

namespace Downstream.LegacySproutBlock

open Zcash.Encoding.Fields (Cursor)
open Zcash.Validation.Historical.LegacyBlockProjection

/-- Given an exact whole-payload mixed-block derivation and a selected
Effective-V2 entry, the consumer obtains its historical fields, exact digest
input, and unflagged historical effective version, without supplying a
transaction boundary. This assumes the mixed decoder result, not native parsing,
amount admission, or a particular digest implementation. -/
theorem effectiveV2_occurrence_from_payload (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.Legacy.View)
    (index : Nat) (sourceView : Zcash.Transaction.EffectiveV2.View)
    (decoded : decodeExact digests ⟨raw, 0, raw.size⟩ = .ok (block, view))
    (indexed : view.transactions[index]? = some (.effectiveV2 sourceView)) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.LegacyProjection.AtBlockIndex Zcash.Block.Legacy.Occurs
        digests.transactionId raw index sourceView.span transaction ∧
      transaction.hash = digests.transactionId (sourceView.span.extract raw) ∧
      transaction.rawSize = (sourceView.span.extract raw).size ∧
      sourceView.version.overwintered = false ∧
      Zcash.Transaction.VersionWord.SourceEffective sourceView.version 2 := by
  have framed := (decodeExact_iff digests ⟨raw, 0, raw.size⟩ block view).mp decoded
  obtain ⟨transaction, lookup, occurrence⟩ := atBlockIndex_binding framed indexed
  obtain ⟨_, source⟩ := occurrence.2
  obtain ⟨_, identifier, extent⟩ :=
    Zcash.Validation.Historical.LegacyProjection.original_binding source
  have wire : Zcash.Transaction.EffectiveV2.ViewWireSpec sourceView.cursor sourceView sourceView.next :=
    (Zcash.Block.Legacy.ViewWireSpec.transaction_at framed.1 indexed).1
  have layout :=
    (Zcash.Transaction.EffectiveV2.selectsEffectiveV2_sourceEffective sourceView.version).mp wire.selected
  exact ⟨transaction, lookup, occurrence, identifier, extent, layout⟩

end Downstream.LegacySproutBlock
