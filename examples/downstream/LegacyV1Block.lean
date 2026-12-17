module

public import Zcash.Validation.Historical.V1BlockProjectionProofs

public section

namespace Downstream.LegacyV1Block

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Validation.Historical.V1BlockProjection
open Zcash.Validation.Historical.BlockProjection

/-- A consumer can use exact whole-payload decoding as an independent source
statement without importing a test fixture, native worker, or supplied spans. -/
theorem decode_exact_source (digests : Digests) (cursor : Cursor)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View) :
    decodeExact digests cursor = .ok (block, view) ↔
      SourceV1BlockFields digests cursor block view :=
  decodeExact_iff digests cursor block view

/-- From one complete original payload, an in-range index yields both the
independent occurrence and the exact-restricted V1 historical fields for the
same ordered transaction. -/
theorem indexed_projection_from_payload (digests : Digests) (raw : ByteArray)
    (block : Zcash.Primitives.Historical.Block) (view : Zcash.Block.V1.View)
    (index : Nat) (sourceView : Zcash.Transaction.V1.View)
    (decoded : decodeExact digests ⟨raw, 0, raw.size⟩ = .ok (block, view))
    (indexed : view.transactions[index]? = some sourceView) :
    ∃ transaction, block.transactions[index]? = some transaction ∧
      Zcash.Validation.Historical.V1Projection.AtBlockIndex Zcash.Block.V1.Occurs
        digests.transactionId raw index sourceView.span transaction := by
  exact atBlockIndex_binding ((decodeExact_iff digests ⟨raw, 0, raw.size⟩ block view).mp decoded)
    indexed

/-- A supplied native record is accepted only when it is the complete record
that the source derivation constructs. -/
theorem native_record_source (digests : Digests) (cursor : Cursor)
    (native block : Zcash.Primitives.Historical.Block) :
    check digests cursor native = .ok block ↔
      SourceV1Block digests cursor block ∧ native = block :=
  check_iff digests cursor native block

end Downstream.LegacyV1Block
