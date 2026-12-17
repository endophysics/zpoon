module

import Zcash.Transaction.V1.Exec
import Zcash.Validation.Historical.V1BlockProjectionExec

namespace Tests.WireV1BlockCoupled

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Validation.Historical.V1BlockProjection
open Zcash.Validation.Historical.BlockProjection

-- Two independently framed ten-byte bodies. Keep the enclosing limit on
-- both prefix views; widening the first projection will consume both bodies.
private def bodies : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 0, 0x12, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0x34, 0, 0, 0]⟩

private def first : V1.View := ⟨⟨bodies, 0, 20⟩, ⟨0, 10⟩, ⟨1⟩, [], [], 0x12⟩
private def second : V1.View := ⟨⟨bodies, 10, 20⟩, ⟨10, 20⟩, ⟨1⟩, [], [], 0x34⟩

private def digests : Digests where
  rawSha256 bytes := BitVec.ofNat 256 bytes.size
  headerId bytes := BitVec.ofNat 256 bytes.size
  transactionId bytes := BitVec.ofNat 256 (bytes.size * 256 + bytes[6]!.toNat)

private def transactionBindings : Option (List (Nat × Nat)) :=
  match projectTransactions digests 0 [first, second] with
  | .error _ => none
  | .ok transactions => some (transactions.map fun tx => (tx.hash.toNat, tx.rawSize))

-- Fix both independently expected framing steps and the exact projected
-- preimage/size of each one. The ordinary whole-block fixture also checks
-- indexing and all script spans starting from a complete header.
private def framed (cursor : Cursor) : Option (Span × UInt32) :=
  match V1.decodePrefix cursor with
  | .ok (view, _) => some (view.span, view.lockTime)
  | .error _ => none
theorem fixed_block_tx_extents :
    framed ⟨bodies, 0, 20⟩ = some (⟨0, 10⟩, 0x12) ∧
    framed ⟨bodies, 10, 20⟩ = some (⟨10, 20⟩, 0x34) ∧
    transactionBindings = some [(2578, 10), (2612, 10)] := by
  decide

end Tests.WireV1BlockCoupled
