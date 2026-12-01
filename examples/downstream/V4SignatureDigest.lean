import Zcash.Transaction.SignatureDigest.V4.BatchProofs
import Zcash.Transaction.SignatureDigest.V4.SourceBytes

namespace Downstream.V4SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest (Context)
open Zcash.Transaction.SignatureDigest.V4

/-- The caller supplies raw bytes and an explicit signing context. The checked
exchange gets only BLAKE2b requests; successful transport does not establish
primitive truth, script fidelity, signature validity or transaction admission. -/
def calculate (exchange : List Batch.Request → IO (List Batch.Reply))
    (original : ByteArray) (start stop limit : Nat) (context : Context) :
    IO (Except Batches.Error (Digest × Zcash.Transaction.V4.View)) :=
  Batches.decodeExactM exchange 0 0 ⟨original, start, stop⟩ context limit

/-- This minimal V4 wire transaction is a raw signing example, not an admission
fixture. NONE with ACP has no active components and requests only the final hash. -/
def minimalNone (exchange : List Batch.Request → IO (List Batch.Reply)) :
    IO (Except Batches.Error (Digest × Zcash.Transaction.V4.View)) :=
  let original := ByteArray.mk #[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  calculate exchange original 0 original.size Batch.maxInputBytes ⟨0x76b809bb, 0x82, .noTransparentInput⟩

/-- A normal indexed lookup in the view returned by the staged endpoint
identifies the exact original output interval and its complete serialization. -/
theorem output_from_exact_digest (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (cursor : Cursor) (context : Context) (limit : Nat) {view : Zcash.Transaction.V4.View} {digest : Digest}
    (ready : Batches.ExactContextWithin hash view context limit)
    (computed : Batches.decodeExact exchange 0 0 cursor context limit = .ok (digest, view))
    {index : Nat} {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (selected : view.outputs[index]? = some output) :
    DigestSpec hash view context digest ∧
      ∃ (before after : Cursor),
        Zcash.Transaction.Transparent.Wire.OutputWireSpec before output after ∧ before.bytes = cursor.bytes ∧
        cursor.bytes.extract before.position after.position =
          Zcash.Transaction.Transparent.Wire.appendOutput ByteArray.empty
            (Zcash.Transaction.Transparent.Wire.OutputView.materialize cursor.bytes output) := by
  obtain ⟨wire, specified⟩ :=
    (Batches.decodeExact_truthful_iff hash exchange truth 0 0 cursor context view digest limit ready).mp computed
  obtain ⟨_, _, _, before, after, _, _, _, entry, _, _, _, backing, _, _, _, _, _, original⟩ :=
    wire.output_original_at selected
  exact ⟨specified, before, after, entry, backing, original⟩

end Downstream.V4SignatureDigest
