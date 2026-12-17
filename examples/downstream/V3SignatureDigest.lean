module

public import Zcash.Transaction.SignatureDigest.V3.BatchProofs
public import Zcash.Transaction.SignatureDigest.V3.IndexedOriginalProofs
public import Zcash.Transaction.SignatureDigest.V3.Noninterference

public section

namespace Downstream.V3SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest (Context)
open Zcash.Transaction.SignatureDigest.V3

/-- The caller supplies only an exact interval, signing context and a primitive
exchange. Lean chooses the messages, checks replies, and returns both the raw
digest and the original source view. The exchange must be truthful for a
cryptographic claim; transport success alone is not that claim. -/
def calculate (exchange : List Batch.Request → IO (List Batch.Reply))
    (job occurrence : Nat) (original : ByteArray) (start stop : Nat) (context : Context) :
    IO (Except Batches.Error (Digest × Zcash.Transaction.V3.View)) :=
  Batches.decodeExactM exchange job occurrence (⟨original, start, stop⟩ : Cursor) context

/-- A real V3 byte layout, not an admission fixture. With an honest primitive
provider the checked exchange returns its no-input NONE digest. -/
def minimalNone (exchange : List Batch.Request → IO (List Batch.Reply)) :
    IO (Except Batches.Error (Digest × Zcash.Transaction.V3.View)) :=
  let bytes : ByteArray := ⟨#[3, 0, 0, 0x80, 0x70, 0x82, 0xc4, 3, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  calculate exchange 0 0 bytes 0 bytes.size ⟨0x5ba81b19, 2, .noTransparentInput⟩

/-- Consumers can prove completion and the exact returned interval from the
wire grammar and operational bounds, without assuming a digest or result. -/
theorem ideal_from_exact_bytes (hash : Interpretation) (cursor : Cursor) (context : Context)
    (view : Zcash.Transaction.V3.View)
    (wire : Zcash.Transaction.V3.ViewWireSpec cursor view { cursor with position := cursor.limit })
    (ready : Batches.ExactContextWithin hash view context) :
    ∃ digest, Batches.decodeExact (Batch.ideal hash) 0 0 cursor context = .ok (digest, view) ∧
      view.span.start = cursor.position ∧ view.span.stop = cursor.limit ∧
      DigestSpec hash view context digest := by
  obtain ⟨digest, specified, returned⟩ := Batches.decodeExact_ideal hash 0 0 cursor context view wire ready
  exact ⟨digest, returned, wire.2.1, wire.2.2.1, specified⟩

/-- Compose the exact staged theorem with a normal output lookup. The selected
bytes come from the supplied source, not a cursor or serialization supplied by
the caller. -/
theorem selected_output_from_exact_digest (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (cursor : Cursor) (context : Context) {view : Zcash.Transaction.V3.View} {digest : Digest}
    (ready : Batches.ExactContextWithin hash view context)
    (computed : Batches.decodeExact exchange 0 0 cursor context = .ok (digest, view))
    {index : Nat} {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (selected : view.outputs[index]? = some output) :
    ∃ (before after : Cursor),
      Zcash.Transaction.Transparent.Wire.OutputWireSpec before output after ∧ before.bytes = cursor.bytes ∧
      ∀ bytes, OutputBytes view output bytes ↔ bytes = cursor.bytes.extract before.position after.position := by
  have wire := ((Batches.decodeExact_truthful_iff hash exchange truth 0 0 cursor context view digest ready).mp computed).1
  have backing : view.bytes = cursor.bytes := congrArg Cursor.bytes wire.1
  obtain ⟨_, _, _, before, after, _, _, _, entry, original, _, bytes⟩ :=
    (exactWire_at_view wire).outputBytes_original_at selected
  exact ⟨before, after, entry, original.trans backing, by simpa only [backing] using bytes⟩

/-- For NONE the output digest slot is literal zero32, regardless of the
outputs or even the chosen interpretation of BLAKE2b on an empty message. -/
theorem none_output_slot (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) (prevouts sequences outputs joinSplits : Digest)
    (mode : isNone context.rawHashType = true)
    (committed : ComponentSelection hash view context prevouts sequences outputs joinSplits) :
    outputs = zero :=
  componentSelection_outputs_zero_of_none mode committed

end Downstream.V3SignatureDigest
