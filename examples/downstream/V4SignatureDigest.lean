module

public import Zcash.Proofs

public section

namespace Downstream.V4SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest (Context)
open Zcash.Transaction.SignatureDigest.V4
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V4SignatureDigest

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

/-- A public consumer can use the binding corollary for an output-only V4
transaction: no Spend is required, while the exact block occurrence, selected
branch, and ZIP 243 digest remain bound. -/
theorem output_only_binding_block_bound
    {digests : SupportedBlockProjection.Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared} {hash : Interpretation} {digest : Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (outputOnly : (restrictedV4View view).spends = [] ∧
      (restrictedV4View view).saplingOutputs ≠ [])
    (executed : bindingDigest hash (restrictedV4View view) prepared = .ok digest) :
    (restrictedV4View view).spends = [] ∧
      BlockBoundAuthorizationDigest occurrence preparation hash digest := by
  have authorization : RealBindingAuthorization (restrictedV4View view) :=
    ViewWireSpec.real_binding_authorization (V4BlockOccurrence.restricted_v4_source occurrence)
      (.inr outputOnly.2)
  exact ⟨outputOnly.1,
    (bindingDigest_block_binding occurrence preparation authorization executed).2⟩

end Downstream.V4SignatureDigest
