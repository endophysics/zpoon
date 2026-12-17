module

import Zcash.Transaction.EffectiveV2.Exec
meta import Zcash.Transaction.EffectiveV2.Exec

namespace Tests.WireEffectiveV2

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Transaction.EffectiveV2

private def cursor (bytes : ByteArray) : Cursor :=
  { bytes, position := 0, limit := bytes.size }

private def raw2 : VersionWord.Word := { original := UInt32.ofNat 2 }
private def raw4 : VersionWord.Word := { original := UInt32.ofNat 4 }

private def emptyRaw4 : ByteArray :=
  ByteArray.mk #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def emptyRaw4Value : Value :=
  { version := raw4, inputs := [], outputs := [], lockTime := 0,
    joinSplits := [], authorization := none }

-- Raw aliases retain their original word while using the same effective-V2 body.
#guard match decodeExact (cursor emptyRaw4) with
  | .ok view =>
    view.version == raw4 && view.span.stop == 11 && view.materialize == emptyRaw4Value
  | .error _ => false

#guard encode emptyRaw4Value == some emptyRaw4

-- The checked body decoder refuses V1 and flagged words while retaining the
-- precise original word in its unsupported-format outcome.
#guard match decodePrefix (cursor (ByteArray.mk #[1, 0, 0, 0])) with
  | .error (.unsupportedVersion word) => word.original == UInt32.ofNat 1
  | _ => false

#guard match decodePrefix (cursor (ByteArray.mk #[2, 0, 0, 128])) with
  | .error (.unsupportedVersion word) => word.original == UInt32.ofNat 0x80000002
  | _ => false

-- Independent fixed endpoint witness for the conditional tail: the 1,802-byte
-- JoinSplit plus its unique 96-byte transaction authorization must be consumed.
private def oneJoinSplitWithTail : ByteArray :=
  (ByteArray.mk #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) ++ ByteArray.mk (Array.replicate 1898 0)

#guard oneJoinSplitWithTail.size == 1909

#guard match decodeExact (cursor oneJoinSplitWithTail) with
  | .ok view => view.span.stop == 1909 && view.joinSplits.length == 1 && view.authorization.isSome
  | .error _ => false

-- Removing one authorization byte turns the same otherwise framed prefix into
-- a truncated transaction, rather than an invented tail or a successful exact parse.
#guard match decodeExact (cursor (oneJoinSplitWithTail.extract 0 1908)) with
  | .error (.malformed .truncated) => true
  | _ => false

-- The checked writer refuses both inconsistent presence directions, even if
-- the supplied authorization itself has the right widths.
#guard match decodeExact (cursor oneJoinSplitWithTail) with
  | .ok view =>
    encode { view.materialize with authorization := none } == none &&
      encode { emptyRaw4Value with authorization := view.materialize.authorization } == none
  | .error _ => false

-- The nonempty count must be both canonical and feasible before budget refusal.
#guard match decodeExact (cursor ((oneJoinSplitWithTail.extract 0 10) ++ ByteArray.mk #[0xfd, 0, 0])),
    decodeExactWithBudget ⟨0, 0, 0⟩ (cursor (oneJoinSplitWithTail.extract 0 11)) with
  | .error (.malformed .nonCanonical), .error (.malformed .truncated) => true
  | _, _ => false

-- Canonical CompactSize 0xfd 0xfd 0x00 counts 253 distinct occurrences.
-- The count spans three bytes; each signed-i64/empty-script output takes nine.
private def wideOutputCount : ByteArray :=
  ByteArray.mk (#[2, 0, 0, 0, 0, 0xfd, 0xfd, 0] ++ Array.replicate 2282 0)

#guard match decodeExact (cursor wideOutputCount),
    decodePrefixWithBudget ⟨0, 252, 0⟩ (cursor wideOutputCount) with
  | .ok view, .error .resourceRefused =>
    decide (view.span = ⟨0, 2290⟩ ∧ view.outputs.length = 253 ∧
      view.outputs[0]?.map (·.scriptPubKey) = some ⟨17, 17⟩ ∧
      view.outputs[252]?.map (·.scriptPubKey) = some ⟨2285, 2285⟩)
  | _, _ => false

-- A nonempty raw-four alias exercises the BCTV14 width (not Groth16).
-- Distinct opaque marker bytes survive locality and checked re-encoding.
#guard (
  let tx := (oneJoinSplitWithTail.set! 0 4).set! 315 0x91
  let tx := (tx.set! 611 0x22).set! 1212 0x33
  let tx := (tx.set! 1813 0x44).set! 1845 0x55
  let source : Cursor := ⟨ByteArray.mk #[0xa1, 0xa2] ++ tx, 2, 1911⟩
  let replacement : Cursor := ⟨ByteArray.mk #[0xb1, 0xb2] ++ tx ++ ByteArray.mk #[0xff], 2, 1912⟩
  match decodeExact source, decodePrefix replacement with
  | .ok exactView, .ok (prefixView, endCursor) =>
    exactView.version == raw4 && exactView.span == ⟨2, 1911⟩ &&
      endCursor.position == 1911 && endCursor.limit == 1912 &&
      prefixView == exactView.replaceSource replacement &&
      prefixView.materialize == exactView.materialize &&
      encode prefixView.materialize == some tx
  | _, _ => false)

end Tests.WireEffectiveV2
