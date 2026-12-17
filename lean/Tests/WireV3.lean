module

import Tests.WireV1BlockFixtures
import Zcash.Block.Supported.Exec
meta import Tests.WireV1BlockFixtures
meta import Zcash.Block.Supported.Exec

namespace Tests.WireV3

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction

private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

-- Input bytes are independent of all transaction writers.
private def v3Envelope : Array UInt8 := #[3, 0, 0, 0x80, 0x70, 0x82, 0xc4, 0x03]
private def emptyV3 : ByteArray :=
  ⟨v3Envelope ++ #[0, 0, 0x34, 0x12, 0, 0, 0x78, 0x56, 0, 0, 0]⟩
private def v4Envelope : Array UInt8 := #[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89]
private def emptyV4 : ByteArray :=
  ⟨v4Envelope ++ #[0, 0, 0x34, 0x12, 0, 0, 0x78, 0x56, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def v1 : ByteArray := ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def effectiveV2 (word : Array UInt8) : ByteArray := ⟨word ++ #[0, 0, 0, 0, 0, 0, 0]⟩
private def alias3 := effectiveV2 #[3, 0, 0, 0]

#guard match Supported.decodeExact (exact v1) with
  | .ok (.legacy (.v1 view)) => view.span.stop == 10
  | _ => false

#guard [effectiveV2 #[2, 0, 0, 0], alias3, effectiveV2 #[0xff, 0xff, 0xff, 0x7f]].zip
    [2, 3, 0x7fffffff] |>.all fun (bytes, word) =>
  match Supported.decodeExact (exact bytes) with
  | .ok (.legacy (.effectiveV2 view)) => view.version.raw == word && view.span.stop == 11
  | _ => false

#guard match Supported.decodeExact (exact emptyV3) with
  | .ok (.v3 view) =>
    view.version.original == 0x80000003 && view.groupId == 0x03c48270 &&
      view.lockTime == 4660 && view.expiryHeight == 22136 && view.span.stop == 19 &&
      view.groupSpan == ⟨4, 8⟩ && view.expirySpan == ⟨14, 18⟩ &&
      view.authorization.isNone && V3.encode view.materialize == some emptyV3
  | _ => false

#guard match Supported.decodeExact (exact emptyV4) with
  | .ok (.v4 view) =>
    view.version.original == 0x80000004 && view.groupId == 0x892f2085 &&
      view.lockTime == 4660 && view.expiryHeight == 22136 && view.saplingBalance == 0 &&
      view.span.stop == 29 && view.groupSpan == ⟨4, 8⟩ &&
      view.expirySpan == ⟨14, 18⟩ && view.balanceSpan == ⟨18, 26⟩ &&
      view.spends.isEmpty && view.saplingOutputs.isEmpty && view.joinSplits.isEmpty &&
      view.authorization.isNone && view.bindingSig.isNone && V4.encode view.materialize == some emptyV4
  | _ => false

#guard match Supported.decodeExact (exact (emptyV3 ++ alias3)) with
  | .error .trailingBytes => true
  | _ => false

private def unsupported (bytes : Array UInt8) (word : UInt32) (group : Option UInt32) : Bool :=
  match Supported.decodePrefix (exact ⟨bytes⟩) with
  | .error (.unsupported envelope) => envelope.version.original == word && envelope.groupId == group
  | _ => false

#guard unsupported #[0, 0, 0, 0] 0 none
#guard unsupported #[0, 0, 0, 0x80, 0, 0, 0, 0] 0x80000000 (some 0)
#guard unsupported (v3Envelope.set! 0 1) 0x80000001 (some 0x03c48270)
#guard unsupported (v3Envelope.set! 0 2) 0x80000002 (some 0x03c48270)
#guard unsupported #[3, 0, 0, 0x80, 0, 0, 0, 0] 0x80000003 (some 0)
#guard unsupported (v3Envelope.set! 4 0x71) 0x80000003 (some 0x03c48271)
#guard unsupported (v4Envelope.set! 4 0x86) 0x80000004 (some 0x892f2086)
#guard unsupported #[5, 0, 0, 0x80, 0x70, 0x82, 0xc4, 0x03] 0x80000005 (some 0x03c48270)
#guard unsupported #[6, 0, 0, 0x80, 0x99, 0xb6, 0x84, 0xd8] 0x80000006 (some 0xd884b699)

#guard match Supported.decodePrefix (exact ⟨#[5, 0, 0, 0x80, 0x0a, 0x27, 0xa7, 0x26]⟩) with
  | .error (.v5 (.malformed .truncated)) => true
  | _ => false

#guard match Supported.decodePrefix (exact ⟨#[6, 0, 0, 0x80, 0x98, 0xb6, 0x84, 0xd8]⟩) with
  | .error (.v6 (.malformed .truncated)) => true
  | _ => false

#guard match Supported.decodePrefix (exact ⟨#[3, 0, 0]⟩) with
  | .error (.envelope (.version .truncated)) => true
  | _ => false

#guard [4, 5, 6, 7].all fun stop =>
  match Supported.decodePrefix (exact ((ByteArray.mk v3Envelope).extract 0 stop)) with
  | .error (.envelope (.group .truncated)) => true
  | _ => false

#guard match Supported.decodeExact (exact ⟨v3Envelope⟩) with
  | .error (.v3 (.malformed .truncated)) => true
  | _ => false

-- The V4 envelope is selected by the current union but V3's standalone reader
-- must still refuse it before interpreting a body.
#guard match Supported.decodeExact (exact ⟨v4Envelope⟩), V3.decodePrefix (exact ⟨v4Envelope⟩) with
  | .error (.v4 (.malformed .truncated)), .error (.unsupported envelope) =>
    envelope.version.original == 0x80000004 && envelope.groupId == some 0x892f2085
  | _, _ => false

-- All four-byte expiry words are structural; only the separate, height-scoped
-- historical predicates implement timing admissibility.
private def expiry (wire : Array UInt8) (value : UInt32) (inRange : Bool) : Bool :=
  let transaction : ByteArray := ⟨v3Envelope ++ #[0, 0, 0, 0, 0, 0] ++ wire ++ #[0]⟩
  match V3.decodeExact (exact transaction) with
  | .ok view => view.expiryHeight == value &&
    Historical.expiryHeightInRange view.version.overwintered value.toNat == inRange &&
    V3.encode view.materialize == some transaction
  | _ => false

#guard expiry #[0, 0, 0, 0] 0 true && !Historical.expired 500000000 0
#guard expiry #[1, 0, 0, 0] 1 true && !Historical.expired 1 1 && Historical.expired 2 1
#guard expiry #[0xff, 0x64, 0xcd, 0x1d] 499999999 true
#guard expiry #[0x00, 0x65, 0xcd, 0x1d] 500000000 false
#guard expiry #[0xff, 0xff, 0xff, 0xff] 0xffffffff false

-- 253 canonical outputs of 9 bytes; the three-byte count advances exactly to
-- the first output. A feasible count can still exceed a local traversal budget.
private def wideOutputs : ByteArray :=
  ⟨v3Envelope ++ #[0, 0xfd, 0xfd, 0] ++ Array.replicate 2286 0⟩

#guard match V3.decodeExact (exact wideOutputs), V3.decodeExactWithBudget ⟨0, 252, 0⟩ (exact wideOutputs) with
  | .ok view, .error .resourceRefused =>
    view.outputs.length == 253 && view.span.stop == 2298 &&
      view.outputs[0]?.map (·.scriptPubKey) == some ⟨21, 21⟩ &&
      view.outputs[252]?.map (·.scriptPubKey) == some ⟨2289, 2289⟩ &&
      view.expirySpan == ⟨2293, 2297⟩
  | _, _ => false

#guard match V3.decodePrefix (exact ⟨v3Envelope ++ #[0, 0xfd, 1, 0]⟩) with
  | .error (.malformed .nonCanonical) => true
  | _ => false

private def oneJoinSplit : ByteArray :=
  let bytes : ByteArray := ⟨(emptyV3.data.set! 18 1) ++ Array.replicate 1898 0⟩
  (((bytes.set! 323 0x91).set! 619 0x34).set! 1220 0x56).set! 1821 0x78

#guard match V3.decodeExact (exact (oneJoinSplit.extract 0 1916)) with
  | .error (.malformed .truncated) => true
  | _ => false

#guard (
  let left : ByteArray := ⟨#[0x41, 0x31]⟩ ++ oneJoinSplit
  let right : ByteArray := ⟨#[0x42, 0x32]⟩ ++ oneJoinSplit ++ alias3
  let replacement : Cursor := ⟨right, 2, right.size⟩
  match V3.decodeExact ⟨left, 2, left.size⟩, V3.decodePrefix replacement, V3.decodeExact replacement with
  | .ok first, .ok (second, next), .error (.malformed .trailingBytes) =>
    first.span == ⟨2, 1919⟩ && first.groupSpan == ⟨6, 10⟩ && first.expirySpan == ⟨16, 20⟩ &&
      first.joinSplits.length == 1 && first.authorization.isSome &&
      second == first.replaceSource replacement && second.materialize == first.materialize &&
      V3.encode { second.materialize with authorization := none } == none &&
      V3.encode second.materialize == some oneJoinSplit &&
      match Supported.decodeExact next with
      | .ok (.legacy (.effectiveV2 following)) => following.version.raw == 3 && following.span.stop == right.size
      | _ => false
  | _, _, _ => false)

private def header := Tests.WireV1BlockFixtures.header
private def mixedOld : ByteArray := header ++ ⟨#[3]⟩ ++ v1 ++ alias3 ++ emptyV3
private def mixed : ByteArray := header ++ ⟨#[4]⟩ ++ v1 ++ alias3 ++ emptyV3 ++ emptyV4

-- The old three-way frame remains byte-identical through the expanded union.
#guard match Zcash.Block.Supported.decodeExact (exact mixedOld) with
  | .ok block =>
    let start := header.size + 1
    match block.transactions with
    | [.legacy (.v1 first), .legacy (.effectiveV2 second), .v3 third] =>
      first.span == ⟨start, start + 10⟩ && second.span == ⟨start + 10, start + 21⟩ &&
        third.span == ⟨start + 21, start + 40⟩ && second.version.raw == 3 &&
        Zcash.Block.Supported.encode (Zcash.Block.Supported.View.materialize block) == some mixedOld
    | _ => false
  | _ => false

#guard match Zcash.Block.Supported.decodeExact (exact mixed) with
  | .ok block =>
    let start := header.size + 1
    match block.transactions with
    | [.legacy (.v1 first), .legacy (.effectiveV2 second), .v3 third, .v4 fourth] =>
      first.span == ⟨start, start + 10⟩ && second.span == ⟨start + 10, start + 21⟩ &&
        third.span == ⟨start + 21, start + 40⟩ && fourth.span == ⟨start + 40, start + 69⟩ &&
        second.version.raw == 3 && fourth.saplingBalance == 0 &&
        Zcash.Block.Supported.encode (Zcash.Block.Supported.View.materialize block) == some mixed
    | _ => false
  | _ => false

#guard match Zcash.Block.Supported.decodeExactWithBudget 3 (exact mixed) with
  | .error .resourceRefused => true
  | _ => false

-- A complete V4 envelope is selected at the actual failing ordinal, so a
-- missing body remains a local malformed truncation rather than unsupported.
#guard match Zcash.Block.Supported.decodeExact
    (exact (header ++ ⟨#[2]⟩ ++ emptyV3 ++ ⟨v4Envelope⟩)) with
  | .error (.transaction 1 (.v4 (.malformed .truncated))) => true
  | _ => false

#guard match Zcash.Block.Supported.decodeExact
    (exact (header ++ ⟨#[2]⟩ ++ emptyV3 ++ ⟨#[3, 0, 0, 0x80, 0x70, 0x82, 0xc4]⟩)) with
  | .error (.transaction 1 (.envelope (.group .truncated))) => true
  | _ => false

end Tests.WireV3
