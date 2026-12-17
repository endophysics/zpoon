module

import Tests.WireV1BlockFixtures
import Zcash.Block.Supported.Exec
import Zcash.Transaction.V3.Exec
import Zcash.Transaction.V4.Exec
meta import Tests.WireV1BlockFixtures
meta import Zcash.Block.Supported.Exec
meta import Zcash.Transaction.V3.Exec
meta import Zcash.Transaction.V4.Exec

namespace Tests.WireV4

open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Transaction
private def authorizationSpanMatches
    (authorization : Option Zcash.Transaction.JoinSplitAuthorization.AuthorizationView)
    (start stop : Nat) : Bool :=
  match authorization with
  | some value => value.publicKey.start == start && value.signature.stop == stop
  | none => false


private def exact (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

-- These footprints are authored directly from the V4 ordered grammar, rather
-- than from any transaction writer.
private def v4Envelope : Array UInt8 := #[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89]
private def v4Head : Array UInt8 :=
  v4Envelope ++ #[0, 0, 0x34, 0x12, 0, 0, 0x78, 0x56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def emptyV4 : ByteArray := ⟨v4Head ++ #[0, 0, 0]⟩
private def v1 : ByteArray := ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def raw4 : ByteArray := ⟨#[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def emptyV3 : ByteArray :=
  ⟨#[3, 0, 0, 0x80, 0x70, 0x82, 0xc4, 0x03, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def spendRecord : Array UInt8 :=
  let bytes := Array.replicate 384 0
  (((((bytes.set! 0 0xa1).set! 32 0xa2).set! 64 0xa3).set! 96 0xa4).set! 128 0xa5).set! 320 0xa6

private def outputRecord : Array UInt8 :=
  let bytes := Array.replicate 948 0
  (((((bytes.set! 0 0xb1).set! 32 0xb2).set! 64 0xb3).set! 96 0xb4).set! 676 0xb5).set! 756 0xb6

private def groth16JoinSplit : Array UInt8 :=
  let bytes := Array.replicate 1698 0
  (((bytes.set! 0 0xc1).set! 304 0xc2).set! 496 0xc3).set! 1097 0xc4

private def joinSplitAuthorization : Array UInt8 :=
  let bytes := Array.replicate 96 0
  (bytes.set! 0 0xd1).set! 32 0xd2

private def bindingSignature : Array UInt8 :=
  (Array.replicate 64 0).set! 0 0xe1

private def spendOnly : ByteArray :=
  ⟨v4Head ++ #[1] ++ spendRecord ++ #[0, 0] ++ bindingSignature⟩

private def outputOnly : ByteArray :=
  ⟨v4Head ++ #[0, 1] ++ outputRecord ++ #[0] ++ bindingSignature⟩
private def spendOutput : ByteArray :=
  ⟨v4Head ++ #[1] ++ spendRecord ++ #[1] ++ outputRecord ++ #[0] ++ bindingSignature⟩


private def joinSplitOnly : ByteArray :=
  ⟨v4Head ++ #[0, 0, 1] ++ groth16JoinSplit ++ joinSplitAuthorization⟩

private def spendOutputJoinSplit : ByteArray :=
  ⟨v4Head ++ #[1] ++ spendRecord ++ #[1] ++ outputRecord ++ #[1] ++ groth16JoinSplit ++
    joinSplitAuthorization ++ bindingSignature⟩

#guard [emptyV4.size, spendOnly.size, outputOnly.size, spendOutput.size, joinSplitOnly.size,
  spendOutputJoinSplit.size] == [29, 477, 1041, 1425, 1823, 3219]

#guard match Zcash.Transaction.V4.decodeExact (exact emptyV4) with
  | .ok view =>
    view.version.original == 0x80000004 && view.groupId == 0x892f2085 &&
      view.lockTime == 4660 && view.expiryHeight == 22136 && view.saplingBalance == 0 &&
      view.span == ⟨0, 29⟩ && view.groupSpan == ⟨4, 8⟩ && view.expirySpan == ⟨14, 18⟩ &&
      view.balanceSpan == ⟨18, 26⟩ && view.authorization.isNone && view.bindingSig.isNone &&
      Zcash.Transaction.V4.encode view.materialize == some emptyV4
  | _ => false

-- The historical body has five counted vectors.  A canonical 253-output count
-- advances to the first output, while an explicit local budget can still stop
-- traversal independently of raw framing.
private def wideOutputs : ByteArray :=
  ⟨v4Envelope ++ #[0, 0xfd, 0xfd, 0] ++ Array.replicate 2277 0 ++
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

#guard match Zcash.Transaction.V4.decodeExact (exact wideOutputs),
    Zcash.Transaction.V4.decodeExactWithBudget
      { Zcash.Transaction.V4.Budget.forCursor (exact wideOutputs) with outputs := 252 }
      (exact wideOutputs) with
  | .ok view, .error .resourceRefused =>
    view.outputs.length == 253 && view.span.stop == 2308 &&
      view.outputs[0]?.map (·.scriptPubKey) == some ⟨21, 21⟩ &&
      view.outputs[252]?.map (·.scriptPubKey) == some ⟨2289, 2289⟩ &&
      view.expirySpan == ⟨2293, 2297⟩ && view.balanceSpan == ⟨2297, 2305⟩
  | _, _ => false

-- Each newly introduced shielded vector has an independent operational budget.
-- These complete bytes make structural framing feasible before the selected
-- resource refusal is observed.
#guard match
    Zcash.Transaction.V4.decodeExactWithBudget
      { Zcash.Transaction.V4.Budget.forCursor (exact spendOutputJoinSplit) with spends := 0 }
      (exact spendOutputJoinSplit),
    Zcash.Transaction.V4.decodeExactWithBudget
      { Zcash.Transaction.V4.Budget.forCursor (exact spendOutputJoinSplit) with saplingOutputs := 0 }
      (exact spendOutputJoinSplit),
    Zcash.Transaction.V4.decodeExactWithBudget
      { Zcash.Transaction.V4.Budget.forCursor (exact spendOutputJoinSplit) with joinSplits := 0 }
      (exact spendOutputJoinSplit),
    Zcash.Transaction.V4.decodeExactWithBudget
      (Zcash.Transaction.V4.Budget.forCursor (exact spendOutputJoinSplit))
      (exact spendOutputJoinSplit) with
  | .error .resourceRefused, .error .resourceRefused, .error .resourceRefused, .ok view =>
    view.spends.length == 1 && view.saplingOutputs.length == 1 && view.joinSplits.length == 1
  | _, _, _, _ => false

-- The three shielded count positions reject both noncanonical and incomplete
-- CompactSize encodings after the preceding V4 fields have been framed.
#guard match
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0xfd, 0xfc, 0]⟩),
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0, 0xfd, 0xfc, 0]⟩),
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0, 0, 0xfd, 0xfc, 0]⟩),
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0xfd]⟩),
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0, 0xfd]⟩),
    Zcash.Transaction.V4.decodeExact (exact ⟨v4Head ++ #[0, 0, 0xfd]⟩) with
  | .error (.malformed .nonCanonical), .error (.malformed .nonCanonical),
      .error (.malformed .nonCanonical), .error (.malformed .truncated),
      .error (.malformed .truncated), .error (.malformed .truncated) => true
  | _, _, _, _, _, _ => false

#guard match Zcash.Transaction.V4.decodePrefix (exact ⟨v4Envelope ++ #[0xfd, 0xfc, 0]⟩),
    Zcash.Transaction.V4.decodePrefix (exact ⟨v4Envelope ++ #[0xfe, 0xff, 0xff, 0, 0]⟩) with
  | .error (.malformed .nonCanonical), .error (.malformed .nonCanonical) => true
  | _, _ => false

-- The standalone V4 reader reaches the selected body and reports a body
-- truncation; V3 remains a different selected layout and cannot borrow it.
#guard match Zcash.Transaction.V4.decodeExact (exact ⟨v4Envelope⟩),
    Zcash.Transaction.V4.decodeSelected (Zcash.Transaction.V4.Budget.forCursor (exact ⟨v4Envelope⟩))
      (exact ⟨v4Envelope⟩) { original := 0x80000004 } 0x892f2085
      ⟨⟨v4Envelope⟩, 8, 8⟩,
    Zcash.Transaction.V3.decodePrefix (exact emptyV4) with
  | .error (.malformed .truncated), .error (.malformed .truncated), .error (.unsupported _) => true
  | _, _, _ => false

#guard match Zcash.Transaction.V4.decodeExact (exact (emptyV4 ++ raw4)) with
  | .error (.malformed .trailingBytes) => true
  | _ => false

private def withBalance (wire : Array UInt8) : ByteArray :=
  ⟨v4Envelope ++ #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ wire ++ #[0, 0, 0]⟩

private def balanceIs (wire : Array UInt8) (value : Int) : Bool :=
  let transaction := withBalance wire
  match Zcash.Transaction.V4.decodeExact (exact transaction) with
  | .ok view => view.saplingBalance == value && Zcash.Transaction.V4.encode view.materialize == some transaction
  | .error _ => false

#guard balanceIs #[0, 0, 0, 0, 0, 0, 0, 0] 0 &&
  balanceIs #[1, 0, 0, 0, 0, 0, 0, 0] 1 &&
  balanceIs #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (-1) &&
  balanceIs #[0, 0, 0, 0, 0, 0, 0, 0x80] (-9_223_372_036_854_775_808) &&
  balanceIs #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f] 9_223_372_036_854_775_807

-- The raw codec retains a nonzero empty-bundle balance.  The distinct later
-- admission predicate rejects that combination without changing byte parsing.
#guard match Zcash.Transaction.V4.decodeExact (exact (withBalance #[1, 0, 0, 0, 0, 0, 0, 0])) with
  | .ok view => view.saplingBalance == 1 &&
      !Zcash.Pools.Sapling.validBalance 21_000_000_000_000 view.saplingBalance [] []
  | _ => false

#guard match Zcash.Transaction.V4.decodeExact (exact spendOnly),
    Zcash.Transaction.V4.decodeExact (exact outputOnly),
    Zcash.Transaction.V4.decodeExact (exact spendOutput),
    Zcash.Transaction.V4.decodeExact (exact joinSplitOnly),
    Zcash.Transaction.V4.decodeExact (exact spendOutputJoinSplit) with
  | .ok spend, .ok output, .ok spendOutputView, .ok joinSplit, .ok combined =>
    spend.spends[0]?.map (·.span) == some ⟨27, 411⟩ && spend.bindingSig == some ⟨413, 477⟩ &&
      spend.bytes[27]! == 0xa1 && spend.bytes[155]! == 0xa5 && spend.bytes[347]! == 0xa6 &&
      spend.bytes[413]! == 0xe1 &&
      output.saplingOutputs[0]?.map (·.span) == some ⟨28, 976⟩ && output.bindingSig == some ⟨977, 1041⟩ &&
      output.bytes[28]! == 0xb1 && output.bytes[124]! == 0xb4 && output.bytes[704]! == 0xb5 &&
      output.bytes[784]! == 0xb6 && output.bytes[977]! == 0xe1 &&
      spendOutputView.spends[0]?.map (·.span) == some ⟨27, 411⟩ &&
      spendOutputView.saplingOutputs[0]?.map (·.span) == some ⟨412, 1360⟩ &&
      spendOutputView.authorization.isNone && spendOutputView.bindingSig == some ⟨1361, 1425⟩ &&
      joinSplit.joinSplits[0]?.map (·.span) == some ⟨29, 1727⟩ && joinSplit.bindingSig.isNone &&
      authorizationSpanMatches joinSplit.authorization 1727 1823 &&
      joinSplit.bytes[333]! == 0xc2 && joinSplit.bytes[525]! == 0xc3 && joinSplit.bytes[1126]! == 0xc4 &&
      combined.spends[0]?.map (·.span) == some ⟨27, 411⟩ &&
      combined.saplingOutputs[0]?.map (·.span) == some ⟨412, 1360⟩ &&
      combined.joinSplits[0]?.map (·.span) == some ⟨1361, 3059⟩ &&
      authorizationSpanMatches combined.authorization 3059 3155 &&
      combined.bindingSig == some ⟨3155, 3219⟩ &&
      Zcash.Transaction.V4.encode spend.materialize == some spendOnly &&
      Zcash.Transaction.V4.encode output.materialize == some outputOnly &&
      Zcash.Transaction.V4.encode spendOutputView.materialize == some spendOutput &&
      Zcash.Transaction.V4.encode joinSplit.materialize == some joinSplitOnly &&
      Zcash.Transaction.V4.encode combined.materialize == some spendOutputJoinSplit &&
      Zcash.Transaction.V4.encode { spend.materialize with bindingSig := none } == none &&
      Zcash.Transaction.V4.encode { joinSplit.materialize with authorization := none } == none
  | _, _, _, _, _ => false

-- Full backing arrays with nonzero starts still reject a cursor limit inside
-- each fixed-width record.  The direct Groth16 reader has the same 1,697-byte
-- boundary before V4 wraps it as a body error.
#guard (
  let leading : ByteArray := ⟨#[0x41, 0x31]⟩
  let groth16Record : ByteArray := ⟨groth16JoinSplit⟩
  match Zcash.Transaction.V4.decodeExact
      ⟨leading ++ spendOnly, leading.size, leading.size + 27 + 383⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ outputOnly, leading.size, leading.size + 28 + 947⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ joinSplitOnly, leading.size, leading.size + 29 + 1697⟩,
      Zcash.Pools.Sprout.Groth16Wire.readExact
        ⟨leading ++ groth16Record, leading.size, leading.size + 1697⟩ with
  | .error (.malformed .truncated), .error (.malformed .truncated),
      .error (.malformed .truncated), .error .truncated => true
  | _, _, _, _ => false)

-- Tails are read from full backing arrays under restricted nonzero-start
-- cursors, so the limits end in the authorization component being tested.
#guard (
  let leading : ByteArray := ⟨#[0x41, 0x31]⟩
  match Zcash.Transaction.V4.decodeExact
      ⟨leading ++ spendOnly, leading.size, leading.size + 476⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ joinSplitOnly, leading.size, leading.size + 1822⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ spendOutputJoinSplit, leading.size, leading.size + 3154⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ spendOutputJoinSplit, leading.size, leading.size + 3155⟩,
      Zcash.Transaction.V4.decodeExact
        ⟨leading ++ spendOutputJoinSplit, leading.size, leading.size + 3218⟩ with
  | .error (.malformed .truncated), .error (.malformed .truncated),
      .error (.malformed .truncated), .error (.malformed .truncated),
      .error (.malformed .truncated) => true
  | _, _, _, _, _ => false)

-- Views retain opaque fields by source span and are independent of surrounding
-- bytes and a larger caller limit at a nonzero start.
#guard (
  let left : ByteArray := ⟨#[0x41, 0x31]⟩ ++ spendOutputJoinSplit
  let right : ByteArray := ⟨#[0x42, 0x32]⟩ ++ spendOutputJoinSplit ++ raw4
  let replacement : Cursor := ⟨right, 2, right.size⟩
  match Zcash.Transaction.V4.decodeExact ⟨left, 2, left.size⟩,
      Zcash.Transaction.V4.decodePrefix replacement,
      Zcash.Transaction.V4.decodeExact replacement with
  | .ok first, .ok (second, next), .error (.malformed .trailingBytes) =>
    first.span == ⟨2, 3221⟩ && first.balanceSpan == ⟨20, 28⟩ &&
      first.bindingSig == some ⟨3157, 3221⟩ && next.position == 3221 &&
      second == first.replaceSource replacement && second.materialize == first.materialize &&
      Zcash.Transaction.V4.encode second.materialize == some spendOutputJoinSplit
  | _, _, _ => false)

-- Unflagged raw-four retains the legacy effective-V2/BCTV14 layout.  The
-- flagged V4 body occupies a separate union branch, with exact mixed extents.
private def header := Tests.WireV1BlockFixtures.header
private def mixed : ByteArray := header ++ ⟨#[4]⟩ ++ v1 ++ raw4 ++ emptyV3 ++ emptyV4

#guard match Zcash.Transaction.Supported.decodeExact (exact raw4),
    Zcash.Block.Supported.decodeExact (exact mixed) with
  | .ok (.legacy (.effectiveV2 effective)), .ok block =>
    let start := header.size + 1
    match block.transactions with
    | [.legacy (.v1 first), .legacy (.effectiveV2 second), .v3 third, .v4 fourth] =>
      effective.version.raw == 4 && first.span == ⟨start, start + 10⟩ &&
        second.span == ⟨start + 10, start + 21⟩ && third.span == ⟨start + 21, start + 40⟩ &&
        fourth.span == ⟨start + 40, start + 69⟩ &&
        Zcash.Block.Supported.encode (Zcash.Block.Supported.View.materialize block) == some mixed
    | _ => false
  | _, _ => false

end Tests.WireV4
