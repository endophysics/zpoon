module

import Tests.WireLegacyFixtures
import Zcash.Block.Legacy.Exec
import Zcash.Block.V1.Exec
meta import Tests.WireLegacyFixtures
meta import Zcash.Block.Legacy.Exec
meta import Zcash.Block.V1.Exec

namespace Tests.WireLegacyBlock

open Zcash.Encoding.Fields
open Tests.WireLegacyFixtures

private def whole (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
private def shift (offset : Nat) (span : Span) : Span := ⟨span.start + offset, span.stop + offset⟩

-- A mixed frame preserves V1/V2 order, per-layout extents, and the empty V2
-- authorization branch.  These bytes are independent fixtures, not encoder output.
#guard match Zcash.Block.Legacy.decodeExact (whole mixedPayload) with
  | .ok view => match view.transactions with
    | [.v1 firstView, .effectiveV2 effective, .v1 secondView] =>
        decide (view.span = ⟨0, 318⟩ ∧ view.countSpan = ⟨177, 178⟩ ∧
          firstView.span = ⟨178, 242⟩ ∧ effective.span = ⟨242, 253⟩ ∧
          secondView.span = ⟨253, 318⟩ ∧ effective.version.original = 2 ∧
          effective.joinSplits = [] ∧ effective.authorization = none) &&
        Zcash.Block.Legacy.encode view.materialize == some mixedPayload
    | _ => false
  | _ => false

-- Existing all-V1 fixed fixtures retain exactly the conservative V1 framing,
-- including source coordinates and materialized fields.
#guard match Zcash.Block.V1.decodeExact (whole allV1Payload),
    Zcash.Block.Legacy.decodeExact (whole allV1Payload) with
  | .ok v1, .ok legacy =>
      legacy == Zcash.Block.Legacy.View.fromV1 v1 &&
        legacy.materialize == Zcash.Block.Legacy.Value.fromV1 v1.materialize
  | _, _ => false

-- A zero count is grammar-valid without constructing a phantom transaction.
#guard match Zcash.Block.Legacy.decodeExact (whole zeroCountPayload) with
  | .ok view => decide (view.transactions = [] ∧ view.span = ⟨0, 178⟩ ∧ view.countSpan = ⟨177, 178⟩)
  | _ => false

-- Count width is wire syntax: a multibyte canonical count keeps all 253 exact
-- transaction coordinates rather than collapsing to the V1-only framing path.
#guard match Zcash.Block.Legacy.decodeExact (whole twoHundredFiftyThreeV1) with
  | .ok view => decide (view.countSpan = ⟨177, 180⟩ ∧ view.transactions.length = 253 ∧
      view.transactions[0]?.map Zcash.Transaction.Legacy.View.span = some ⟨180, 190⟩ ∧
      view.transactions[252]?.map Zcash.Transaction.Legacy.View.span = some ⟨2700, 2710⟩ ∧
      view.transactions[253]?.isNone)
  | _ => false

-- Dispatch is local to each ordinal: neither raw zero nor a flagged raw-one
-- word can be interpreted by the preceding V1 transaction's body decoder.
#guard match Zcash.Block.Legacy.decodeExact (whole rawZeroAtLaterIndex),
    Zcash.Block.Legacy.decodeExact (whole flaggedAtLaterIndex) with
  | .error (.transaction 1 (.unsupportedVersion zero)),
    .error (.transaction 1 (.unsupportedVersion flagged)) =>
      zero.original == 0 && flagged.original == UInt32.ofNat 0x80000001
  | _, _ => false

-- Equal mixed bytes at a nonzero offset retain the same selected spans and
-- values even when unrelated bytes and cursor limits differ.
#guard (
  let sourceBytes := ⟨#[0xaa, 0xbb, 0xcc]⟩ ++ mixedPayload ++ ⟨#[0x91]⟩
  let replacementBytes := ⟨#[0x10, 0x20, 0x30]⟩ ++ mixedPayload ++ ⟨#[0xe1, 0xe2, 0xe3]⟩
  let source : Cursor := ⟨sourceBytes, 3, 322⟩
  let replacement : Cursor := ⟨replacementBytes, 3, 324⟩
  match Zcash.Block.Legacy.decodePrefix source, Zcash.Block.Legacy.decodePrefix replacement with
  | .ok (old, oldNext), .ok (fresh, freshNext) =>
      old.span == shift 3 ⟨0, 318⟩ && fresh.span == shift 3 ⟨0, 318⟩ &&
        old.transactions.map Zcash.Transaction.Legacy.View.span ==
          fresh.transactions.map Zcash.Transaction.Legacy.View.span &&
        old.materialize == fresh.materialize && oldNext.position == 321 && freshNext.position == 321 &&
        oldNext.limit == 322 && freshNext.limit == 324
  | _, _ => false)

end Tests.WireLegacyBlock
