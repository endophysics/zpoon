module

import Tests.WireLegacyFixtures
import Zcash.Transaction.Legacy.Exec
meta import Tests.WireLegacyFixtures
meta import Zcash.Transaction.Legacy.Exec

namespace Tests.WireLegacy

open Zcash.Encoding.Fields
open Zcash.Transaction
open Zcash.Transaction.Legacy
open Tests.WireLegacyFixtures

private def whole (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩

-- The raw unflagged word selects the V2 body and remains available unchanged.
#guard match decodeExact (whole effectiveV2Empty) with
  | .ok (.effectiveV2 view) =>
      decide (view.version.original = UInt32.ofNat 2 ∧ view.version.raw = 2 ∧
        !view.version.overwintered ∧ view.inputs = [] ∧ view.outputs = [] ∧
        view.joinSplits = [] ∧ view.authorization = none) &&
      encode (.effectiveV2 view.materialize) == some effectiveV2Empty
  | _ => false

-- Raw zero and a high-bit word do not silently normalize to any supported body.
#guard match decodePrefix (whole rawZero), decodePrefix (whole flaggedRawOne) with
  | .error (.unsupportedVersion zero), .error (.unsupportedVersion flagged) =>
      zero.original == 0 && flagged.original == UInt32.ofNat 0x80000001
  | _, _ => false

-- Equal selected bytes at a nonzero offset decode to views with equal spans and
-- values despite distinct backing arrays and limits.
#guard (
  let sourceBytes := ⟨#[0xaa, 0xbb, 0xcc]⟩ ++ effectiveV2Empty ++ ⟨#[0x91]⟩
  let replacementBytes := ⟨#[0x10, 0x20, 0x30]⟩ ++ effectiveV2Empty ++ ⟨#[0xe1, 0xe2, 0xe3]⟩
  let source : Cursor := ⟨sourceBytes, 3, 14⟩
  let replacement : Cursor := ⟨replacementBytes, 3, 17⟩
  match decodePrefix source, decodePrefix replacement with
  | .ok (old, oldNext), .ok (fresh, freshNext) =>
      old.span == ⟨3, 14⟩ && fresh.span == ⟨3, 14⟩ &&
        old.materialize == fresh.materialize && oldNext.position == 14 && freshNext.position == 14 &&
        old.withCursor replacement == fresh && old.replaceSource replacementBytes 17 == fresh
  | _, _ => false)

-- Prefix framing stops at the selected V2 boundary and exact framing rejects an
-- unrelated suffix rather than widening the transaction's source domain.
#guard (
  let bytes := effectiveV2Empty ++ ⟨#[0xff]⟩
  let cursor : Cursor := ⟨bytes, 0, bytes.size⟩
  match decodePrefix cursor, decodeExact cursor with
  | .ok (.effectiveV2 view, next), .error (.malformed .trailingBytes) =>
      view.span == ⟨0, 11⟩ && next.position == 11
  | _, _ => false)

end Tests.WireLegacy
