module

import Tests.WireLegacyFixtures
import Zcash.Validation.Historical.LegacyBlockProjectionExec
meta import Tests.WireLegacyFixtures
meta import Zcash.Validation.Historical.LegacyBlockProjectionExec

namespace Tests.WireLegacyProjection

open Zcash.Encoding.Fields
open Tests.WireLegacyFixtures
open Tests.WireV1BlockFixtures

private def whole (bytes : ByteArray) : Cursor := ⟨bytes, 0, bytes.size⟩
private def identity (value : Nat) : Zcash.Types.Hash32 := BitVec.ofNat 256 value

-- Each callback accepts only its independent whole-frame, header, or framed
-- transaction domain.  All other candidates receive a distinct sentinel.
private def mixedDigests : Zcash.Validation.Historical.BlockProjection.Digests := {
  rawSha256 := fun candidate => if candidate == mixedPayload then identity 11 else identity 1
  headerId := fun candidate => if candidate == header then identity 12 else identity 2
  transactionId := fun candidate =>
    if candidate == first then identity 101
    else if candidate == effectiveV2Empty then identity 102
    else if candidate == second then identity 103
    else identity 3 }

-- Mixed selection feeds the projected record in original order, and every
-- identity callback receives exactly its frame-derived source range.
#guard match Zcash.Validation.Historical.LegacyBlockProjection.decodeExact mixedDigests (whole mixedPayload) with
  | .ok (block, view) =>
      block.rawSha256 == identity 11 && block.hash == identity 12 && block.rawSize == 318 &&
        block.transactions.map (·.hash) == [identity 101, identity 102, identity 103] &&
        block.transactions.map (·.version) == [1, 2, 1] &&
        block.transactions.map (·.rawSize) == [64, 11, 65] &&
        block.transactions.map (fun transaction => transaction.joinSplits.length) == [0, 0, 0] &&
        view.transactions.map Zcash.Transaction.Legacy.View.span == [⟨178, 242⟩, ⟨242, 253⟩, ⟨253, 318⟩]
  | _ => false

end Tests.WireLegacyProjection
