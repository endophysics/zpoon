module

import Zcash.Validation.Historical.V1ProjectionExec

namespace Tests.WireV1ProjectionCoupled

open Zcash.Encoding.Fields
open Zcash.Transaction Zcash.Types
open Zcash.Validation.Historical.V1Projection

-- Unflagged word one, empty counts, and the four distinct lockTime bytes.
private def cursor : Cursor := ⟨⟨#[1, 0, 0, 0, 0, 0, 0x78, 0x56, 0x34, 0x12]⟩, 0, 10⟩
private def view : V1.View := ⟨cursor, ⟨0, 10⟩, ⟨1⟩, [], [], 0x12345678⟩
private def fixtureDigest : Digest := fun _ => Hash32.zero

private def decodedLockTime : Option Nat :=
  match decode fixtureDigest cursor with
  | .ok (transaction, _) => some transaction.lockTime
  | .error _ => none

/-- The original field is not normalized to its lower half. The first conjunct
uses the fixed source view; the second consumes the complete supplied bytes. -/
theorem fixed_projected_locktime :
    (fields fixtureDigest cursor view (by decide)).lockTime = 0x12345678 ∧
      decodedLockTime = some 0x12345678 := by
  decide

end Tests.WireV1ProjectionCoupled
