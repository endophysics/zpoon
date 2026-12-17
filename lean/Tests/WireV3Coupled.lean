module

import Zcash.Transaction.V3.Exec

namespace Tests.WireV3Coupled

open Zcash.Transaction.V3

-- Original word, group, two empty transparent vectors, 0x1234 lock time,
-- 0x5678 expiry, and zero JoinSplits. Independent of the transaction writer.
private def asymmetricScalars : ByteArray :=
  ByteArray.mk #[3, 0, 0, 128, 112, 130, 196, 3, 0, 0,
    0x34, 0x12, 0, 0, 0x78, 0x56, 0, 0, 0]

private def scalarAssociation : Option (UInt32 × UInt32) :=
  match decodeExact ⟨asymmetricScalars, 0, asymmetricScalars.size⟩ with
  | .ok view => some (view.lockTime, view.expiryHeight)
  | .error _ => none

theorem fixed_lock_expiry_association : scalarAssociation = some (4660, 22136) := by decide

end Tests.WireV3Coupled
