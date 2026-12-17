module

import Zcash.Transaction.Identity.PreV5.Exec

namespace Tests.WirePreV5IdentityCoupled

open Zcash.Primitives.Sha256
open Zcash.Transaction.Identity.PreV5

-- This deliberately noncryptographic test function distinguishes a raw 32-byte
-- first digest from a reversed or text-encoded digest and one call from two.
private def testHash (input : ByteArray) : Digest :=
  ⟨⟨#[input[0]! + 1, input[1]! + 2, UInt8.ofNat input.size,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl⟩

private def observedWire : ByteArray :=
  (identify testHash ⟨#[0x21, 0x45, 0x67, 0x89]⟩).toWireBytes

theorem fixed_two_raw_sha_applications :
    observedWire = ⟨#[0x23, 0x49, 32] ++ Array.replicate 29 0⟩ := by decide

end Tests.WirePreV5IdentityCoupled
