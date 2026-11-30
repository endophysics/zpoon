import Zcash.Pools.Sprout.Wire.Exec

namespace Tests.WireSproutCoupled

open Zcash.Pools.Sprout.Wire

-- Source fixture: 0x1234 at byte 0, 0x5678 at byte 8, followed by the
-- remaining 1,786 opaque/fixed bytes. It is not produced by the writer.
private def asymmetricJoinSplit : ByteArray :=
  ByteArray.mk (#[0x34, 0x12, 0, 0, 0, 0, 0, 0, 0x78, 0x56, 0, 0, 0, 0, 0, 0] ++
    Array.replicate 1786 0)

private def publicValues : Option (UInt64 × UInt64) :=
  match read ⟨asymmetricJoinSplit, 0, asymmetricJoinSplit.size⟩ with
  | .ok (view, _) => some (view.vpubOld, view.vpubNew)
  | .error _ => none

#guard publicValues == some (4660, 22136)

end Tests.WireSproutCoupled
