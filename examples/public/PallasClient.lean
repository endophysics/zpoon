module

import Zcash.Primitives.Pallas
meta import Zcash.Primitives.Pallas

open Zcash.Primitives.Pallas Zcash.Types Zcash.Pools.Orchard.Statement

/-- Readback is an equality on the original octets, not just on a field element. -/
example {bytes : ByteArray} {p : Point} (ok : decodeBytes bytes = some p) :
    encode p = bytes := (decodeBytes_iff bytes p).mp ok

example (xs : List Point) (b : Int) :
    toSW (bindingKey xs b) = (xs.map toSW).sum - b • toSW valueBase := by
  rw [bindingKey_eq, bindingKey_spec]

/-- The arithmetic fold and its encoded entry agree on the ordered input list. -/
example (xs : List Point) (b : Int) :
    bindingKeyBytes (xs.map encode) b = some (encode (bindingKey xs b)) := by
  rw [bindingKeyBytes_encode, bindingKey_eq]

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println s!"ok: {label}"

public def main : IO Unit := do
  let v : Hash32 := 0x2f70597a8e3d0f42f7a86a704f9bb232fe04a37f2b5a7c8c2aa7bd6e3af94367
  let sign : Hash32 := BitVec.ofNat 256 (2^255)
  let bytes := v.toWireBytes
  let opposite := (v ^^^ sign).toWireBytes
  check "negative scalar" (scaleBytes (-1) bytes == some opposite)
  check "inverse" (addBytes bytes opposite == some Hash32.zero.toWireBytes)
  check "two commitments minus one" (bindingKeyBytes [bytes, bytes] 1 == some bytes)
  check "sign-only is not identity" (decodeBytes sign.toWireBytes |>.isNone)
  check "no partial fold" (bindingKeyBytes [bytes, bytes.extract 0 31] 0 |>.isNone)
