module

public import Std

@[expose] public section

namespace Zcash.Encoding.Fields

/-- Append exactly `width` low-order base-256 digits without an intermediate slice. -/
def appendLE (out : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => out
  | count + 1, value =>
      appendLE (out.push (UInt8.ofNat value)) count (value / 256)

/-- Append the canonical CompactSize representation selected by the value's range. -/
def appendCompactSize64 (out : ByteArray) (value : Nat) : ByteArray :=
  if value ≤ 252 then
    appendLE out 1 value
  else if value ≤ 65_535 then
    appendLE (appendLE out 1 253) 2 value
  else if value ≤ 4_294_967_295 then
    appendLE (appendLE out 1 254) 4 value
  else
    appendLE (appendLE out 1 255) 8 value

end Zcash.Encoding.Fields
