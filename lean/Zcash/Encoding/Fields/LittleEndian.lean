import Std

namespace Zcash.Encoding.Fields

/-- Append exactly `width` low-order base-256 digits without an intermediate slice. -/
def appendLE (out : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => out
  | count + 1, value =>
      appendLE (out.push (UInt8.ofNat value)) count (value / 256)

end Zcash.Encoding.Fields
