module

public import Zcash.Primitives.Pallas.GroupHash.Certificate
public import Zcash.Primitives.Pallas.GroupHash.KernelBlake

public section

namespace Zcash.Primitives.Pallas.GroupHash.Certificate

/-- The witness checker is sufficient for the actual unpersonalized digest,
    not a second hash interpretation. -/
theorem Verified.sound {d m : List UInt8} {p : Zcash.Pools.Orchard.Statement.Point}
    (ok : Verified d m p) : hash d m = some p :=
  check_sound (funext kernelHash_eq) ok

end Zcash.Primitives.Pallas.GroupHash.Certificate
