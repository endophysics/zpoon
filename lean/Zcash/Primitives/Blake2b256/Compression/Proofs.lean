module

public import Zcash.Primitives.Blake2b256.Compression.Spec
public import Zcash.Primitives.Blake2b256.Compression.Exec
public import Zcash.Primitives.Blake2b.CompressionProofs

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Compression

/-- The interface still permits arbitrary rounds, counter halves and final flag. -/
theorem compress_toBitVec (r : Nat) (h : Vector UInt64 8) (m : Vector UInt64 16) (t0 t1 : UInt64)
    (f : Bool) :
    (compress r h m t0 t1 f).map UInt64.toBitVec =
      Spec.compress r (h.map UInt64.toBitVec) (m.map UInt64.toBitVec)
        (t1.toBitVec ++ t0.toBitVec) f :=
  Blake2b.compress_toBitVec r h m t0 t1 f

end Zcash.Primitives.Blake2b256.Compression
