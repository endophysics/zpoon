module

public import Zcash.Primitives.Sha256.Spec
public import Zcash.Primitives.Sha256.Fips.Spec

@[expose] public section

namespace Zcash.Primitives.Sha256

/-- The FIPS 180-4 byte-aligned message domain (bit length below 2^64). -/
def Standard (bytes : ByteArray) : Prop := bytes.size < 2^61

namespace Model

/-- The bit-level FIPS model, extended to all finite byte arrays by encoding
message length modulo 2^64. -/
def hash (bytes : ByteArray) : Digest :=
  ⟨(Fips.Spec.sha256_bytes bytes.data.toList).toByteArray, by
    rw [List.size_toByteArray]
    have h := Fips.Spec.bitsOfBytes_bytesOfBits
      (Fips.Spec.sha256 (Fips.Spec.bitsOfBytes bytes.data.toList)) (by
        rw [Fips.Spec.length_sha256])
    have hl := congrArg List.length h
    rw [Fips.Spec.length_bitsOfBytes, Fips.Spec.length_sha256] at hl
    unfold Fips.Spec.sha256_bytes
    omega⟩

end Model
end Zcash.Primitives.Sha256
