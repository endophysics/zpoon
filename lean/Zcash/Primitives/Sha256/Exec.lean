module

public import Zcash.Primitives.Sha256.Spec
public import Zcash.Primitives.Sha256.Fips.Fast

@[expose] public section

namespace Zcash.Primitives.Sha256

/-- Pure SHA-256, with the raw 32 output bytes in algorithm order. -/
def hash (bytes : ByteArray) : Digest :=
  ⟨Fips.Fast.sha256 bytes, Fips.Fast.size_sha256 bytes⟩

/-- SHA256d hashes the raw first digest, without display or wire conversion. -/
def double (bytes : ByteArray) : Digest := hash (hash bytes).val

end Zcash.Primitives.Sha256
