module

public import Zcash.Experimental.NU8.Authorization.PQ.Bonsai
public import Zcash.Primitives.Sha256.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ

/-- ZIP 274 at the revision cited by the selected draft. These are not
transaction fields; neither a signer nor a receipt can choose them. -/
def revision := "a501c23f777b02e37f31af8c46231b5f0ce5f46f"
def parameterHash := "edf0bd5e5b93b2839f6da2094599800ae7c964a6c3e366dc357a8a1d2bce8907b64afd357038e3baad5daeba66cb9a457399ce166d23bcb9a26c48f7df1a3e8a"
def context := "ZcashT".toUTF8

structure Build where
  binarySha256 : String
  lockSha256 : String
  deriving DecidableEq

/-- Only responses to completed calls are covered by these interpretations.
A transport error cannot be represented as a `false` verification. -/
structure Adapter where
  verify : Build → ByteArray → ByteArray → ByteArray → ByteArray → Bool
  sha256 : Build → ByteArray → Zcash.Primitives.Sha256.Digest

/-- The selected implementation realizes two primitives, not an entire VM,
coin lookup, signing policy or transaction. This is a premise, not a proof
about the native compiler, worker I/O or signature security. -/
structure Refines (a : Adapter) (b : Build) (h : Bonsai.Hashes)
    (sha : Zcash.Primitives.Sha256.Interpretation) : Prop where
  verify : ∀ key message ctx signature,
    a.verify b key message ctx signature = true ↔ Bonsai.Valid h key message ctx signature
  sha256 : ∀ x, a.sha256 b x = sha x

end Zcash.Experimental.NU8.Authorization.PQ
