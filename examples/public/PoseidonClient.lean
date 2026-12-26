import Zcash.Pools.Orchard.Nullifier

open Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives.Poseidon (hash hashBytes)

/-- A consumer can refine the byte result without loading the formal verifier. -/
example (nk rho psi : BaseField) (cm : Point) :
    Nullifier.deriveBytes (encodeBase nk).toWireBytes (encodeBase rho).toWireBytes
      (encodeBase psi).toWireBytes (Zcash.Primitives.Pallas.encode cm) =
      some (encodeBase (Nullifier.derive nk rho psi cm)).toWireBytes :=
  Nullifier.deriveBytes_encode nk rho psi cm

def main : IO Unit := do
  let wire := fun a : BaseField => (encodeBase a).toWireBytes
  -- Independently calculated with the published ordinary-round Pallas profile.
  let expected : BaseField := 0x3555a5ecb43c9998030ad4b06e7982eb3b4600ce9023c6838975dc0794bde34c
  let independent : BaseField := 0xedc700960fa568afb40a9b7bc8a160eae1eb090ffc04e0f0d72f0ed3335ba72
  let psi : BaseField := 0xaaa5a134bc36667fcf52b4f91867d14e700982d792932980fb754e56b421cb6
  let nullifier : BaseField := 0x25e7aa169ca8198d2e375571faf4c9cf5e7eb192ccb5db9bd36f6aa7e447ca75
  let invalid : Hash32 := BitVec.ofNat 256 pallasQ
  unless hashBytes (wire 1) (wire 2) == some (wire expected) && hash 2 1 != expected do
    throw (IO.userError "Orchard hash disagreed with the ordered-pair vector")
  unless hashBytes (wire 123) (wire 456) == some (wire independent) do
    throw (IO.userError "Orchard hash disagreed on the independent client input")
  unless (hashBytes invalid.toWireBytes (wire 2)).isNone do
    throw (IO.userError "encoding at q was treated as a field element")
  unless Nullifier.deriveBytes (wire 1) (wire 2) (wire psi) (wire 0) == some (wire nullifier) do
    throw (IO.userError "nullifier disagreed at h + psi = q + 1")
  IO.println "ok: Orchard Poseidon, base-field wrap, and canonical byte rejection"
