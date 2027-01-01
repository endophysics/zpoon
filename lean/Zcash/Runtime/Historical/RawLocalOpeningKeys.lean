module

public import Zcash.Validation.Historical.SaplingGroth16.Route
public import Zcash.Runtime.Historical.RawLocalOpeningPhgr
public import Zcash.Primitives.Groth16.CodecProofs
public import Zcash.Primitives.Groth16.Sprout
import all Zcash.Primitives.PHGR.Key

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open Zcash.Primitives
open Zcash.Pools.Sapling (SaplingCircuitKind)
open Zcash.Validation.Historical

attribute [local irreducible] PHGR.sproutKeyBytes PHGR.keySha256 Sha256.hash PHGR.decodeKey
  Groth16.selectedBytes Groth16.sproutKeyBytes Groth16.decodeKey

/-- Independent representation validity of a pinned Groth16 artifact. -/
structure Groth16KeyPin (arity : Nat) (bytes : ByteArray) where
  key : Groth16.VerifyingKey
  valid : key.Valid
  arity_eq : key.ic.length = arity
  exactBytes : key.encode = bytes

theorem Groth16KeyPin.decode {n bytes} (p : Groth16KeyPin n bytes) :
    Groth16.decodeKey n bytes = .ok p.key :=
  Groth16.decodeKey_iff.mpr ⟨p.valid, p.arity_eq, p.exactBytes⟩

/-- Availability/provenance of the four immutable key artifacts. The G1/G2
points, their source encodings and checks, and the declared PHGR digest
suffice; no `decodeKey` result or IO return is supplied. -/
structure KeySource where
  saplingSpend : Groth16KeyPin (SaplingCircuitKind.spend.arity + 1) (Groth16.selectedBytes .spend)
  saplingOutput : Groth16KeyPin (SaplingCircuitKind.output.arity + 1) (Groth16.selectedBytes .output)
  sproutGroth16 : Groth16KeyPin (Groth16.sproutArity + 1) Groth16.sproutKeyBytes
  sproutPhgr : {key : PHGR.VerifyingKey // PHGR.KeyCoordinates PHGR.sproutKeyBytes key}
  phgrDigest : (Sha256.hash PHGR.sproutKeyBytes).val = PHGR.keySha256

/-- Canonically realized Sapling keys for the exact spend/output artifact roles. -/
def KeySource.sapling (keys : KeySource) : SaplingGroth16.Keys :=
  ⟨⟨keys.saplingSpend.key, keys.saplingSpend.decode⟩, ⟨keys.saplingOutput.key, keys.saplingOutput.decode⟩⟩

def KeySource.groth16 (keys : KeySource) : Groth16.SelectedSproutKey :=
  ⟨Groth16.prepare keys.sproutGroth16.key, keys.sproutGroth16.decode⟩

def KeySource.phgr (keys : KeySource) : PHGR.SelectedKey :=
  ⟨keys.sproutPhgr, phgrDecode_complete keys.sproutPhgr.property, keys.phgrDigest⟩

theorem KeySource.spend_eq (keys : KeySource) :
    Groth16.selectedKey .spend = .ok keys.sapling.spend :=
  Groth16.selectedKey_complete _

theorem KeySource.output_eq (keys : KeySource) :
    Groth16.selectedKey .output = .ok keys.sapling.output :=
  Groth16.selectedKey_complete _

-- Prove the exact matcher equations at abstract scrutinees, so neither
-- elaboration nor the kernel needs to reduce a fixed proving-system artifact.
set_option linter.auxLemma false in
private theorem phgrMatcher {decode : Except PHGR.CheckError
      {key : PHGR.VerifyingKey // PHGR.KeyCoordinates PHGR.sproutKeyBytes key}}
    {k} (known : decode = .ok k) (loaded : (v : {key : PHGR.VerifyingKey //
      PHGR.KeyCoordinates PHGR.sproutKeyBytes key}) → decode = .ok v → Except PHGR.CheckError PHGR.SelectedKey) :
    PHGR.selectedKey.match_1 (fun _ => _) decode (fun e _ => .error e) loaded =
      loaded k known := by
  subst decode
  rfl

theorem KeySource.groth16_eq (keys : KeySource) :
    Groth16.selectedSproutKey = .ok keys.groth16 :=
  Groth16.selectedSproutKey_complete keys.sproutGroth16.decode

theorem KeySource.phgr_eq (keys : KeySource) : PHGR.selectedKey = .ok keys.phgr := by
  rw [PHGR.selectedKey, dite_eq_left keys.phgrDigest]
  exact phgrMatcher keys.phgr.decoded (fun key h => .ok ⟨key, h, keys.phgrDigest⟩)

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
