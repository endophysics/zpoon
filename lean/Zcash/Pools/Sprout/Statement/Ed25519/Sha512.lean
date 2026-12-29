module

public import Zcash.Pools.Sprout.Statement.Ed25519
public import Zcash.Primitives.Sha512.Bytes

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Validation.Historical.JoinSplitPlan (SignatureInput)
open Zcash.Primitives.Sha512 (digest digestLE digestLE_toNat StandardDomain)

/-- SHA-512 with the little-endian interpretation expected by the Ed25519 statement. -/
def concreteSha512 : Sha512 := digestLE

/-- The actual 96-byte SHA-512 preimage is original R, original key, then the original signing message. -/
theorem challengeMessage_size {input : SignatureInput} (formed : WellFormed input) :
    (challengeMessage input).size = 96 := by
  rcases formed with ⟨key, signature, message, _⟩
  simp [challengeMessage, ByteArray.fastAppend_eq, ByteArray.size_extract, key, signature, message]

theorem challengeMessage_domain {input : SignatureInput} (formed : WellFormed input) :
    StandardDomain (challengeMessage input) := by
  unfold StandardDomain
  rw [challengeMessage_size formed]
  decide

/-- The full SHA-512 byte digest of the original encodings, interpreted little-endian. -/
theorem challenge_concreteSha512 (input : SignatureInput) :
    challenge concreteSha512 input =
      littleEndianValue (digest (((input.signature.extract 0 32).fastAppend input.key).fastAppend
        input.message)) 0 64 :=
  digestLE_toNat (challengeMessage input)

end Zcash.Pools.Sprout.Statement.Ed25519
