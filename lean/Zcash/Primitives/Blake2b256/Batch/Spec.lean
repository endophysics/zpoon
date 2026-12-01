import Zcash.Primitives.Blake2b256.Spec

namespace Zcash.Primitives.Blake2b256.Batch

/-- The semantic role of a BLAKE2b request.  Every role remains in the
transport identity, even when two inputs happen to have identical bytes. -/
inductive Stage where
  | prevouts
  | sequence
  | outputs
  | joinSplits
  | final
  | primitive
  | saplingSpends
  | saplingOutputs
  deriving DecidableEq, Repr

/-- An exact primitive request. `occurrence` identifies the source transaction
within a caller's larger input, independently of the invocation `job`. -/
structure Request where
  job : Nat
  occurrence : Nat
  stage : Stage
  index : Nat
  personalization : Personalization
  input : ByteArray
  deriving DecidableEq

/-- The provider must echo the complete request. Raw output bytes are checked
for width before they are admitted as a digest. -/
structure Reply where
  request : Request
  digest : ByteArray
  deriving DecidableEq

/-- Operational provider limit, not a wire or consensus limit. -/
def maxInputBytes : Nat := 16 * 1024 * 1024

def WithinLimit (inputs : List ByteArray) (limit : Nat := maxInputBytes) : Prop :=
  ∀ input ∈ inputs, input.size ≤ min limit maxInputBytes

inductive Error where
  | inputLimit
  | wrongCardinality
  | requestMismatch
  | digestWidth
  deriving DecidableEq, Repr

/-- Ordered association and output-width validation only.  In particular, this
does not assert that a provider actually evaluated BLAKE2b. -/
inductive Checked : List Request → List Reply → List Digest → Prop where
  | nil : Checked [] [] []
  | cons {request reply digest requests replies digests} :
      reply.request = request → reply.digest = digest.val →
      Checked requests replies digests →
      Checked (request :: requests) (reply :: replies) (digest :: digests)

/-- The extra primitive premise that turns checked replies into interpreted
BLAKE2b results. -/
def Truthful (hash : Interpretation) (requests : List Request) (replies : List Reply) : Prop :=
  Checked requests replies
    (requests.map fun request => hash request.personalization request.input)

end Zcash.Primitives.Blake2b256.Batch
