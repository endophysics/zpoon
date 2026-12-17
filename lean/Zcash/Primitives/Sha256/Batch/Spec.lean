module

public import Zcash.Primitives.Sha256.Spec

@[expose] public section

namespace Zcash.Primitives.Sha256.Batch

inductive Domain where
  | transactions
  | blockHeader
  | merkle (level : Nat)
  deriving DecidableEq, Repr

inductive Stage where
  | primitive
  | blockFingerprint
  | first (domain : Domain)
  | second (domain : Domain)
  deriving DecidableEq, Repr

/-- `job` separates invocations, and `index` separates occurrences even when
 two preimages are byte-identical. Replies must also echo the exact input. -/
structure Request where
  job : Nat
  stage : Stage
  index : Nat
  input : ByteArray
  deriving DecidableEq

structure Reply where
  request : Request
  digest : ByteArray
  deriving DecidableEq

/-- Transport-only per-message limit, not a byte-grammar or consensus rule. -/
def maxInputBytes : Nat := 16 * 1024 * 1024

def WithinLimit (inputs : List ByteArray) : Prop :=
  ∀ input ∈ inputs, input.size ≤ maxInputBytes

def IndexedWithinLimit (inputs : List (Nat × ByteArray)) : Prop :=
  ∀ input ∈ inputs, input.2.size ≤ maxInputBytes

inductive Error where
  | inputLimit
  | wrongCardinality
  | requestMismatch
  | digestWidth
  deriving DecidableEq, Repr

/-- Acceptance establishes ordered association and checked width, not that
the bytes are a SHA-256 digest of the request. -/
inductive Checked : List Request → List Reply → List Digest → Prop where
  | nil : Checked [] [] []
  | cons {request reply digest requests replies digests} :
      reply.request = request → reply.digest = digest.val →
      Checked requests replies digests →
      Checked (request :: requests) (reply :: replies) (digest :: digests)

/-- Cryptographic premise for each checked reply in this exact request batch. -/
def Truthful (sha : Interpretation) (requests : List Request) (replies : List Reply) : Prop :=
  Checked requests replies (requests.map fun request => sha request.input)

end Zcash.Primitives.Sha256.Batch
