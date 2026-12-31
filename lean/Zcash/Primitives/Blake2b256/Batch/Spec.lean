module

public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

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
  | v5Header | v5Prevouts | v5Sequence | v5Outputs | v5Transparent
  | v5SaplingSpendCompact | v5SaplingSpendNoncompact | v5SaplingSpends
  | v5SaplingOutputCompact | v5SaplingOutputMemos | v5SaplingOutputNoncompact | v5SaplingOutputs
  | v5Sapling
  | v5OrchardCompact | v5OrchardMemos | v5OrchardNoncompact | v5Orchard | v5TxId
  | v5AuthTransparent | v5AuthSapling | v5AuthOrchard | v5Auth
  | v5Amounts | v5ScriptPubKeys | v5SelectedInput | v5TransparentSignature | v5Signature
  | v6SaplingSpendNoncompact | v6Orchard
  | v6IronwoodCompact | v6IronwoodMemos | v6IronwoodNoncompact | v6Ironwood
  | v6TxId | v6AuthSapling | v6AuthOrchard | v6AuthIronwood | v6Auth | v6Signature
  | blockAuthParent | blockCommitment
  | historyCarry | historyBag | historyRoot
  deriving DecidableEq, Repr

/-- An exact primitive request. `occurrence` identifies a source transaction in
transaction callers. In history calls it is the interpretation phase (0 for
retained parent, 1 for next history), and `index` packs the epoch-local leaf
range. `job` identifies the invocation. `signingRequest` distinguishes
verification requests at the same input ordinal; it is absent for history. -/
structure Request where
  job : Nat
  occurrence : Nat
  stage : Stage
  index : Nat
  personalization : Personalization
  input : ByteArray
  signingRequest : Option Nat := none
  /-- Version 6 is explicit even for roles inherited unchanged from ZIP 244.
  History operations have no transaction version. -/
  version : Option Nat := none
  deriving DecidableEq

/-- The provider must echo the complete request. Raw output bytes are checked
for width before they are admitted as a digest. -/
structure Reply where
  request : Request
  digest : ByteArray
  deriving DecidableEq

/-- Default for callers of the bounded provider API, not an intrinsic hash
limit. Callers with a different provider or local storage select explicitly. -/
def maxInputBytes : Nat := 16 * 1024 * 1024

def WithinLimit (inputs : List ByteArray) (limit : Nat := maxInputBytes) : Prop :=
  ∀ input ∈ inputs, input.size ≤ limit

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
