module

public import Zcash.Primitives.Blake2b256.Batch.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256

/-- Mutually disjoint V7 roles, transported as the index of a versioned
primitive request. No native transaction constructor participates. -/
inductive Role where
  | header | deltas | prevouts | sequence | outputs | pqEffects | transparent
  | coinbase | spendCompact | spendNoncompact | spends | outputCompact
  | outputMemos | outputNoncompact | saplingOutputs | sapling
  | orchardCompact | orchardMemos | orchardNoncompact | orchard
  | ironwoodCompact | ironwoodMemos | ironwoodNoncompact | ironwood
  | effects | txid | pqAuth | transparentAuth | saplingAuth | orchardAuth
  | ironwoodAuth | auths | auth | amounts | scripts | pqSpent | signature
  deriving DecidableEq, Repr

/-- Concatenation is ordered; a hash contributes exactly its raw 32 bytes.
This permits tagged children and interleaved literal fields without giving a
provider control over either the tags or the schedule. -/
inductive Message where
  | bytes (value : ByteArray)
  | cat (left right : Message)
  | hash (role : Role) (person : Personalization) (body : Message)

structure Root where
  role : Role
  person : Personalization
  body : Message

def Root.child (root : Root) : Message := .hash root.role root.person root.body

structure Scope where
  job : Nat
  occurrence : Nat

structure Observation where
  role : Role
  request : Batch.Request
  digest : Digest
  deriving DecidableEq

/-- The suffix starts with the two CompactSize tags. The identifier selects
one physical signing request, not the ordinal of its response in a batch. -/
structure Suffix where
  request : Nat
  bytes : ByteArray

structure SignPlan where
  amounts : Root
  scripts : Root
  pqSpent : Root
  person : Personalization
  suffixes : List Suffix

structure Plan where
  txid : Root
  auth : Root
  signing : Option SignPlan

structure Result where
  txid : Digest
  auth : Digest
  signatures : List Digest
  trace : List Observation
  deriving DecidableEq

end Zcash.Transaction.Digest.V7
