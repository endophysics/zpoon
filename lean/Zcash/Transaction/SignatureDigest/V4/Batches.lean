module

public import Zcash.Transaction.SignatureDigest.Staged
public import Zcash.Transaction.SignatureDigest.V4.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4.Batches

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256

/-- Source/context, provider protocol, and assembly failures remain distinct. -/
abbrev Error := Staged.Error Zcash.Transaction.SignatureDigest.V4.Error

/-- Issue exactly the active V4 component requests, then the dependent final
request. A smaller provider input limit can be selected without changing the
wire grammar or hashing interpretation. -/
def runM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job occurrence : Nat) (view : Zcash.Transaction.V4.View) (context : Context)
    (limit : Nat := Batch.maxInputBytes) : m (Except Error Digest) :=
  match V4.plan view context with
  | .error error => pure (.error (.digest error))
  | .ok planned => Staged.runPlanM exchange job occurrence context planned limit

/-- Decode exactly one bounded V4 interval before asking for any primitive
work. Return the original view alongside the digest, not a normalized DTO. -/
def decodeExactM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job occurrence : Nat) (cursor : Cursor) (context : Context)
    (limit : Nat := Batch.maxInputBytes) : m (Except Error (Digest × Zcash.Transaction.V4.View)) := do
  match Zcash.Transaction.V4.decodeExact cursor with
  | .error error => return .error (.digest (.wire error))
  | .ok view =>
    match ← runM exchange job occurrence view context limit with
    | .error error => return .error error
    | .ok digest => return .ok (digest, view)

/-- Pure specialization over decoded replies, used in the refinement proofs. -/
def decodeExact (exchange : List Batch.Request → List Batch.Reply)
    (job occurrence : Nat) (cursor : Cursor) (context : Context)
    (limit : Nat := Batch.maxInputBytes) : Except Error (Digest × Zcash.Transaction.V4.View) :=
  decodeExactM (m := Id) exchange job occurrence cursor context limit

end Zcash.Transaction.SignatureDigest.V4.Batches
