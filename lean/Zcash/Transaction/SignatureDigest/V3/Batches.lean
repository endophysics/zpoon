module

public import Zcash.Transaction.SignatureDigest.V3.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Primitives.Blake2b256

namespace Batches

/-- ZIP 143 decoding and context failures at the shared staged boundary. -/
abbrev Error := Staged.Error Zcash.Transaction.SignatureDigest.V3.Error

/-- Decode/plan first, then execute exactly the two required primitive phases. -/
def runM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) :
    m (Except Error Digest) :=
  match plan view context with
  | .error error => pure (.error (.digest error))
  | .ok plan => Staged.runPlanM exchange job occurrence context plan

/-- Decode the caller's exact bounded V3 interval before issuing any primitive
request, retaining the parsed source view with the checked digest. -/
def decodeExactM [Monad m]
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job occurrence : Nat) (cursor : Zcash.Encoding.Fields.Cursor) (context : Context) :
    m (Except Error (Digest × Zcash.Transaction.V3.View)) := do
  match Zcash.Transaction.V3.decodeExact cursor with
  | .error error => pure (.error (.digest (.wire error)))
  | .ok view =>
    match ← runM exchange job occurrence view context with
    | .error error => pure (.error error)
    | .ok digest => pure (.ok (digest, view))

def decodeExact (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
    List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job occurrence : Nat) (cursor : Zcash.Encoding.Fields.Cursor) (context : Context) :
    Except Error (Digest × Zcash.Transaction.V3.View) :=
  decodeExactM (m := Id) exchange job occurrence cursor context

def run (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
    List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) :
    Except Error Digest :=
  runM (m := Id) exchange job occurrence view context

end Batches

end Zcash.Transaction.SignatureDigest.V3
