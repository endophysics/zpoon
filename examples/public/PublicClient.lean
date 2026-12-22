module

import Zcash.Transaction.V1.SourceBytesProofs
import Zcash.Primitives.Blake2b256.Exec
import Zcash.Primitives.Blake2b256.Batch.Proofs
import Zcash.Accounting.ArithmeticProofs
import Zcash.Validation.Historical.HistoryStaged
meta import Zcash.Transaction.V1.SourceBytesProofs
meta import Zcash.Primitives.Blake2b256.Exec
meta import Zcash.Primitives.Blake2b256.Batch.Proofs
meta import Zcash.Accounting.ArithmeticProofs
meta import Zcash.Validation.Historical.HistoryStaged

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Primitives.Blake2b256
open Zcash.Accounting

-- A V1 transaction containing a negative output and its original script bytes.
def raw : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 1, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    2, 0x00, 0x51, 0x78, 0x56, 0x34, 0x12]⟩

theorem original_readback (cursor next : Cursor) (view : V1.View)
    (parsed : V1.decodePrefix cursor = .ok (view, next)) :
    V1.encode view.materialize = some (view.span.extract view.bytes) :=
  V1.encode_original_of_decodePrefix cursor view next parsed

-- The expectation was cross-checked against the reference BLAKE2 implementation
-- and Python hashlib.blake2b(digest_size=32, person=...).
def personal : Personalization :=
  ⟨⟨#[0xff, 0x80, 0x00, 0x42, 0x10, 0x00, 0x07, 0x01,
      0x88, 0x00, 0x7f, 0x20, 0xa5, 0xc3, 0x00, 0xe1]⟩, rfl⟩

def expected : ByteArray := ⟨#[0xf3, 0xc8, 0x31, 0x91, 0xcf, 0xe5, 0xb6, 0x3f,
  0x7d, 0x24, 0x52, 0x3f, 0x8b, 0x4a, 0xa6, 0x10, 0x05, 0x15, 0x2d, 0x19,
  0x89, 0x2d, 0xf1, 0xff, 0xe1, 0x61, 0xf6, 0xb1, 0xc7, 0x7a, 0xc8, 0x70]⟩

-- Association is checked, but equality to an interpretation requires Truthful;
-- neither the batch checker nor this example establishes native verification.
def provider (requests : List Batch.Request) : List Batch.Reply :=
  requests.map fun request => ⟨request, (hash request.personalization request.input).val⟩

theorem checked_provider {requests : List Batch.Request} {replies : List Batch.Reply}
    {digests : List Digest} (accepted : Batch.check requests replies = .ok digests) :
    Batch.Checked requests replies digests := (Batch.check_iff _ _ _).mp accepted

theorem accounting_source {a b result : Int}
    (accepted : checkedAdd false a b = some result) :
    ValidAmount false a ∧ ValidAmount false b ∧ result = a + b ∧ ValidAmount false result :=
  (checkedAdd_iff false a b result).mp accepted

def parseOK : Bool :=
  match V1.decodeExact ⟨raw, 0, raw.size⟩ with
  | .ok view => V1.encode view.materialize == some raw && view.span.extract view.bytes == raw
  | .error _ => false

def malformedOK : Bool :=
  match V1.decodeExact ⟨raw.push 0xa5, 0, raw.size + 1⟩ with
  | .error (.malformed .trailingBytes) => true
  | _ => false

-- A synthetic root hash call exercises the real staged continuation and
-- transport checks. It is not a claim that the bytes encode a history node.
def stagedOK : Bool := Id.run do
  let call : Zcash.Commitments.History.HashCall :=
    ⟨⟨.v1, 0⟩, .root, 0, 1, ⟨Array.replicate 147 0⟩⟩
  let plan := Zcash.Commitments.History.Plan.request call
  let exchange : Zcash.Commitments.History.HashCall → Batch.Request →
      Except Zcash.Validation.Historical.HistoryStaged.Error (List Batch.Reply) :=
    fun _ request => .ok (provider [request])
  let wrong : Zcash.Commitments.History.HashCall → Batch.Request →
      Except Zcash.Validation.Historical.HistoryStaged.Error (List Batch.Reply) :=
    fun _ request => .ok [⟨{ request with job := request.job + 1 },
      (hash request.personalization request.input).val⟩]
  let good := match Zcash.Validation.Historical.HistoryStaged.run (m := Id) exchange 7 .next plan with
    | .ok digest => digest.val == (hash call.epoch.personalization call.message).val
    | _ => false
  let bad := match Zcash.Validation.Historical.HistoryStaged.run (m := Id) wrong 7 .next plan with
    | .error (.reply .requestMismatch) => true
    | _ => false
  return good && bad

def batchOK : Bool := Id.run do
  let requests := Batch.planPrimitive 7 3 [(personal, ByteArray.empty)]
  let replies := provider requests
  let good := match Batch.check requests replies with
    | .ok [digest] => digest.val == expected
    | _ => false
  let bad := match replies with
    | [reply] => match Batch.check requests [{ reply with request := { reply.request with job := 8 } }] with
      | .error .requestMismatch => true
      | _ => false
    | _ => false
  return good && bad

public def main : IO Unit := do
  unless parseOK && malformedOK do throw (IO.userError "original-byte parsing failed")
  unless (hash personal ByteArray.empty).val == expected do throw (IO.userError "hash vector failed")
  unless checkedAdd false 4 5 == some 9 && checkedSub false 4 5 == none do
    throw (IO.userError "checked accounting failed")
  unless batchOK && stagedOK do throw (IO.userError "provider association failed")
  IO.println "public workflows: parse, hash, accounting, provider: ok"
