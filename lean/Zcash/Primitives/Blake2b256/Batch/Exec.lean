module

public import Zcash.Primitives.Blake2b256.Batch.Spec

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Batch

/-- Build an exact request; the supplied index is the transparent input index,
or zero for a no-input context. -/
def request (job occurrence index : Nat) (stage : Stage)
    (personalization : Personalization) (input : ByteArray) : Request :=
  { job, occurrence, stage, index, personalization, input }

/-- Component and final messages of one signature digest share its selected
transparent input index (or zero for the no-input target). -/
def plan (job occurrence index : Nat)
    (messages : List (Stage × Personalization × ByteArray)) : List Request :=
  messages.map fun message => request job occurrence index message.1 message.2.1 message.2.2

/-- Primitive-only callers use their message ordinal as the request index. -/
def planPrimitive (job occurrence : Nat)
    (messages : List (Personalization × ByteArray)) : List Request :=
  messages.mapIdx fun index message => request job occurrence index .primitive message.1 message.2

def planWithin (requests : List Request) (limit : Nat := maxInputBytes) :
    Except Error (List Request) :=
  let bound := min limit maxInputBytes
  if requests.all (fun request => decide (request.input.size ≤ bound)) then
    .ok requests
  else .error .inputLimit

def checkLoop : List Request → List Reply → List Digest → Except Error (List Digest)
  | [], [], reversed => .ok reversed.reverse
  | request :: requests, reply :: replies, reversed =>
    if reply.request = request then
      if width : reply.digest.size = 32 then
        checkLoop requests replies (⟨reply.digest, width⟩ :: reversed)
      else .error .digestWidth
    else .error .requestMismatch
  | _, _, _ => .error .wrongCardinality

/-- Check every request field, reply count, reply ordering, and raw digest
width.  This deliberately does not make a cryptographic truthfulness claim. -/
def check (requests : List Request) (replies : List Reply) : Except Error (List Digest) :=
  checkLoop requests replies []

end Zcash.Primitives.Blake2b256.Batch
