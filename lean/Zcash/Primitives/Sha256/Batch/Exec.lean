import Zcash.Primitives.Sha256.Batch.Spec

namespace Zcash.Primitives.Sha256.Batch

open Zcash.Types (Hash32)

def plan (job : Nat) (stage : Stage) (inputs : List ByteArray) : List Request :=
  inputs.mapIdx fun index input => ⟨job, stage, index, input⟩

/-- Bound external requests before starting the process. Second-stage inputs
 are already fixed to 32 bytes by the consumer's validated digest type. -/
def planWithin (job : Nat) (stage : Stage) (inputs : List ByteArray) :
    Except Error (List Request) :=
  if inputs.all (fun input => decide (input.size ≤ maxInputBytes)) then
    .ok (plan job stage inputs)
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

/-- Check each whole scoped request and digest, not a lookup by preimage. -/
def check (requests : List Request) (replies : List Reply) : Except Error (List Digest) :=
  checkLoop requests replies []

def planSecond (job : Nat) (domain : Domain) (first : List Digest) : List Request :=
  first.mapIdx fun index digest => ⟨job, .second domain, index, digest.val⟩

def finish (second : List Digest) : List Hash32 := second.map Digest.toHash32

/-- Run the checked two-stage plan using only a single-SHA batch transport.
The same interpretation is specialized to `Id` in the pure refinement. -/
def runDoubleM [Monad m] (exchange : List Request → m (List Reply))
    (job : Nat) (domain : Domain) (inputs : List ByteArray) :
    m (Except Error (List Hash32)) :=
  match planWithin job (.first domain) inputs with
  | .error error => pure (.error error)
  | .ok first => do
    let responses ← exchange first
    match check first responses with
    | .error error => pure (.error error)
    | .ok firstDigests => do
      let second := planSecond job domain firstDigests
      let responses ← exchange second
      pure ((check second responses).map finish)

/-- Pure specialization; transport exit/failure is not modeled as SHA output. -/
def runDouble (exchange : List Request → List Reply) (job : Nat) (domain : Domain)
    (inputs : List ByteArray) : Except Error (List Hash32) :=
  runDoubleM (m := Id) exchange job domain inputs

end Zcash.Primitives.Sha256.Batch
