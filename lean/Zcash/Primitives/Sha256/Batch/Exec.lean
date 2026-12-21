module

public import Zcash.Primitives.Sha256.Batch.Spec

@[expose] public section

namespace Zcash.Primitives.Sha256.Batch

open Zcash.Types (Hash32)

def request (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray) : Request :=
  ⟨job, stage, index, input⟩

def plan (job : Nat) (stage : Stage) (inputs : List ByteArray) : List Request :=
  inputs.mapIdx fun index input => request job stage index input

def planAt (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray) : Request :=
  request job stage index input

/-- Plan a double-SHA batch whose request indices are source ordinals rather
than positions in a filtered batch. -/
def planIndexed (job : Nat) (stage : Stage) (inputs : List (Nat × ByteArray)) : List Request :=
  inputs.map fun input => request job stage input.1 input.2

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
  first.mapIdx fun index digest => request job (.second domain) index digest.val

def planSecondAt (job : Nat) (domain : Domain) (index : Nat) (first : Digest) : Request :=
  request job (.second domain) index first.val

def planSecondIndexed (domain : Domain) (first : List Request) (digests : List Digest) :
    List Request :=
  (first.zip digests).map fun pair =>
    request pair.1.job (.second domain) pair.1.index pair.2.val

def finishOne (digest : Digest) : Hash32 :=
  digest.toHash32

def finish (second : List Digest) : List Hash32 :=
  second.map Digest.toHash32

/-- One checked SHA reply in raw digest order. Callers with non-`uint256`
transport conventions, such as the raw block fingerprint, keep this value
until applying their own specified conversion. -/
def runSingleDigestM [Monad m] (exchange : List Request → m (List Reply))
    (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray) :
    m (Except Error Digest) :=
  if _ : input.size ≤ maxInputBytes then do
    let request := planAt job stage index input
    match check [request] (← exchange [request]) with
    | .error error => pure (.error error)
    | .ok [digest] => pure (.ok digest)
    | .ok _ => pure (.error .wrongCardinality)
  else pure (.error .inputLimit)

def runSingleM [Monad m] (exchange : List Request → m (List Reply))
    (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray) :
    m (Except Error Hash32) := do
  match ← runSingleDigestM exchange job stage index input with
  | .error error => pure (.error error)
  | .ok digest => pure (.ok (finishOne digest))

def runDoubleAtM [Monad m] (exchange : List Request → m (List Reply))
    (job : Nat) (domain : Domain) (index : Nat) (input : ByteArray) :
    m (Except Error Hash32) :=
  if _ : input.size ≤ maxInputBytes then do
    let first := planAt job (.first domain) index input
    match check [first] (← exchange [first]) with
    | .error error => pure (.error error)
    | .ok [firstDigest] =>
      let second := planSecondAt job domain index firstDigest
      match check [second] (← exchange [second]) with
      | .error error => pure (.error error)
      | .ok [secondDigest] => pure (.ok (finishOne secondDigest))
      | .ok _ => pure (.error .wrongCardinality)
    | .ok _ => pure (.error .wrongCardinality)
  else pure (.error .inputLimit)

def runDoubleIndexedM [Monad m] (exchange : List Request → m (List Reply))
    (job : Nat) (domain : Domain) (inputs : List (Nat × ByteArray)) :
    m (Except Error (List Hash32)) :=
  if inputs.all (fun input => decide (input.2.size ≤ maxInputBytes)) then do
    let first := planIndexed job (.first domain) inputs
    match check first (← exchange first) with
    | .error error => pure (.error error)
    | .ok firstDigests =>
      let second := planSecondIndexed domain first firstDigests
      if _ : second.length = firstDigests.length then
        match check second (← exchange second) with
        | .error error => pure (.error error)
        | .ok secondDigests => pure (.ok (finish secondDigests))
      else pure (.error .wrongCardinality)
  else pure (.error .inputLimit)

def runSingleDigest (exchange : List Request → List Reply) (job : Nat) (stage : Stage)
    (index : Nat) (input : ByteArray) : Except Error Digest :=
  runSingleDigestM (m := Id) exchange job stage index input

def runSingle (exchange : List Request → List Reply) (job : Nat) (stage : Stage)
    (index : Nat) (input : ByteArray) : Except Error Hash32 :=
  runSingleM (m := Id) exchange job stage index input

def runDoubleAt (exchange : List Request → List Reply) (job : Nat) (domain : Domain)
    (index : Nat) (input : ByteArray) : Except Error Hash32 :=
  runDoubleAtM (m := Id) exchange job domain index input

def runDoubleIndexed (exchange : List Request → List Reply) (job : Nat) (domain : Domain)
    (inputs : List (Nat × ByteArray)) : Except Error (List Hash32) :=
  runDoubleIndexedM (m := Id) exchange job domain inputs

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

/-- Deterministic interpreter exchange; no transport or primitive-truth claim. -/
def ideal (sha : Interpretation) (requests : List Request) : List Reply :=
  requests.map fun request => ⟨request, (sha request.input).val⟩

end Zcash.Primitives.Sha256.Batch
