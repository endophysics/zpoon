module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.AdmissionSpec
public import Zcash.Header.Compact

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Header

open Zcash.Validation.Historical
open Zcash.Validation.Historical.BlockProjection
open Zcash.Header.Compact

/-- The provider sees the exact original header, parameters, and operational owner. -/
structure Request where
  job : Nat
  raw : ByteArray
  n : Nat
  k : Nat
  deriving DecidableEq

inductive Reply where
  | result (request : Request) (valid : Bool)
  | unavailable (reason : String)
  | operational (reason : String)
  deriving DecidableEq

def request (q : Scope) (block : Block.Result) : Request :=
  ⟨q.input.job, originalHeaderBytes block.view.header,
    q.before.profile.consensus.pow.equihashN, q.before.profile.consensus.pow.equihashK⟩

/-- Header-only projection: no transaction, era, or independently supplied context. -/
def projected (block : Block.Result) : Zcash.Primitives.Historical.Block :=
  fields ⟨fun _ => block.fingerprint, fun _ => block.headerId, fun _ => Zcash.Types.Hash32.zero⟩
    block.view []

/-- Run historical contextual checks with the candidate time as checking time,
so their local guard is automatically satisfied without changing historical
failure order. Check target, proof of work and work before the separate retryable
local-clock guard. Equihash and transaction checks have not yet run. -/
def prepare (q : Scope) (block : Block.Result) : Except Failure HeaderRecord :=
  let p := q.before.profile.consensus.pow
  let h := block.view.header
  if ¬ ((p.equihashN = 48 ∧ p.equihashK = 5 ∧ h.solution.length = 36) ∨
      (p.equihashN = 200 ∧ p.equihashK = 9 ∧ h.solution.length = 1344)) then
    if (p.equihashN = 48 ∧ p.equihashK = 5) ∨ (p.equihashN = 200 ∧ p.equihashK = 9)
    then .error (.rejected (.header .solutionLength))
    else .error (.unsupported "equihash parameters")
  else
    match headerChecks q.before.asState (projected block) (projected block).time with
    | .error (.rejected _ .parent) => .error (.context .wrongContext)
    | .error .localFuture => .error (.operation .association "contextual header clock")
    | .error (.unsupported _) => .error (.unsupportedCause .era "contextual header")
    | .error cause => .error (.rejected (.header (.context cause)))
    | .ok () =>
      match decodeCompact h.nBits.toNat with
      | none => .error (.rejected (.header .target))
      | some target =>
        if target > p.powLimit ∨ block.headerId.value > target then .error (.rejected (.header .proofOfWork))
        else
          match Zcash.Header.Compact.workFor h.nBits.toNat with
          | none => .error (.rejected (.header .work))
          | some work =>
            if (projected block).time ≤ q.receivedAt + q.before.profile.consensus.exceptions.localFutureSeconds then
              .ok ⟨block.headerId, h.time.toNat, h.nBits.toNat, work⟩
            else .error .timeDeferred

def complete (expected : Request) (record : HeaderRecord) (reply : Reply) :
    Except Failure HeaderRecord :=
  match reply with
  | .unavailable reason => .error (.provider reason)
  | .operational reason => .error (.operational reason)
  | .result owner valid =>
    if owner ≠ expected then .error (.stale "equihash request")
    else if valid = false then .error (.rejected (.header .equihash))
    else .ok record

def checkM [Monad m] (exchange : Request → m Reply) (q : Scope) (block : Block.Result) :
    m (Except Failure HeaderRecord) := do
  match prepare q block with
  | .error e => return .error e
  | .ok record =>
    let expected := request q block
    return complete expected record (← exchange expected)

def check (q : Scope) (block : Block.Result) (reply : Reply) : Except Failure HeaderRecord :=
  checkM (m := Id) (fun _ => reply) q block

/-- Permanent header conditions, independent of the local checking clock.
Difficulty and compact work are stated in the historical source relations,
not as successful invocations of the header checker. The supplied block's
original-byte framing and digest binding are separate `Block.Commitments`. -/
def Admissible (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) : Prop :=
  let state := q.before.asState
  let b := projected block
  b.parentHash = state.tip ∧ 4 ≤ b.version ∧
  (∃ median, Zcash.Header.Historical.SourceMedianTime state.headers.toList median ∧
    b.time < 2 ^ 32 ∧ median < b.time ∧
    (match state.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => True
    | some first => state.height + 1 < first ∨
      b.time ≤ median + state.profile.consensus.exceptions.mtpFutureSeconds)) ∧
  (q.before.profile.consensus.pow.equihashN = 48 ∧ q.before.profile.consensus.pow.equihashK = 5 ∧
      block.view.header.solution.length = 36 ∨
    q.before.profile.consensus.pow.equihashN = 200 ∧ q.before.profile.consensus.pow.equihashK = 9 ∧
      block.view.header.solution.length = 1344) ∧
  (∃ target, SourceCompactTarget block.view.header.nBits.toNat target ∧
    encodeCompact target = some block.view.header.nBits.toNat ∧
    target ≤ q.before.profile.consensus.pow.powLimit ∧ block.headerId.value ≤ target) ∧
  Zcash.Header.Historical.SourceDifficulty state.profile.consensus
    ⟨state.height, state.headers.toList, b.time⟩ (some b.nBits) ∧
  equihash (request q block) ∧
  record.hash = block.headerId ∧ record.time = block.view.header.time.toNat ∧
  record.nBits = block.view.header.nBits.toNat ∧ SourceCompactWork record.nBits record.work

/-- Environmental check-time eligibility is not a permanent validity rule.
`receivedAt` denotes the current checking time on a retry, not a reception rank. -/
def Eligible (q : Scope) (block : Block.Result) : Prop :=
  SourceLocalFuture (projected block).time q.receivedAt
    q.before.profile.consensus.exceptions.localFutureSeconds

/-- A primitive interpretation is only Equihash validity for the exact request.
The header identity itself is justified separately by `Block.Commitments`. -/
def Source (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (record : HeaderRecord) : Prop :=
  SourceHeaderContext q.before.asState (projected block) q.receivedAt ∧
  (q.before.profile.consensus.pow.equihashN = 48 ∧ q.before.profile.consensus.pow.equihashK = 5 ∧
      block.view.header.solution.length = 36 ∨
    q.before.profile.consensus.pow.equihashN = 200 ∧ q.before.profile.consensus.pow.equihashK = 9 ∧
      block.view.header.solution.length = 1344) ∧
  (∃ target, decodeCompact block.view.header.nBits.toNat = some target ∧
    target ≤ q.before.profile.consensus.pow.powLimit ∧ block.headerId.value ≤ target) ∧
  equihash (request q block) ∧
  record.hash = block.headerId ∧ record.time = block.view.header.time.toNat ∧
  record.nBits = block.view.header.nBits.toNat ∧
  SourceCompactWork record.nBits record.work


end Zcash.Experimental.NU8.Acceptance.Header
