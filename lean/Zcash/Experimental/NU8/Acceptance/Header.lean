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

/-- Derive the entire contextual record before dispatching the expensive primitive.
This intermediate value alone is not a successful header check. -/
def prepare (q : Scope) (block : Block.Result) : Except Failure HeaderRecord :=
  let p := q.before.profile.consensus.pow
  let h := block.view.header
  if ¬ ((p.equihashN = 48 ∧ p.equihashK = 5 ∧ h.solution.length = 36) ∨
      (p.equihashN = 200 ∧ p.equihashK = 9 ∧ h.solution.length = 1344)) then
    if (p.equihashN = 48 ∧ p.equihashK = 5) ∨ (p.equihashN = 200 ∧ p.equihashK = 9)
    then .error (.rejected "equihash solution length")
    else .error (.unsupported "equihash parameters")
  else
    match headerChecks q.before.asState (projected block) q.receivedAt with
    | .error _ => .error (.rejected "header context")
    | .ok () =>
      match decodeCompact h.nBits.toNat with
      | none => .error (.rejected "target")
      | some target =>
        if target > p.powLimit ∨ block.headerId.value > target then .error (.rejected "proof of work")
        else
          match Zcash.Header.Compact.workFor h.nBits.toNat with
          | none => .error (.rejected "work")
          | some work => .ok ⟨block.headerId, h.time.toNat, h.nBits.toNat, work⟩

def complete (expected : Request) (record : HeaderRecord) (reply : Reply) :
    Except Failure HeaderRecord :=
  match reply with
  | .unavailable reason => .error (.provider reason)
  | .operational reason => .error (.operational reason)
  | .result owner valid =>
    if owner ≠ expected then .error (.stale "equihash request")
    else if valid = false then .error (.rejected "equihash")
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
