module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Validation.Historical.AdmissionProofs
public import Zcash.Header.CompactProofs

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
  deriving DecidableEq

def request (q : Scope) (block : Block.Result) : Request :=
  ⟨q.input.job, originalHeaderBytes block.view.header,
    q.before.profile.consensus.pow.equihashN, q.before.profile.consensus.pow.equihashK⟩

/-- Header-only projection: no transaction, era, or independently supplied context. -/
def projected (block : Block.Result) : Zcash.Primitives.Historical.Block :=
  fields ⟨fun _ => block.fingerprint, fun _ => block.headerId, fun _ => Zcash.Types.Hash32.zero⟩
    block.view []

def check (q : Scope) (block : Block.Result) (reply : Reply) : Except Failure HeaderRecord :=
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
          | some work =>
            match reply with
            | .unavailable reason => .error (.provider reason)
            | .result owner valid =>
              if owner ≠ request q block then .error (.stale "equihash request")
              else if valid = false then .error (.rejected "equihash")
              else .ok ⟨block.headerId, h.time.toNat, h.nBits.toNat, work⟩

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

theorem check_sound (equihash : Request → Prop) (q : Scope) (block : Block.Result)
    (reply : Reply) (record : HeaderRecord)
    (faithful : ∀ owner, reply = .result owner true → equihash owner)
    (accepted : check q block reply = .ok record) :
    Source equihash q block record := by
  by_cases params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344)
  · simp only [check, params, not_true_eq_false, ↓reduceIte] at accepted
    cases ctx : headerChecks q.before.asState (projected block) q.receivedAt with
    | error e => simp [ctx] at accepted
    | ok unit =>
      cases unit
      simp only [ctx] at accepted
      cases targetEq : decodeCompact block.view.header.nBits.toNat with
      | none => simp [targetEq] at accepted
      | some target =>
        simp only [targetEq] at accepted
        by_cases limits : target > q.before.profile.consensus.pow.powLimit ∨ block.headerId.value > target
        · simp [limits] at accepted
        · simp only [limits, ↓reduceIte] at accepted
          cases workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat with
          | none => simp [workEq] at accepted
          | some work =>
            simp only [workEq] at accepted
            cases reply with
            | unavailable reason => simp at accepted
            | result owner valid =>
              by_cases ownerEq : owner = request q block
              · subst owner
                cases valid with
                | false => simp at accepted
                | true =>
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false,
                    Except.ok.injEq] at accepted
                  subst record
                  refine ⟨headerChecks_success_source _ _ _ ctx, params, ?_, ?_, rfl, rfl, rfl, ?_⟩
                  · exact ⟨target, targetEq, Nat.le_of_not_gt (fun h => limits (Or.inl h)),
                      Nat.le_of_not_gt (fun h => limits (Or.inr h))⟩
                  · exact faithful _ rfl
                  · exact (Zcash.Header.Compact.workFor_eq_some_iff _ _).mp workEq
              · simp [ownerEq] at accepted
  · simp only [check, params, not_false_eq_true, ↓reduceIte] at accepted
    split at accepted <;> contradiction

/-- The caller must bring the original-block framing and digest certificate
from block preparation; neither a supplied result nor an Equihash receipt
authenticates its own source. -/
theorem check_sound_bound (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (equihash : Request → Prop)
    (q : Scope) (block : Block.Result) (reply : Reply) (record : HeaderRecord)
    (original : Block.Commitments sha blake q.input.cursor block)
    (faithful : ∀ owner, reply = .result owner true → equihash owner)
    (accepted : check q block reply = .ok record) :
    Block.Commitments sha blake q.input.cursor block ∧ Source equihash q block record :=
  ⟨original, check_sound equihash q block reply record faithful accepted⟩

/-- Constructive progress for a qualified header and a truthful associated reply. -/
theorem check_progress (q : Scope) (block : Block.Result) (target work : Nat)
    (params : (q.before.profile.consensus.pow.equihashN = 48 ∧
      q.before.profile.consensus.pow.equihashK = 5 ∧ block.view.header.solution.length = 36) ∨
      (q.before.profile.consensus.pow.equihashN = 200 ∧
      q.before.profile.consensus.pow.equihashK = 9 ∧ block.view.header.solution.length = 1344))
    (context : headerChecks q.before.asState (projected block) q.receivedAt = .ok ())
    (decoded : decodeCompact block.view.header.nBits.toNat = some target)
    (limit : target ≤ q.before.profile.consensus.pow.powLimit)
    (pow : block.headerId.value ≤ target)
    (workEq : Zcash.Header.Compact.workFor block.view.header.nBits.toNat = some work) :
    check q block (.result (request q block) true) =
      .ok ⟨block.headerId, block.view.header.time.toNat, block.view.header.nBits.toNat, work⟩ := by
  simp [check, params, context, decoded, Nat.not_lt_of_ge limit, Nat.not_lt_of_ge pow, workEq]

theorem work_formula (bits work : Nat) (h : Zcash.Header.Compact.workFor bits = some work) :
    SourceCompactWork bits work :=
  (Zcash.Header.Compact.workFor_eq_some_iff bits work).mp h

end Zcash.Experimental.NU8.Acceptance.Header
