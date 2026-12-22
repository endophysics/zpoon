module
import all Init.Data.Range.Basic
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.Values

public import Zcash.Pools.Transparent.Script.VM.Exec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- A non-signature legacy script can succeed without any primitive requests. -/
theorem true_script :
    Runs (execute ⟨0, 0, 0, 0, .modern, false⟩ ByteArray.empty (ByteArray.mk #[81])) [] (.ok ()) := by
  with_unfolding_all exact .done

/-- A false final stack item is a semantic rejection, not an accepted empty trace. -/
theorem false_script :
    Runs (execute ⟨0, 0, 0, 0, .modern, false⟩ ByteArray.empty (ByteArray.mk #[0])) [] (.error .falseTop) := by
  with_unfolding_all exact .done

/-- An invalid opcode in an inactive branch does not execute. -/
theorem skipped_invalid :
    Runs (execute ⟨0, 0, 0, 0, .modern, false⟩ ByteArray.empty
      (ByteArray.mk #[0, 99, 255, 104, 81])) [] (.ok ()) := by
  with_unfolding_all exact .done

/-- Negative zero is numerically zero and is inverted by OP_NOT. -/
theorem negative_zero_not :
    Runs (execute ⟨0, 0, 0, 0, .modern, false⟩ ByteArray.empty
      (ByteArray.mk #[1, 128, 145])) [] (.ok ()) := by
  with_unfolding_all exact .done

/-- Disabled opcodes fail even inside an inactive branch. -/
theorem skipped_disabled :
    Runs (execute ⟨0, 0, 0, 0, .modern, false⟩ ByteArray.empty
      (ByteArray.mk #[0, 99, 171, 104, 81])) [] (.error .disabled) := by
  with_unfolding_all exact .done

def policyCandidate (tag : UInt8) : Candidate :=
  ⟨⟨.lock, ByteArray.empty, 0, 172, 0⟩, 0, 0,
    ByteArray.mk #[48, 6, 2, 1, 1, 2, 1, 1, tag],
    ByteArray.mk ((#[2] : Array UInt8) ++ Array.replicate 32 0)⟩

def policyDone (r : Except Failure Bool) : Plan Bool := .done r

/-- Undefined high bits still select SINGLE in Sprout, which returns false
without a digest request when there is no corresponding output. -/
theorem sprout_masked_missing_single :
    Runs (checkCandidate ⟨0, 0, 0, 0, .sprout, false⟩ (policyCandidate 35) policyDone)
      [.attempt (policyCandidate 35)] (.ok false) := by
  with_unfolding_all exact .attempt .done

/-- ZIP-143/243 verify the same tag even when the SINGLE output is missing. -/
theorem zip_masked_missing_single :
    Runs (checkCandidate ⟨0, 0, 0, 0, .zip, false⟩ (policyCandidate 35) policyDone)
      [.attempt (policyCandidate 35),
       .verify (makeTrial (policyCandidate 35)) (ByteArray.mk (Array.replicate 32 0)) true]
      (.ok true) := by
  with_unfolding_all exact .attempt (.verify rfl .done)

/-- Undefined base types other than NONE/SINGLE remain verification
requests in the older regimes, even with no outputs. -/
theorem sprout_undefined_all :
    Runs (checkCandidate ⟨0, 0, 0, 0, .sprout, false⟩ (policyCandidate 0) policyDone)
      [.attempt (policyCandidate 0),
       .verify (makeTrial (policyCandidate 0)) (ByteArray.mk (Array.replicate 32 0)) false]
      (.ok false) := by
  with_unfolding_all exact .attempt (.verify rfl .done)

theorem zip_undefined_all :
    Runs (checkCandidate ⟨0, 0, 0, 0, .zip, false⟩ (policyCandidate 0) policyDone)
      [.attempt (policyCandidate 0),
       .verify (makeTrial (policyCandidate 0)) (ByteArray.mk (Array.replicate 32 0)) true]
      (.ok true) := by
  with_unfolding_all exact .attempt (.verify rfl .done)

theorem modern_rejects_undefined_tag :
    Runs (checkCandidate ⟨0, 0, 0, 0, .modern, false⟩ (policyCandidate 35) policyDone)
      [.attempt (policyCandidate 35)] (.error .hashType) := by
  with_unfolding_all exact .attempt .done

theorem modern_missing_single :
    Runs (checkCandidate ⟨0, 0, 0, 0, .modern, false⟩ (policyCandidate 3) policyDone)
      [.attempt (policyCandidate 3)] (.error .single) := by
  with_unfolding_all exact .attempt .done

/-- Both opcodes require an item to select before inspecting the index.
The successful case also distinguishes copying from removal. -/
private def indexCases (op : Nat) (after : Stack) : Prop :=
  let wide := ByteArray.mk #[1, 0, 0, 0, 0]
  let a := ByteArray.mk #[1]
  let b := ByteArray.mk #[2]
  localOp op [] [] = .error .underflow ∧
  localOp op [.empty] [] = .error .underflow ∧
  localOp op [wide] [] = .error .underflow ∧
  localOp op [wide, a] [] = .error .numeric ∧
  localOp op [ByteArray.mk #[129], a] [] = .error .underflow ∧
  localOp op [a, b] [] = .error .underflow ∧
  localOp op [a, b, a] [] = .ok (after, [])

example : indexCases 121 [ByteArray.mk #[1], ByteArray.mk #[2], ByteArray.mk #[1]] := by
  unfold indexCases
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : indexCases 122 [ByteArray.mk #[1], ByteArray.mk #[2]] := by
  unfold indexCases
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Zcash.Pools.Transparent.Script.VM
