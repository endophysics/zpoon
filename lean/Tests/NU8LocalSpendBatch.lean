module

import Zcash.Experimental.NU8.Parallel.SpendBatch.LocalExperiment
import Mathlib.Data.ZMod.Basic

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.Tests

/-- The caller can recover the signed MSM of the exact issued members and
    coefficients from a local positive byte reply, without a native premise. -/
example (s : Opportunity) (bytes : ByteArray) (extent : 16 * s.drawCount = bytes.size)
    (reply : s.evaluateLocalBytes bytes ⟨.available, .exact⟩ =
      some ⟨.ok true, some (16 * s.drawCount)⟩) :
    ∃ (full : s.drawCount = s.members.length)
      (d : Fin s.members.length → Zcash.Primitives.RedPallas.DecodedInputs),
      (∀ i : Fin s.members.length, s.members[i.val].decode = some (d i)) ∧
      signedMSM s.members d (fun i => s.rawOfAllocation bytes extent (Fin.cast full.symm i)) = .identity := by
  rw [s.evaluateLocalBytes_matches bytes extent] at reply
  have complete : (s.evaluate (s.rawOfAllocation bytes extent) ⟨.available, .exact⟩).verdict = .ok true :=
    congrArg SamplerReply.verdict (Option.some.inj reply)
  exact (s.idealEquation_iff_signedMSM _).mp ((s.completed complete).2.1.mpr rfl)

/-- Endianness and the offset of the next slot matter even though a valid
    signature alone would not reveal a coefficient byte-order error. -/
private def offsetProbe : ByteArray :=
  ⟨#[2,0,0,0,0,0,0,0, 3,0,0,0,0,0,0,4,
     255,255,255,255,255,255,255,255, 255,255,255,255,255,255,255,255]⟩

example : (localDraws offsetProbe 2 (by decide) 0).val = 2 + 3 * 2 ^ 64 + 4 * 2 ^ 120 ∧
    (localDraws offsetProbe 2 (by decide) 1).val = 2 ^ 128 - 1 := by decide

/-- A toy field control only: even nonzero distinct weights do not make
    a weighted-zero equation imply that each constituent was zero. -/
example : let z₀ : ZMod 5 := 1; let z₁ : ZMod 5 := 2
    let e₀ : ZMod 5 := 1; let e₁ : ZMod 5 := 2
    z₀ ≠ 0 ∧ z₁ ≠ 0 ∧ z₀ ≠ z₁ ∧ z₀ * e₀ + z₁ * e₁ = 0 ∧ (e₀ ≠ 0 ∨ e₁ ≠ 0) := by decide

private def emptyLocal (op : Operations) : SamplerReply :=
  evaluateLocalCore [] 0 DrawHistory.empty Fin.elim0 op

example :
    emptyLocal ⟨.fillFailure, .exact⟩ = ⟨.ok true, some 0⟩ ∧
    emptyLocal ⟨.available, .underread⟩ = ⟨.error .underread, some 0⟩ ∧
    emptyLocal ⟨.available, .overread⟩ = ⟨.error .overread, none⟩ ∧
    emptyLocal ⟨.available, .wrongCall⟩ = ⟨.error .wrongCall, none⟩ := ⟨rfl, rfl, rfl, rfl⟩

private def zeroLocal (op : Operations) : SamplerReply :=
  evaluateLocalCore [] 1 DrawHistory.empty (fun _ => 0) op

example :
    zeroLocal ⟨.unavailable, .exact⟩ = ⟨.error .unavailable, none⟩ ∧
    zeroLocal ⟨.transport, .exact⟩ = ⟨.error .transport, none⟩ ∧
    zeroLocal ⟨.fillFailure, .exact⟩ = ⟨.error .fillFailure, some 0⟩ ∧
    zeroLocal ⟨.available, .overread⟩ = ⟨.error .drawCheck, some 16⟩ := ⟨rfl, rfl, rfl, rfl⟩

#print axioms localEquation_iff
#print axioms Opportunity.rawOfAllocation_eq_byteDraws
#print axioms Opportunity.evaluateLocal_matches
#print axioms Opportunity.evaluateLocalWire_matches
#print axioms Opportunity.appendCompletedLocalHistory

end Zcash.Experimental.NU8.Parallel.SpendBatch.Tests
