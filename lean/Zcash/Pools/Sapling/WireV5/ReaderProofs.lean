module

public import Zcash.Pools.Sapling.WireV5.ExtentProofs
public import Zcash.Pools.Sapling.WireV5.RefinementProofs

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

private theorem index_lt_length {α : Type} {values : List α} {index : Nat} {value : α}
    (indexed : values[index]? = some value) : index < values.length := by
  induction values generalizing index with
  | nil => simp at indexed
  | cons head tail ih =>
      cases index with
      | zero => simp
      | succ index => simpa using ih (by simpa using indexed)

private theorem exists_indexed {α : Type} (values : List α) (index : Nat)
    (bound : index < values.length) : ∃ value, values[index]? = some value := by
  induction values generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
      cases index with
      | zero => exact ⟨head, rfl⟩
      | succ index => exact ih index (by simpa using bound)

private theorem hash32_consumes {cursor next : Cursor} {value : Hash32}
    (source : Hash32WireSpec cursor value next) : cursor.Consumes next 32 := by
  rcases source with ⟨raw, wire, valueEq⟩
  exact wire.1

/-- A valid spend lookup selects that exact spend effect from the original pool
source and obtains its equal-index proof and authorization signature. -/
theorem ViewWireSpec.spend_proof_signature_association {cursor next : Cursor} {view : View}
    {index : Nat} {spend : Spend.View} (source : ViewWireSpec cursor view next)
    (indexed : view.spends[index]? = some spend) :
    ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
      view.spendProofs[index]? = some proof ∧ view.spendAuthSigs[index]? = some signature ∧
        Spend.ViewWireSpec spendStart spend spendNext ∧
          BytesSpec proofBytes proofStart proof proofNext ∧
            BytesSpec spendAuthSigBytes signatureStart signature signatureNext ∧
              spendStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
                signatureStart.bytes = cursor.bytes ∧ spendStart.limit = cursor.limit ∧
                  proofStart.limit = cursor.limit ∧ signatureStart.limit = cursor.limit := by
  rcases source with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  have spendBound := index_lt_length indexed
  cases hSpends : view.spends with
  | nil => simp [hSpends] at indexed
  | cons first rest =>
      have spendsNonempty : view.spends ≠ [] := by simp [hSpends]
      simp only [hSpends] at tails
      unfold ActiveTailWireSpec at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right spendsNonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, auth⟩
      rcases auth with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        binding, bindingEq, bindingWire⟩
      have proofBound : index < view.spendProofs.length := by rw [proofLength]; exact spendBound
      have signatureBound : index < view.spendAuthSigs.length := by rw [signatureLength]; exact spendBound
      obtain ⟨proof, proofIndexed⟩ := exists_indexed view.spendProofs index proofBound
      obtain ⟨signature, signatureIndexed⟩ := exists_indexed view.spendAuthSigs index signatureBound
      obtain ⟨spendStart, spendNext, spendWire, spendBytes, spendLimit, spendLower, spendUpper⟩ :=
        spends.at_index Spend.elementMinimum indexed
      obtain ⟨proofStart, proofNext, proofWire, proofBytes, proofLimit, proofLower, proofUpper⟩ :=
        proofSteps.at_index (fun source => source.1.advances) proofIndexed
      obtain ⟨signatureStart, signatureNext, signatureWire, signatureBytes, signatureLimit,
        signatureLower, signatureUpper⟩ :=
        signatureSteps.at_index (fun source => source.1.advances) signatureIndexed
      have spendAdvance := spends.advances Spend.elementMinimum
      have outputAdvance := outputs.advances Output.elementMinimum
      have balanceConsumes := balanceWire.1
      have anchorConsumes := hash32_consumes anchorWire
      have proofView := steps_preserve_view (fun source => source.1.advances) proofSteps
      exact ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart,
        signatureNext, proofIndexed, signatureIndexed, spendWire, proofWire, signatureWire,
        spendBytes,
        proofBytes.trans (anchorConsumes.bytes_eq.trans (balanceConsumes.bytes_eq.trans
          (outputAdvance.2.1.trans spendAdvance.2.1))),
        signatureBytes.trans (proofView.1.trans (anchorConsumes.bytes_eq.trans
          (balanceConsumes.bytes_eq.trans (outputAdvance.2.1.trans spendAdvance.2.1)))),
        spendLimit,
        proofLimit.trans (anchorConsumes.limit_eq.trans (balanceConsumes.limit_eq.trans
          (outputAdvance.2.2.1.trans spendAdvance.2.2.1))),
        signatureLimit.trans (proofView.2.1.trans (anchorConsumes.limit_eq.trans
          (balanceConsumes.limit_eq.trans (outputAdvance.2.2.1.trans spendAdvance.2.2.1))))⟩

/-- Every valid spend lookup resolves to the one serialized shared anchor span. -/
theorem ViewWireSpec.spend_shared_anchor {cursor next : Cursor} {view : View}
    {index : Nat} {spend : Spend.View} (source : ViewWireSpec cursor view next)
    (indexed : view.spends[index]? = some spend) :
    ∃ anchor anchorSpan anchorStart anchorNext,
      view.anchor = some (anchor, anchorSpan) ∧
        view.spendAnchor index = some (anchor, anchorSpan) ∧
          Hash32WireSpec anchorStart anchor anchorNext ∧
            anchorStart.bytes = cursor.bytes ∧ anchorStart.limit = cursor.limit ∧
              cursor.position ≤ anchorStart.position ∧ anchorNext.position ≤ next.position ∧
                anchorSpan.start = anchorStart.position ∧ anchorSpan.stop = anchorNext.position := by
  rcases source with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  have indexBound := index_lt_length indexed
  cases hSpends : view.spends with
  | nil => simp [hSpends] at indexed
  | cons first rest =>
      have spendsNonempty : view.spends ≠ [] := by simp [hSpends]
      simp only [hSpends] at tails
      unfold ActiveTailWireSpec at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right spendsNonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, auth⟩
      have spendAdvance := spends.advances Spend.elementMinimum
      have outputAdvance := outputs.advances Output.elementMinimum
      have anchorConsumes := hash32_consumes anchorWire
      have authorizationConsumes := auth.consumes anchorConsumes.nextValid
      exact ⟨anchor, anchorSpan, afterBalance, afterAnchor, anchorEq,
        by simp [View.spendAnchor, indexBound, anchorEq], anchorWire,
        balanceWire.1.bytes_eq.trans (outputAdvance.2.1.trans spendAdvance.2.1),
        balanceWire.1.limit_eq.trans (outputAdvance.2.2.1.trans spendAdvance.2.2.1),
        Nat.le_trans spendAdvance.position_le
          (Nat.le_trans outputAdvance.position_le balanceWire.1.advances.position_le),
        authorizationConsumes.advances.position_le, anchorStart, anchorStop⟩

/-- A valid output lookup selects that exact output effect and its equal-index
V5 Sapling proof from the original source. -/
theorem ViewWireSpec.output_proof_association {cursor next : Cursor} {view : View}
    {index : Nat} {output : Output.View} (source : ViewWireSpec cursor view next)
    (indexed : view.outputs[index]? = some output) :
    ∃ proof outputStart outputNext proofStart proofNext,
      view.outputProofs[index]? = some proof ∧ Output.ViewWireSpec outputStart output outputNext ∧
        BytesSpec proofBytes proofStart proof proofNext ∧ outputStart.bytes = cursor.bytes ∧
          proofStart.bytes = cursor.bytes ∧ outputStart.limit = cursor.limit ∧
            proofStart.limit = cursor.limit := by
  rcases source with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  have outputBound := index_lt_length indexed
  have outputsNonempty : view.outputs ≠ [] := by
    intro empty
    simp [empty] at indexed
  obtain ⟨outputStart, outputNext, outputWire, outputBytes, outputLimit, outputLower, outputUpper⟩ :=
    outputs.at_index Output.elementMinimum indexed
  have spendAdvance := spends.advances Spend.elementMinimum
  have outputAdvance := outputs.advances Output.elementMinimum
  cases hSpends : view.spends with
  | nil =>
      cases hOutputs : view.outputs with
      | nil => exact (outputsNonempty hOutputs).elim
      | cons first rest =>
          simp only [hSpends, hOutputs] at tails
          rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceWire,
            balanceStart, balanceStop, body⟩
          have spendsEmpty : view.spends = [] := hSpends
          rw [ite_eq_left spendsEmpty] at body
          rcases body with ⟨anchorNone, auth⟩
          rcases auth with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
            spendProofLength, spendProofSteps, signatureLength, signatureSteps, proofLength, proofSteps,
            binding, bindingEq, bindingWire⟩
          have proofBound : index < view.outputProofs.length := by rw [proofLength]; exact outputBound
          obtain ⟨proof, proofIndexed⟩ := exists_indexed view.outputProofs index proofBound
          obtain ⟨proofStart, proofNext, proofWire, proofBytes, proofLimit, proofLower, proofUpper⟩ :=
            proofSteps.at_index (fun source => source.1.advances) proofIndexed
          have spendProofView := steps_preserve_view (fun source => source.1.advances) spendProofSteps
          have signatureView := steps_preserve_view (fun source => source.1.advances) signatureSteps
          exact ⟨proof, outputStart, outputNext, proofStart, proofNext, proofIndexed, outputWire, proofWire,
            outputBytes.trans spendAdvance.2.1,
            proofBytes.trans (signatureView.1.trans (spendProofView.1.trans
              (balanceWire.1.bytes_eq.trans (outputAdvance.2.1.trans spendAdvance.2.1)))),
            outputLimit.trans spendAdvance.2.2.1,
            proofLimit.trans (signatureView.2.1.trans (spendProofView.2.1.trans
              (balanceWire.1.limit_eq.trans (outputAdvance.2.2.1.trans spendAdvance.2.2.1))))⟩
  | cons spend spendTail =>
      have spendsNonempty : view.spends ≠ [] := by simp [hSpends]
      simp only [hSpends] at tails
      unfold ActiveTailWireSpec at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceEq, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right spendsNonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorEq, anchorWire,
        anchorStart, anchorStop, auth⟩
      rcases auth with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        spendProofLength, spendProofSteps, signatureLength, signatureSteps, proofLength, proofSteps,
        binding, bindingEq, bindingWire⟩
      have proofBound : index < view.outputProofs.length := by rw [proofLength]; exact outputBound
      obtain ⟨proof, proofIndexed⟩ := exists_indexed view.outputProofs index proofBound
      obtain ⟨proofStart, proofNext, proofWire, proofBytes, proofLimit, proofLower, proofUpper⟩ :=
        proofSteps.at_index (fun source => source.1.advances) proofIndexed
      have spendProofView := steps_preserve_view (fun source => source.1.advances) spendProofSteps
      have signatureView := steps_preserve_view (fun source => source.1.advances) signatureSteps
      have anchorConsumes := hash32_consumes anchorWire
      exact ⟨proof, outputStart, outputNext, proofStart, proofNext, proofIndexed, outputWire, proofWire,
        outputBytes.trans spendAdvance.2.1,
        proofBytes.trans (signatureView.1.trans (spendProofView.1.trans
          (anchorConsumes.bytes_eq.trans (balanceWire.1.bytes_eq.trans
            (outputAdvance.2.1.trans spendAdvance.2.1))))),
        outputLimit.trans spendAdvance.2.2.1,
        proofLimit.trans (signatureView.2.1.trans (spendProofView.2.1.trans
          (anchorConsumes.limit_eq.trans (balanceWire.1.limit_eq.trans
            (outputAdvance.2.2.1.trans spendAdvance.2.2.1)))))⟩

end Zcash.Pools.Sapling.WireV5
