module

import all Zcash.Transaction.SignatureDigest.V4.Proofs
public import Zcash.Transaction.SignatureDigest.HistoricalFootprints
public import Zcash.Transaction.SignatureDigest.V4.Sizes
public import Zcash.Transaction.V4.LayoutProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields Zcash.Primitives.Blake2b256

/-- There are at most six component requests. Their total payload fits in the
original transaction, including each Sapling Spend prefix (without its
signature) and complete Sapling Output. -/
theorem plan_noInputAll_components {view : Zcash.Transaction.V4.View} {branchId : UInt32}
    {schedule : Plan} (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (chosen : plan view ⟨branchId, 1, .noTransparentInput⟩ = .ok schedule) :
    schedule.componentMessages.length ≤ 6 ∧
      (schedule.componentMessages.map (fun entry => entry.2.2.size)).sum ≤ view.span.length := by
  obtain ⟨_, rfl⟩ := (plan_ok_iff _ _ _).mp chosen
  have layout := wire.wire_length
  have inputs := inputWireFootprint view.inputs
  have outputs : (outputsMessage view).size = (view.outputs.map Zcash.Transaction.Transparent.Wire.OutputView.wireLength).sum := by
    rw [outputsMessage_size, outputWireFootprint view.outputs view.bytes
      (fun o mem => (wire.footprints.2.2.1 o mem).1)]
  have joins (active : view.joinSplits.isEmpty = false) :
      (joinSplitsMessage view).size = 1698 * view.joinSplits.length + 32 ∧ 0 < view.joinSplits.length := by
    have nonempty : view.joinSplits ≠ [] := by simpa using active
    exact ⟨joinSplitsMessage_size_of_wire wire nonempty, List.length_pos_iff.mpr nonempty⟩
  simp only [canonicalPlan, componentMessages, outputsActive, selectedOutputMessage,
    show V3.anyoneCanPay 1 = false from by decide, show V3.isNone 1 = false from by decide,
    show V3.isSingle 1 = false from by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases active : view.joinSplits.isEmpty
  case' false =>
    obtain ⟨joinSize, positive⟩ := joins active
    rw [ite_eq_left positive] at layout
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      prevoutsMessage_size, sequenceMessage_size, outputs, joinSize]
  case' true =>
    simp only [↓reduceIte, List.length_append, List.length_cons, List.length_nil, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      prevoutsMessage_size, sequenceMessage_size, outputs]
  all_goals
    cases view.spends.isEmpty <;> cases view.saplingOutputs.isEmpty <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  all_goals
    try rw [saplingSpendsMessage_size_of_wire wire]
    try rw [saplingOutputsMessage_size_of_wire wire]
    omega

/-- All components fit the original block budget and the final preimage is
exactly 220 bytes. The branch changes personalization, not message size. -/
theorem plan_noInputAll_within (hash : Interpretation) {view : Zcash.Transaction.V4.View}
    {branchId : UInt32} {schedule : Plan}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (width : view.span.length ≤ Zcash.Types.maxBlockBytes)
    (chosen : plan view ⟨branchId, 1, .noTransparentInput⟩ = .ok schedule) :
    Staged.WithinLimit hash schedule := by
  have total := (plan_noInputAll_components wire chosen).2
  obtain ⟨_, rfl⟩ := (plan_ok_iff _ _ _).mp chosen
  constructor
  · intro bytes mem
    have size : bytes.size ≤ _ := message_size_le_total mem
    rw [List.map_map] at size
    exact Nat.le_trans size (Nat.le_trans total
      (Nat.le_trans width (by decide : Zcash.Types.maxBlockBytes ≤ Batch.maxInputBytes)))
  · change (match assembleFinalMessage view ⟨branchId, 1, .noTransparentInput⟩
        ((componentMessages view ⟨branchId, 1, .noTransparentInput⟩).map fun entry =>
          hash entry.2.1 entry.2.2) with
      | none => True
      | some message => message.size ≤ Batch.maxInputBytes)
    rw [assemble_components]
    have sized (p s o j sp so : Digest) :
        (finalPrefix view ⟨branchId, 1, .noTransparentInput⟩ p s o j sp so).size = 220 :=
      finalMessage_noTransparentInput_size (view := view) (context := ⟨branchId, 1, .noTransparentInput⟩)
        (prevouts := p) (sequences := s) (outputs := o) (joinSplits := j)
        (saplingSpends := sp) (saplingOutputs := so) rfl rfl
    simp only [finalMessage, sized]
    decide

end Zcash.Transaction.SignatureDigest.V4
