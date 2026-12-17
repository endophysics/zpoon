module

public import Zcash.Pools.Orchard.WireV5.ReaderProofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.V6

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

/-- The five retained words are read from their original V6 physical front. -/
theorem ViewWireSpec.word_readback {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.version.original.toNat = littleEndianValue cursor.bytes view.versionSpan.start 4 ∧
      view.groupId.toNat = littleEndianValue cursor.bytes view.groupSpan.start 4 ∧
        view.branchId.toNat = littleEndianValue cursor.bytes view.branchSpan.start 4 ∧
          view.lockTime.toNat = littleEndianValue cursor.bytes view.lockSpan.start 4 ∧
            view.expiryHeight.toNat = littleEndianValue cursor.bytes view.expirySpan.start 4 := by
  obtain ⟨middle, front⟩ := wire.front_source
  change view.common.version.original.toNat =
      littleEndianValue cursor.bytes view.common.versionSpan.start 4 ∧
    view.common.groupId.toNat = littleEndianValue cursor.bytes view.common.groupSpan.start 4 ∧
      view.common.branchId.toNat = littleEndianValue cursor.bytes view.common.branchSpan.start 4 ∧
        view.common.lockTime.toNat = littleEndianValue cursor.bytes view.common.lockSpan.start 4 ∧
          view.common.expiryHeight.toNat =
            littleEndianValue cursor.bytes view.common.expirySpan.start 4
  exact front.word_readback

/-- V6 physically contains twenty bytes of words and all six mandatory count
prefixes, including a distinct count for an empty Ironwood component. -/
theorem ViewWireSpec.minimum_bytes {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : cursor.position + 26 ≤ next.position :=
  wire.advances.2.2.2.1

/-- Orchard closes the neutral physical front and Ironwood starts immediately
thereafter; the two names preserve their distinct source regions. -/
theorem ViewWireSpec.orchard_ironwood_spans {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.orchard.span.stop = view.ironwood.span.start ∧ view.ironwood.span.stop = view.stop := by
  obtain ⟨middle, front, ironwood⟩ := wire.pool_source
  obtain ⟨_, _, frontStop, _, _, body⟩ := front
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, orchard⟩ := body
  constructor
  · exact orchard.2.1.trans ironwood.1.symm
  · exact ironwood.2.1.trans wire.stop_eq.symm

/-- The independently named Ironwood region begins with its own canonical
CompactSize count, even when its action list is empty. -/
theorem ViewWireSpec.ironwood_count_source {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ middle afterActions,
      Orchard.WireV5.ViewWireSpec middle view.ironwood next ∧
        CountedSpec Orchard.WireV5.Action.ViewWireSpec middle view.ironwood.actions afterActions := by
  obtain ⟨middle, ironwood⟩ := wire.ironwood_source
  have ironwoodSource := ironwood
  obtain ⟨_, _, afterActions, actions, _⟩ := ironwood
  exact ⟨middle, afterActions, ironwoodSource, actions⟩

private theorem ironwood_tail_source {cursor next : Cursor} {view : View}
    {tail : Orchard.WireV5.Tail.View} (wire : ViewWireSpec cursor view next)
    (present : view.ironwood.tail = some tail) :
    ∃ afterActions,
      Orchard.WireV5.Tail.ViewWireSpec view.ironwood.actions.length afterActions tail next := by
  obtain ⟨middle, ironwood⟩ := wire.ironwood_source
  obtain ⟨_, _, afterActions, actions, tailSource⟩ := ironwood
  cases actionValues : view.ironwood.actions with
  | nil => simp [actionValues, present] at tailSource
  | cons action rest => exact ⟨afterActions, by simpa [actionValues, present] using tailSource⟩

/-- The Ironwood aggregate proof is one source-bound opaque extent.  Its
length is the physical CompactSize value, not an Action-count formula. -/
theorem ViewWireSpec.ironwood_proof_extent_and_length {cursor next : Cursor} {view : View}
    {tail : Orchard.WireV5.Tail.View} (wire : ViewWireSpec cursor view next)
    (present : view.ironwood.tail = some tail) :
    ∃ afterActions afterAnchor afterProofLength,
      Orchard.WireV5.Tail.ViewWireSpec view.ironwood.actions.length afterActions tail next ∧
        afterActions.position ≤ tail.proof.start ∧ tail.proof.stop ≤ next.position ∧
          CompactSize64Spec afterAnchor tail.proof.length afterProofLength ∧
            tail.proofLengthSpan.start = afterAnchor.position ∧
              tail.proofLengthSpan.stop = afterProofLength.position := by
  obtain ⟨afterActions, tailWire⟩ := ironwood_tail_source wire present
  obtain ⟨lower, upper⟩ := tailWire.proof_extent
  obtain ⟨afterAnchor, afterProofLength, lengthWire, lengthStart, lengthStop⟩ :=
    tailWire.proof_length_source
  exact ⟨afterActions, afterAnchor, afterProofLength, tailWire, lower, upper,
    lengthWire, lengthStart, lengthStop⟩

/-- A source-valid Ironwood Action ordinal discovers its own component tail
and equal-index authorization signature; no signature lookup is assumed. -/
theorem ViewWireSpec.ironwood_action_signature_association {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) {index : Nat} {action : Orchard.WireV5.Action.View}
    (actionAt : view.ironwood.actions[index]? = some action) :
    ∃ tail signature actionFirst actionLast afterActions signatureFirst signatureLast,
      view.ironwood.tail = some tail ∧ tail.actionSigs[index]? = some signature ∧
        Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
          Orchard.WireV5.Tail.ViewWireSpec view.ironwood.actions.length afterActions tail next ∧
            BytesSpec Orchard.WireV5.Tail.actionSigBytes signatureFirst signature signatureLast ∧
              actionFirst.bytes = cursor.bytes ∧ signatureFirst.bytes = cursor.bytes ∧
                actionFirst.limit = cursor.limit ∧ signatureFirst.limit = cursor.limit ∧
                  cursor.position ≤ actionFirst.position ∧
                    actionLast.position ≤ signatureFirst.position ∧ signatureLast.position ≤ next.position := by
  obtain ⟨middle, front, ironwood⟩ := wire.pool_source
  obtain ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailPresent, signatureAt, actionWire, tailWire, signatureWire, actionBytes, signatureBytes,
    actionLimit, signatureLimit, actionLower, actionBeforeSignature, signatureUpper⟩ :=
      ironwood.action_signature_association actionAt
  have frontAdvance := front.advances
  exact ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailPresent, signatureAt, actionWire, tailWire, signatureWire,
    actionBytes.trans frontAdvance.2.1, signatureBytes.trans frontAdvance.2.1,
    actionLimit.trans frontAdvance.2.2.1, signatureLimit.trans frontAdvance.2.2.1,
    Nat.le_trans frontAdvance.position_le actionLower, actionBeforeSignature, signatureUpper⟩

/-- A present Ironwood binding signature is the final tail field selected from
its own source component. -/
theorem ViewWireSpec.ironwood_binding_signature {cursor next : Cursor} {view : View}
    {tail : Orchard.WireV5.Tail.View} (wire : ViewWireSpec cursor view next)
    (present : view.ironwood.tail = some tail) :
    ∃ first last, BytesSpec Orchard.WireV5.Tail.bindingSigBytes first tail.bindingSig last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  obtain ⟨middle, front, ironwood⟩ := wire.pool_source
  obtain ⟨afterActions, tailWire⟩ := ironwood_tail_source wire present
  rcases tailWire with ⟨_, _, _, _, _, _, _, afterActionSigs, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, binding⟩
  have ironwoodAdvance := ironwood.advances
  have frontAdvance := front.advances
  exact ⟨afterActionSigs, next, binding,
    binding.1.bytes_eq.symm.trans (ironwoodAdvance.2.1.trans frontAdvance.2.1),
    binding.1.limit_eq.symm.trans (ironwoodAdvance.2.2.1.trans frontAdvance.2.2.1)⟩

/-- The complete physical layout retains six independent canonical counts:
transparent inputs/outputs, Sapling spends/outputs, Orchard Actions, and the
mandatory second Ironwood Action count. -/
theorem ViewWireSpec.all_count_sources {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterExpiry afterInputs afterOutputs afterSaplingSpends afterSaplingOutputs afterSapling
      afterOrchardActions middle afterIronwoodActions,
      CountedSpec Transparent.Wire.InputWireSpec
        afterExpiry view.inputs afterInputs ∧
      CountedSpec Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
      CountedSpec Sapling.WireV5.Spend.ViewWireSpec afterOutputs view.sapling.spends afterSaplingSpends ∧
      CountedSpec Sapling.WireV5.Output.ViewWireSpec
        afterSaplingSpends view.sapling.outputs afterSaplingOutputs ∧
      CountedSpec Orchard.WireV5.Action.ViewWireSpec
        afterSapling view.orchard.actions afterOrchardActions ∧
      CountedSpec Orchard.WireV5.Action.ViewWireSpec
        middle view.ironwood.actions afterIronwoodActions := by
  obtain ⟨middle, front, ironwood⟩ := wire.pool_source
  obtain ⟨afterEnvelope, envelope, body⟩ := front.body_source
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  obtain ⟨saplingStart, saplingStop, afterSaplingSpends, afterSaplingOutputs,
    saplingSpends, saplingOutputs, _⟩ := sapling
  obtain ⟨_, _, afterOrchardActions, orchardActions, _⟩ := orchard
  obtain ⟨_, _, afterIronwoodActions, ironwoodActions, _⟩ := ironwood
  exact ⟨afterExpiry, afterInputs, afterOutputs, afterSaplingSpends, afterSaplingOutputs, afterSapling,
    afterOrchardActions, middle, afterIronwoodActions, inputs, outputs,
    saplingSpends, saplingOutputs, orchardActions, ironwoodActions⟩

/-- The common physical prefix and the two separately named Action regions
cover the V6 interval in wire order.  `all_count_sources` exposes the six
canonical counts inside those regions. -/
theorem ViewWireSpec.region_coverage {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.start = view.common.span.start ∧
      view.common.span.stop = view.orchard.span.stop ∧
        view.orchard.span.stop = view.ironwood.span.start ∧
          view.ironwood.span.stop = view.span.stop := by
  obtain ⟨middle, front, ironwood⟩ := wire.pool_source
  rcases front with ⟨commonCursor, commonStart, commonStop, afterEnvelope, envelope, body⟩
  rcases body with ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩
  rcases orchard with ⟨orchardStart, orchardStop, afterActions, actions, tails⟩
  rcases ironwood with ⟨ironwoodStart, ironwoodStop, afterIronwoodActions, ironwoodActions,
    ironwoodTails⟩
  exact ⟨rfl, commonStop.trans orchardStop.symm, orchardStop.trans ironwoodStart.symm,
    ironwoodStop.trans wire.stop_eq.symm⟩

private theorem component_tail_none_iff_actions_nil {cursor next : Cursor}
    {component : Orchard.WireV5.View}
    (source : Orchard.WireV5.ViewWireSpec cursor component next) :
    component.tail = none ↔ component.actions = [] := by
  rcases source with ⟨_, _, afterActions, actions, tails⟩
  cases actionValues : component.actions with
  | nil =>
      cases tailValue : component.tail with
      | none => simp
      | some tail => simp [actionValues, tailValue] at tails
  | cons action rest =>
      cases tailValue : component.tail with
      | none => simp [actionValues, tailValue] at tails
      | some tail => simp

/-- Orchard tail fields occur exactly when the Orchard Action count is nonzero. -/
theorem ViewWireSpec.orchard_tail_none_iff_actions_nil {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.orchard.tail = none ↔ view.orchard.actions = [] := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨orchardStart, orchard, _, _⟩ := front.orchard_source
  exact component_tail_none_iff_actions_nil orchard

/-- Ironwood has the same tail-presence shape but follows an independent
mandatory Action count. -/
theorem ViewWireSpec.ironwood_tail_none_iff_actions_nil {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.ironwood.tail = none ↔ view.ironwood.actions = [] := by
  obtain ⟨middle, ironwood⟩ := wire.ironwood_source
  exact component_tail_none_iff_actions_nil ironwood

/-- Empty Sapling effects have no balance, anchor, or binding-signature bytes. -/
theorem ViewWireSpec.sapling_empty_tail_absent {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next)
    (empty : view.sapling.spends = [] ∧ view.sapling.outputs = []) :
    view.sapling.balance = none ∧ view.sapling.anchor = none ∧ view.sapling.bindingSig = none := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨saplingStart, saplingNext, sapling, _, _⟩ := front.sapling_source
  rcases sapling with ⟨spanStart, spanStop, afterSpends, afterOutputs,
    spends, outputs, tails⟩
  change view.common.sapling.spends = [] ∧ view.common.sapling.outputs = [] at empty
  change view.common.sapling.balance = none ∧ view.common.sapling.anchor = none ∧
    view.common.sapling.bindingSig = none
  rw [empty.1, empty.2] at tails
  rcases tails with ⟨balance, anchor, spendProofs, spendSigs, outputProofs, binding, endpoint⟩
  exact ⟨balance, anchor, binding⟩

/-- Any nonempty Sapling effect list carries the physical balance and binding
signature fields; the output-only case still has no anchor by the theorem
below. -/
theorem ViewWireSpec.sapling_active_balance_binding_present {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next)
    (active : view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ []) :
    ∃ balance binding, view.sapling.balance = some balance ∧ view.sapling.bindingSig = some binding := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨saplingStart, saplingNext, sapling, _, _⟩ := front.sapling_source
  rcases sapling with ⟨spanStart, spanStop, afterSpends, afterOutputs,
    spends, outputs, tails⟩
  change view.common.sapling.spends ≠ [] ∨ view.common.sapling.outputs ≠ [] at active
  change ∃ balance binding, view.common.sapling.balance = some balance ∧
    view.common.sapling.bindingSig = some binding
  cases spendValues : view.common.sapling.spends with
  | nil =>
      cases outputValues : view.common.sapling.outputs with
      | nil => simp [spendValues, outputValues] at active
      | cons output rest =>
          rw [spendValues, outputValues] at tails
          rcases tails with ⟨balance, balanceSpan, afterBalance, balancePresent, balanceWire,
            balanceStart, balanceStop, tail⟩
          rw [spendValues] at tail
          rcases tail with ⟨anchorAbsent, authorization⟩
          rcases authorization with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
            spendProofLength, spendProofs, spendSigLength, spendSigs, outputProofLength,
            outputProofs, binding, bindingPresent, bindingWire⟩
          exact ⟨(balance, balanceSpan), binding, balancePresent, bindingPresent⟩
  | cons spend rest =>
      rw [spendValues] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balancePresent, balanceWire,
        balanceStart, balanceStop, tail⟩
      rw [spendValues] at tail
      rcases tail with ⟨anchor, anchorSpan, afterAnchor, anchorPresent, anchorWire,
        anchorStart, anchorStop, authorization⟩
      rcases authorization with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        spendProofLength, spendProofs, spendSigLength, spendSigs, outputProofLength,
        outputProofs, binding, bindingPresent, bindingWire⟩
      exact ⟨(balance, balanceSpan), binding, balancePresent, bindingPresent⟩

/-- The physical shared Sapling anchor is absent exactly when no Sapling spend
exists, including an output-only bundle. -/
theorem ViewWireSpec.sapling_anchor_none_iff_spends_nil {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.sapling.anchor = none ↔ view.sapling.spends = [] := by
  obtain ⟨middle, front⟩ := wire.front_source
  obtain ⟨saplingStart, saplingNext, sapling, _, _⟩ := front.sapling_source
  exact sapling.anchor_none_iff_spends_nil

end Zcash.Transaction.V6
