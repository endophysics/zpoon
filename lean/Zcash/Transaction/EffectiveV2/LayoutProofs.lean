import Zcash.Transaction.EffectiveV2.Proofs

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding.Fields

private theorem AuthorizationOptionWireSpec.position_eq {cursor next : Cursor}
    {joins : List Zcash.Pools.Sprout.Wire.View} {tail : Option AuthorizationView}
    (wire : AuthorizationOptionWireSpec cursor joins tail next) :
    next.position = cursor.position + (if joins.isEmpty then 0 else 96) := by
  cases joins <;> cases tail <;> simp [AuthorizationOptionWireSpec] at wire ⊢
  · exact congrArg Cursor.position wire
  · obtain ⟨_, key, signature⟩ := wire
    rw [signature.1.position_eq, key.1.position_eq]

private theorem sum_fixed {α : Type} (items : List α) (length : Nat) :
    (items.map (fun _ => length)).sum = items.length * length := by
  induction items with
  | nil => simp
  | cons head rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- The exact wire length includes all three actual canonical count widths,
each transparent script's actual length prefix, and the conditional tail. -/
theorem ViewWireSpec.wire_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.length = 8 + compactSizeWidth view.inputs.length +
      (view.inputs.map Transparent.Wire.InputView.wireLength).sum +
      compactSizeWidth view.outputs.length + (view.outputs.map Transparent.Wire.OutputView.wireLength).sum +
      compactSizeWidth view.joinSplits.length + view.joinSplits.length * 1802 +
      (if view.joinSplits.isEmpty then 0 else 96) := by
  obtain ⟨_, start, stop, _, _, _, _, _, version, _, inputs, outputs, lock, joins, auth⟩ := wire
  obtain ⟨_, lockLE, _⟩ := lock
  have inEnd := inputs.position_eq_width Transparent.Wire.InputView.wireLength
    Transparent.Wire.InputWireSpec.position_eq_wireLength
  have outEnd := outputs.position_eq_width Transparent.Wire.OutputView.wireLength
    Transparent.Wire.OutputWireSpec.position_eq_wireLength
  have joinEnd := joins.position_eq_width (fun _ => 1802)
    (fun entry => (Zcash.Pools.Sprout.Wire.ViewWireSpec.consumes entry).position_eq)
  rw [sum_fixed] at joinEnd
  have versionEnd := version.1.1.position_eq
  have lockEnd := lockLE.1.position_eq
  have authEnd := AuthorizationOptionWireSpec.position_eq auth
  unfold Span.length
  rw [start, stop]
  omega

/-- The empty transparent and JoinSplit vectors have an eleven-byte representation. -/
theorem ViewWireSpec.empty_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (inputs : view.inputs = [])
    (outputs : view.outputs = []) (joins : view.joinSplits = []) : view.span.length = 11 := by
  simp [wire.wire_length, inputs, outputs, joins, compactSizeWidth]

/-- One JoinSplit with empty transparent vectors includes the 96-byte tail. -/
theorem ViewWireSpec.one_joinSplit_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (inputs : view.inputs = []) (outputs : view.outputs = [])
    (joinSplit : Zcash.Pools.Sprout.Wire.View) (joins : view.joinSplits = [joinSplit]) :
    view.span.length = 1909 := by
  simp [wire.wire_length, inputs, outputs, joins, compactSizeWidth]

private theorem countedFootprints {α : Type} {element : Cursor → α → Cursor → Prop}
    {c n : Cursor} {items : List α} {minimum : Nat} {base : ByteArray} {parent : Span}
    (wire : CountedSpec element c items n) (minBound : ElementMinimum minimum element)
    (span : α → Span) (bounds : ∀ {first last item}, element first item last →
      (span item).ValidFor first.bytes ∧ first.position ≤ (span item).start ∧
        (span item).stop ≤ last.position)
    (bytes : c.bytes = base) (lower : parent.start ≤ c.position) (upper : n.position ≤ parent.stop) :
    ∀ item ∈ items, (span item).ValidFor base ∧ (span item).Within parent := by
  intro item member
  obtain ⟨first, last, entry, data, _, earlier, later⟩ := wire.member_range minBound member
  obtain ⟨valid, start, stop⟩ := bounds entry
  exact ⟨data.trans bytes ▸ valid,
    ⟨Nat.le_trans lower (Nat.le_trans earlier start), Nat.le_trans stop (Nat.le_trans later upper)⟩⟩

/-- All retained subspans are valid and inside the original transaction. The
ordered field derivation, not a caller-supplied extent, determines each of them. -/
theorem ViewWireSpec.footprints {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.ValidFor cursor.bytes ∧
    (∀ input ∈ view.inputs, input.scriptSig.ValidFor cursor.bytes ∧ input.scriptSig.Within view.span) ∧
    (∀ output ∈ view.outputs, output.scriptPubKey.ValidFor cursor.bytes ∧ output.scriptPubKey.Within view.span) ∧
    (∀ js ∈ view.joinSplits, js.span.ValidFor cursor.bytes ∧ js.span.Within view.span) ∧
    (∀ tail, view.authorization = some tail →
      tail.publicKey.ValidFor cursor.bytes ∧ tail.publicKey.Within view.span ∧
        tail.signature.ValidFor cursor.bytes ∧ tail.signature.Within view.span) := by
  have total := wire.advances
  obtain ⟨_, start, stop, _, _, _, _, afterJoins, version, _, inputs, outputs, lock, joins, auth⟩ := wire
  obtain ⟨_, lockLE, _⟩ := lock
  have v := version.1.1.advances
  have i := inputs.advances Transparent.Wire.inputWireMinimum
  have o := outputs.advances Transparent.Wire.outputWireMinimum
  have l := lockLE.1.advances
  have j := joins.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have a := authorizationOption_advances (j.nextValid j.1) auth
  have oi := Nat.le_trans l.position_le (Nat.le_trans j.position_le a.position_le)
  have vi := v.position_le
  have ii := Nat.le_trans vi i.position_le
  have li := Nat.le_trans ii (Nat.le_trans o.position_le l.position_le)
  have liBytes := l.2.1.trans (o.2.1.trans (i.2.1.trans v.2.1))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [start, stop]
    exact total.position_le
  · rw [stop]
    exact Nat.le_trans total.2.2.2.2 total.1.2
  · exact countedFootprints inputs Transparent.Wire.inputWireMinimum _
      Transparent.Wire.inputWireSpec_script_bounds v.2.1 (start.symm ▸ vi)
      (stop.symm ▸ Nat.le_trans o.position_le oi)
  · exact countedFootprints outputs Transparent.Wire.outputWireMinimum _
      Transparent.Wire.outputWireSpec_script_bounds (i.2.1.trans v.2.1) (start.symm ▸ ii)
      (stop.symm ▸ oi)
  · apply countedFootprints joins Zcash.Pools.Sprout.Wire.elementMinimum _ _ liBytes
      (start.symm ▸ li) (stop.symm ▸ a.position_le)
    intro first last js entry
    have consumed := Zcash.Pools.Sprout.Wire.ViewWireSpec.consumes entry
    change (js.span.start ≤ js.span.stop ∧ js.span.stop ≤ first.bytes.size) ∧
      first.position ≤ js.span.start ∧ js.span.stop ≤ last.position
    rw [show js.span.start = first.position from entry.1, show js.span.stop = last.position from entry.2.1]
    exact ⟨⟨consumed.advances.position_le, Nat.le_trans consumed.2.2 consumed.1.2⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  · intro tail present
    have tailWire : AuthorizationWireSpec afterJoins tail next := by
      cases js : view.joinSplits <;> simp [AuthorizationOptionWireSpec, js, present] at auth
      exact auth
    obtain ⟨_, key, signature⟩ := tailWire
    have authStart := Nat.le_trans li j.position_le
    have authBytes := j.2.1.trans liBytes
    rcases key with ⟨keyConsumes, keyStart, keyStop⟩
    rcases signature with ⟨sigConsumes, sigStart, sigStop⟩
    unfold Span.ValidFor Span.Within
    rw [keyStart, keyStop, sigStart, sigStop, start, stop]
    exact ⟨⟨keyConsumes.advances.position_le,
      by rw [← authBytes]; exact Nat.le_trans keyConsumes.2.2 keyConsumes.1.2⟩,
      ⟨authStart, sigConsumes.advances.position_le⟩,
      ⟨sigConsumes.advances.position_le, Nat.le_trans total.2.2.2.2 total.1.2⟩,
      ⟨Nat.le_trans authStart keyConsumes.advances.position_le, Nat.le_refl _⟩⟩

end Zcash.Transaction.EffectiveV2
