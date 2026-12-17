module

public import Zcash.Transaction.V3.Proofs

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

private theorem sum_fixed {α : Type} (items : List α) (length : Nat) :
    (items.map (fun _ => length)).sum = items.length * length := by
  induction items with
  | nil => simp
  | cons head rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- The exact V3 wire length uses the actual canonical widths of all three
counts, transparent script footprints, both retained four-byte scalars, and
the conditional JoinSplit authorization tail. -/
theorem ViewWireSpec.wire_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.span.length = 16 + compactSizeWidth view.inputs.length +
      (view.inputs.map Transparent.Wire.InputView.wireLength).sum +
      compactSizeWidth view.outputs.length + (view.outputs.map Transparent.Wire.OutputView.wireLength).sum +
      compactSizeWidth view.joinSplits.length + view.joinSplits.length * 1802 +
      (if view.joinSplits.isEmpty then 0 else 96) := by
  obtain ⟨_, start, stop, _, _, _, _, afterLock, afterExpiry, _, version, group, selected,
    inputs, outputs, lock, expiryStart, expiry, joins, auth⟩ := wire
  obtain ⟨_, lockLE, _⟩ := lock
  obtain ⟨_, expiryLE, _⟩ := expiry
  have inEnd := inputs.position_eq_width Transparent.Wire.InputView.wireLength
    Transparent.Wire.InputWireSpec.position_eq_wireLength
  have outEnd := outputs.position_eq_width Transparent.Wire.OutputView.wireLength
    Transparent.Wire.OutputWireSpec.position_eq_wireLength
  have joinEnd := joins.position_eq_width (fun _ => 1802)
    (fun entry => (Zcash.Pools.Sprout.Wire.ViewWireSpec.consumes entry).position_eq)
  rw [sum_fixed] at joinEnd
  have versionEnd := version.1.1.position_eq
  obtain ⟨_, groupLE, _⟩ := group.raw_eq_toNat
  have groupEnd := groupLE.1.position_eq
  have lockEnd := lockLE.1.position_eq
  have expiryEnd := expiryLE.1.position_eq
  have authEnd := AuthorizationOptionWireSpec.position_eq auth
  unfold Span.length
  rw [start, stop]
  omega

/-- Empty transparent vectors and no JoinSplits occupy exactly the V3
19-byte representation. -/
theorem ViewWireSpec.empty_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (inputs : view.inputs = [])
    (outputs : view.outputs = []) (joins : view.joinSplits = []) : view.span.length = 19 := by
  simp [wire.wire_length, inputs, outputs, joins, compactSizeWidth]

/-- One JoinSplit with empty transparent vectors includes the 1,802-byte
BCTV14 description and 96-byte authorization, for 1,917 bytes. -/
theorem ViewWireSpec.one_joinSplit_length {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) (inputs : view.inputs = []) (outputs : view.outputs = [])
    (joinSplit : Zcash.Pools.Sprout.Wire.View) (joins : view.joinSplits = [joinSplit]) :
    view.span.length = 1917 := by
  simp [wire.wire_length, inputs, outputs, joins, compactSizeWidth]

/-- Both retained V3 scalar intervals are valid in the original bytes and
contained in the grammar-derived complete transaction span. -/
theorem ViewWireSpec.scalar_containment {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.groupSpan.ValidFor cursor.bytes ∧ view.groupSpan.Within view.span ∧
      view.expirySpan.ValidFor cursor.bytes ∧ view.expirySpan.Within view.span := by
  have total := wire.advances
  obtain ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs, afterOutputs,
    afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs, lock,
    expiryStart, expiry, joins, authorization⟩ := wire
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
  obtain ⟨lockRaw, lockLE, lockValue⟩ := lock.raw_eq_toNat
  obtain ⟨expiryRaw, expiryLE, expiryValue⟩ := expiry.raw_eq_toNat
  have v := version.1.1.advances
  have g := groupLE.1.advances
  have i := inputs.advances Transparent.Wire.inputWireMinimum
  have o := outputs.advances Transparent.Wire.outputWireMinimum
  have l := lockLE.1.advances
  have e := expiryLE.1.advances
  have j := joins.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have a := authorizationOption_advances (j.nextValid j.1) authorization
  have versionEnd := version.1.1.position_eq
  have groupEnd := groupLE.1.position_eq
  have expiryEnd := expiryLE.1.position_eq
  have groupToEnd : afterGroup.position ≤ next.position := by
    exact Nat.le_trans i.position_le (Nat.le_trans o.position_le
      (Nat.le_trans l.position_le (Nat.le_trans e.position_le
        (Nat.le_trans j.position_le a.position_le))))
  have lockFromStart : cursor.position ≤ afterLock.position := by
    exact Nat.le_trans v.position_le (Nat.le_trans g.position_le
      (Nat.le_trans i.position_le (Nat.le_trans o.position_le l.position_le)))
  have expiryToEnd : afterExpiry.position ≤ next.position :=
    Nat.le_trans j.position_le a.position_le
  have cursorFits : cursor.limit ≤ cursor.bytes.size := total.1.2
  have nextFits : next.position ≤ cursor.limit := total.2.2.2.2
  constructor
  · rw [show view.groupSpan = ⟨view.cursor.position + 4, view.cursor.position + 8⟩ from rfl,
      cursorEq]
    change cursor.position + 4 ≤ cursor.position + 8 ∧ cursor.position + 8 ≤ cursor.bytes.size
    constructor <;> omega
  constructor
  · unfold Span.Within
    rw [show view.groupSpan = ⟨view.cursor.position + 4, view.cursor.position + 8⟩ from rfl,
      cursorEq, startEq, stopEq]
    change cursor.position ≤ cursor.position + 4 ∧ cursor.position + 8 ≤ next.position
    constructor <;> omega
  constructor
  · rw [show view.expirySpan = ⟨view.expiryStart, view.expiryStart + 4⟩ from rfl, expiryStart]
    change afterLock.position ≤ afterLock.position + 4 ∧
      afterLock.position + 4 ≤ cursor.bytes.size
    constructor <;> omega
  · unfold Span.Within
    rw [show view.expirySpan = ⟨view.expiryStart, view.expiryStart + 4⟩ from rfl,
      expiryStart, startEq, stopEq]
    change cursor.position ≤ afterLock.position ∧ afterLock.position + 4 ≤ next.position
    constructor <;> omega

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

/-- Every opaque subspan and authorization range is valid in and contained by
its grammar-derived V3 transaction span. -/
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
  obtain ⟨_, start, stop, _, _, _, _, afterLock, afterExpiry, afterJoins, version, group,
    selected, inputs, outputs, lock, expiryStart, expiry, joins, auth⟩ := wire
  obtain ⟨_, lockLE, _⟩ := lock
  obtain ⟨_, expiryLE, _⟩ := expiry
  have v := version.1.1.advances
  obtain ⟨_, groupLE, _⟩ := group.raw_eq_toNat
  have g := groupLE.1.advances
  have i := inputs.advances Transparent.Wire.inputWireMinimum
  have o := outputs.advances Transparent.Wire.outputWireMinimum
  have l := lockLE.1.advances
  have e := expiryLE.1.advances
  have j := joins.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have a := authorizationOption_advances (j.nextValid j.1) auth
  have afterInputsToEnd : _ := Nat.le_trans o.position_le (Nat.le_trans l.position_le
    (Nat.le_trans e.position_le (Nat.le_trans j.position_le a.position_le)))
  have afterOutputsToEnd : _ := Nat.le_trans l.position_le
    (Nat.le_trans e.position_le (Nat.le_trans j.position_le a.position_le))
  have afterLockToEnd : _ := Nat.le_trans e.position_le (Nat.le_trans j.position_le a.position_le)
  have afterExpiryToEnd : _ := Nat.le_trans j.position_le a.position_le
  have afterJoinsToEnd : _ := a.position_le
  have afterGroupToEnd : _ := Nat.le_trans i.position_le afterInputsToEnd
  have afterVersionToEnd : _ := Nat.le_trans g.position_le afterGroupToEnd
  have cursorToGroup := Nat.le_trans v.position_le g.position_le
  have cursorToInputs := Nat.le_trans cursorToGroup i.position_le
  have cursorToOutputs := Nat.le_trans cursorToInputs o.position_le
  have cursorToLock := Nat.le_trans cursorToOutputs l.position_le
  have cursorToExpiry := Nat.le_trans cursorToLock e.position_le
  have cursorToJoins := Nat.le_trans cursorToExpiry j.position_le
  have afterGroupBytes := g.2.1.trans v.2.1
  have afterInputsBytes := i.2.1.trans afterGroupBytes
  have afterOutputsBytes := o.2.1.trans afterInputsBytes
  have afterLockBytes := l.2.1.trans afterOutputsBytes
  have afterExpiryBytes := e.2.1.trans afterLockBytes
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [start, stop]
    exact total.position_le
  · rw [stop]
    exact Nat.le_trans total.2.2.2.2 total.1.2
  · exact countedFootprints inputs Transparent.Wire.inputWireMinimum _
      Transparent.Wire.inputWireSpec_script_bounds afterGroupBytes (start.symm ▸ cursorToGroup)
      (stop.symm ▸ afterInputsToEnd)
  · exact countedFootprints outputs Transparent.Wire.outputWireMinimum _
      Transparent.Wire.outputWireSpec_script_bounds afterInputsBytes (start.symm ▸ cursorToInputs)
      (stop.symm ▸ afterOutputsToEnd)
  · apply countedFootprints joins Zcash.Pools.Sprout.Wire.elementMinimum _ _ afterExpiryBytes
      (start.symm ▸ cursorToExpiry) (stop.symm ▸ a.position_le)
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
    have authStart := cursorToJoins
    have authBytes := j.2.1.trans afterExpiryBytes
    rcases key with ⟨keyConsumes, keyStart, keyStop⟩
    rcases signature with ⟨sigConsumes, sigStart, sigStop⟩
    unfold Span.ValidFor Span.Within
    rw [keyStart, keyStop, sigStart, sigStop, start, stop]
    exact ⟨⟨keyConsumes.advances.position_le,
      by rw [← authBytes]; exact Nat.le_trans keyConsumes.2.2 keyConsumes.1.2⟩,
      ⟨authStart, sigConsumes.advances.position_le⟩,
      ⟨sigConsumes.advances.position_le, Nat.le_trans total.2.2.2.2 total.1.2⟩,
      ⟨Nat.le_trans authStart keyConsumes.advances.position_le, Nat.le_refl _⟩⟩

end Zcash.Transaction.V3
