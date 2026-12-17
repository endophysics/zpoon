module

public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.V6

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

/-- The V6 writer preserves an arbitrary accumulator and emits both pools in
physical Orchard-then-Ironwood order. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  calc
    append leading value = Orchard.WireV5.append (V5.append leading value.common) value.ironwood := rfl
    _ = Orchard.WireV5.append (leading ++ V5.append ByteArray.empty value.common) value.ironwood := by
      rw [V5.append_prefix]
    _ = (leading ++ V5.append ByteArray.empty value.common) ++
        Orchard.WireV5.append ByteArray.empty value.ironwood :=
      Orchard.WireV5.append_prefix _ _
    _ = leading ++ (V5.append ByteArray.empty value.common ++
        Orchard.WireV5.append ByteArray.empty value.ironwood) := ByteArray.append_assoc
    _ = leading ++ append ByteArray.empty value := by
      change leading ++ (V5.append ByteArray.empty value.common ++
        Orchard.WireV5.append ByteArray.empty value.ironwood) =
        leading ++ Orchard.WireV5.append (V5.append ByteArray.empty value.common) value.ironwood
      rw [Orchard.WireV5.append_prefix (V5.append ByteArray.empty value.common) value.ironwood]

/-- A complete source view materializes to exactly the checked-writer domain. -/
theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  obtain ⟨middle, front, selected, ironwood, _⟩ := wire.2.2
  have common := front.materialize_frontWellFormed
  have ironwoodWellFormed := ironwood.materialize_wellFormed
  have bytes : middle.bytes = view.bytes := by
    rw [show view.bytes = view.common.cursor.bytes from rfl, front.cursor_eq]
    exact front.advances.2.1
  refine ⟨selected, common, ?_⟩
  simpa only [View.materialize, bytes] using ironwoodWellFormed

/-- Re-encoding a V6 source view recovers exactly the selected original interval. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨middle, front, _, ironwood, _⟩ := wire.2.2
  have common : V5.append ByteArray.empty view.common.materialize =
      cursor.bytes.extract cursor.position middle.position := front.append_reconstruct
  have bytes : middle.bytes = cursor.bytes := front.advances.2.1
  have iron : Orchard.WireV5.append ByteArray.empty (view.ironwood.materialize cursor.bytes) =
      middle.bytes.extract middle.position next.position := by
    rw [← bytes]
    exact ironwood.append_reconstruct
  have replay : AppendReplay cursor middle (V5.append ByteArray.empty view.common.materialize) :=
    (AppendReplay.initial cursor).advance front.advances (by simpa using common)
  have total : AppendReplay cursor next
      (Orchard.WireV5.append (V5.append ByteArray.empty view.common.materialize)
        (view.ironwood.materialize cursor.bytes)) :=
    replay.advance ironwood.advances (by
      rw [Orchard.WireV5.append_prefix, iron])
  simpa only [append, View.materialize, View.bytes, View.cursor, front.cursor_eq] using total.original

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed]

/-- Every count or variable byte length emitted by the checked writer is
representable by its CompactSize64 field, even for values constructed without
a prior parse. This covers the overflow side without allocating huge values. -/
theorem encode_compactSize_bounds {value : Value} {bytes : ByteArray}
    (encoded : encode value = some bytes) :
    value.common.inputs.length ≤ maxCompactSize64 ∧
    value.common.outputs.length ≤ maxCompactSize64 ∧
    (∀ input ∈ value.common.inputs, input.scriptSig.size ≤ maxCompactSize64) ∧
    (∀ output ∈ value.common.outputs, output.scriptPubKey.size ≤ maxCompactSize64) ∧
    value.common.sapling.spends.length ≤ maxCompactSize64 ∧
    value.common.sapling.outputs.length ≤ maxCompactSize64 ∧
    (value.common.orchard.actions.length ≤ maxCompactSize64 ∧
      ∀ tail, value.common.orchard.tail = some tail → tail.proof.size ≤ maxCompactSize64) ∧
    (value.ironwood.actions.length ≤ maxCompactSize64 ∧
      ∀ tail, value.ironwood.tail = some tail → tail.proof.size ≤ maxCompactSize64) := by
  have poolBounds (pool : Orchard.WireV5.Value) (valid : pool.WellFormed) :
      pool.actions.length ≤ maxCompactSize64 ∧
        ∀ tail, pool.tail = some tail → tail.proof.size ≤ maxCompactSize64 := by
    refine ⟨valid.1, ?_⟩
    intro tail present
    have shape := valid.2.2
    cases actions : pool.actions with
    | nil =>
      simp only [actions, present] at shape
    | cons action rest =>
      have wellFormed : tail.WellFormed (action :: rest).length := by
        simpa only [actions, present] using shape
      exact wellFormed.2.1
  obtain ⟨_, front, ironwood⟩ := ((encode_eq_some_iff _ _).1 encoded).1
  obtain ⟨_, inputCount, outputCount, inputs, outputs, sapling, orchard⟩ := front
  exact ⟨inputCount, outputCount, inputs, fun output mem => (outputs output mem).2,
    sapling.2.2.1, sapling.2.2.2.1, poolBounds _ orchard, poolBounds _ ironwood⟩

/-- Checked encoding of a source view excludes any adjacent suffix. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.bytes) := by
  refine (encode_eq_some_iff _ _).mpr ⟨wire.materialize_wellFormed, ?_⟩
  change append ByteArray.empty view.materialize =
    view.common.cursor.bytes.extract view.common.span.start view.stop
  have cursorEq : view.common.cursor = cursor := wire.cursor_eq
  have startEq : view.common.span.start = cursor.position := wire.start_eq
  have stopEq : view.stop = next.position := wire.stop_eq
  rw [cursorEq, startEq, stopEq]
  exact wire.append_reconstruct

private theorem append_suffix {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (out : ByteArray) (value : α) (suffix : ByteArray) :
    writer out value ++ suffix = out ++ (writer ByteArray.empty value ++ suffix) := by
  rw [law out, ByteArray.append_assoc]

/-- Build the sequential front/Ironwood source relation for a checked value. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  obtain ⟨selected, commonValid, ironwoodValid⟩ := valid
  let front := V5.append leading value.common
  let iron := Orchard.WireV5.append ByteArray.empty value.ironwood
  let bytes := front ++ iron ++ suffix
  have frontSource := V5.frontWireSpec_append_with_suffix leading (iron ++ suffix)
    value.common commonValid
  have ironSource := Orchard.WireV5.wireSpec_append_with_suffix front suffix value.ironwood ironwoodValid
  have frontBytes : front ++ (iron ++ suffix) = bytes := by simp [bytes, ByteArray.append_assoc]
  have ironBytes : (front ++ iron) ++ suffix = bytes := by simp [bytes, ByteArray.append_assoc]
  have writtenEq : append leading value = front ++ iron := by
    rw [append, Orchard.WireV5.append_prefix]
  have finalBytes : append leading value ++ suffix = bytes := by
    rw [writtenEq, ironBytes]
  have ironSourceBytes : Orchard.WireV5.append front value.ironwood ++ suffix = bytes := by
    rw [Orchard.WireV5.append_prefix]
  obtain ⟨common, frontWire, commonValue⟩ := frontSource
  obtain ⟨ironwood, ironwoodWire, ironwoodValue⟩ := ironSource
  rw [frontBytes] at frontWire
  rw [ironSourceBytes] at ironwoodWire ironwoodValue
  dsimp only
  rw [finalBytes, writtenEq]
  let view : View := { common, ironwood, stop := (front ++ iron).size }
  have commonVersion : common.version = value.common.version :=
    congrArg V5.Value.version commonValue
  have commonGroup : common.groupId = value.common.groupId :=
    congrArg V5.Value.groupId commonValue
  have ironNext : (Orchard.WireV5.append front value.ironwood).size = (front ++ iron).size := by
    rw [Orchard.WireV5.append_prefix]
  rw [ironNext] at ironwoodWire
  have commonBytes : common.cursor.bytes = bytes :=
    congrArg Cursor.bytes frontWire.cursor_eq
  refine ⟨view, ?_, ?_⟩
  · refine ⟨frontWire.cursor_eq, frontWire.start_eq,
      ⟨⟨bytes, front.size, bytes.size⟩, ?_, ?_, ?_, rfl⟩⟩
    · simpa [view] using frontWire
    · change SelectsV6 common.version common.groupId
      rw [commonVersion, commonGroup]
      exact selected
    · simpa [view] using ironwoodWire
  · change (⟨common.materialize, ironwood.materialize common.cursor.bytes⟩ : Value) = value
    rw [commonValue, commonBytes, ironwoodValue]

/-- Successful checked encoding decodes exactly back to the supplied value. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, rfl⟩ := (encode_eq_some_iff value bytes).1 encoded
  obtain ⟨view, wire, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  exact ⟨view, (decodeExact_view_iff _ _).2 (by
    simpa only [ByteArray.append_empty, ByteArray.size_empty] using wire), same⟩

theorem encode_injective_on_success {left right : Value} {bytes : ByteArray}
    (a : encode left = some bytes) (b : encode right = some bytes) : left = right := by
  obtain ⟨av, ap, am⟩ := decodeExact_of_encode left bytes a
  obtain ⟨bv, bp, bm⟩ := decodeExact_of_encode right bytes b
  cases Except.ok.inj (ap.symm.trans bp)
  exact am.symm.trans bm

end Zcash.Transaction.V6
