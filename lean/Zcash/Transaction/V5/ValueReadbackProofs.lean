module

public import Zcash.Encoding.Fields.ReconstructionProofs
public import Zcash.Pools.Orchard.WireV5.SourceBytesProofs
public import Zcash.Pools.Orchard.WireV5.ValueReadbackProofs
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
public import Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
public import Zcash.Transaction.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

private theorem prepend {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (value : α) :
    writer (leading ++ out) value = leading ++ writer out value := by
  rw [law (leading ++ out), law out, ByteArray.append_assoc]

private theorem prependCounted {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (leading out : ByteArray) (values : List α) :
    appendCounted (leading ++ out) writer values = leading ++ appendCounted out writer values :=
  prepend _ (appendCounted_prefix writer _ law · ·) leading out values

/-- The append-only writer preserves its accumulator without serializing any field twice. -/
theorem append_prefix (leading : ByteArray) (value : Value) :
    append leading value = leading ++ append ByteArray.empty value := by
  simp only [append, Envelope.append_prefix leading, prepend appendUInt32 appendUInt32_prefix,
    prependCounted Transparent.Wire.appendInput Transparent.Wire.appendInput_prefix,
    prependCounted Transparent.Wire.appendOutput Transparent.Wire.appendOutput_prefix,
    prepend Sapling.WireV5.append Sapling.WireV5.append_prefix,
    prepend Orchard.WireV5.append Orchard.WireV5.append_prefix]

theorem ViewWireSpec.materialize_wellFormed {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  obtain ⟨backing, _, _, _, envelope, selected, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have branchBytes := (wordConsumes branch).bytes_eq.trans envelope.advances.2.1
  have lockBytes := (wordConsumes lock).bytes_eq.trans branchBytes
  have expiryBytes := (wordConsumes expiry).bytes_eq.trans lockBytes
  have inputBytes := (inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans expiryBytes
  have outputBytes := (outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans inputBytes
  have saplingBytes := sapling.advances.2.1.trans outputBytes
  have i := (Transparent.Wire.inputCounted_materialized inputs).2
  have o := (Transparent.Wire.outputCounted_materialized outputs).2
  have s := sapling.materialize_wellFormed
  have j := orchard.materialize_wellFormed
  rw [expiryBytes] at i
  rw [inputBytes] at o
  rw [outputBytes] at s
  rw [saplingBytes] at j
  refine ⟨selected, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [View.materialize, List.length_map] using inputs.length_bound
  · simpa only [View.materialize, List.length_map] using outputs.length_bound
  · simpa only [View.materialize, View.bytes, backing] using i
  · simpa only [View.materialize, View.bytes, backing] using o
  · simpa only [View.materialize, View.bytes, backing] using s
  · simpa only [View.materialize, View.bytes, backing] using j

/-- Materializing a source-bound physical front needs no V5 version selection. -/
theorem FrontWireSpec.materialize_frontWellFormed {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : view.materialize.FrontWellFormed := by
  obtain ⟨backing, _, _, _, envelope, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have flagged : view.version.overwintered = true := by
    have form := envelope.wellFormed
    simpa only [Envelope.Value.WellFormed, Option.isSome_some] using form.symm
  have branchBytes := (wordConsumes branch).bytes_eq.trans envelope.advances.2.1
  have lockBytes := (wordConsumes lock).bytes_eq.trans branchBytes
  have expiryBytes := (wordConsumes expiry).bytes_eq.trans lockBytes
  have inputBytes := (inputs.advances Transparent.Wire.inputWireMinimum).2.1.trans expiryBytes
  have outputBytes := (outputs.advances Transparent.Wire.outputWireMinimum).2.1.trans inputBytes
  have saplingBytes := sapling.advances.2.1.trans outputBytes
  have i := (Transparent.Wire.inputCounted_materialized inputs).2
  have o := (Transparent.Wire.outputCounted_materialized outputs).2
  have s := sapling.materialize_wellFormed
  have j := orchard.materialize_wellFormed
  rw [expiryBytes] at i
  rw [inputBytes] at o
  rw [outputBytes] at s
  rw [saplingBytes] at j
  refine ⟨flagged, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [View.materialize, List.length_map] using inputs.length_bound
  · simpa only [View.materialize, List.length_map] using outputs.length_bound
  · simpa only [View.materialize, View.bytes, backing] using i
  · simpa only [View.materialize, View.bytes, backing] using o
  · simpa only [View.materialize, View.bytes, backing] using s
  · simpa only [View.materialize, View.bytes, backing] using j

private theorem appendRegion {α : Type} {start cursor next : Cursor} {out : ByteArray} {minimum : Nat}
    (appendValue : ByteArray → α → ByteArray) (value : α)
    (replay : AppendReplay start cursor out) (step : cursor.AdvancesAtLeast next minimum)
    (preserves : ∀ acc v, appendValue acc v = acc ++ appendValue ByteArray.empty v)
    (readBack : appendValue ByteArray.empty value = cursor.bytes.extract cursor.position next.position) :
    AppendReplay start next (appendValue out value) :=
  replay.advance step ((preserves out value).trans (congrArg (out ++ ·) readBack))

/-- Replay the independent source regions in wire order, over the same original cursor. -/
theorem ViewWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨backing, _, _, afterEnvelope, envelope, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have outEnvelope : AppendReplay cursor afterEnvelope
      (Envelope.append ByteArray.empty ⟨view.version, some view.groupId⟩) :=
    (AppendReplay.initial cursor).advance envelope.advances (by simpa using envelope.append_reconstruct)
  have outBranch := outEnvelope.fixed (wordConsumes branch) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec branch).symm
  have outLock := outBranch.fixed (wordConsumes lock) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec lock).symm
  have outExpiry := outLock.fixed (wordConsumes expiry) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec expiry).symm
  have outInputs := outExpiry.counted inputs Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.appendInput
    Transparent.Wire.appendInput_prefix Transparent.Wire.input_append_extract
  have outOutputs := outInputs.counted outputs Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.appendOutput
    Transparent.Wire.appendOutput_prefix Transparent.Wire.output_append_extract
  have outSapling := appendRegion Sapling.WireV5.append (view.sapling.materialize cursor.bytes)
    outOutputs sapling.advances Sapling.WireV5.append_prefix (by
      rw [← outOutputs.sameBytes]
      exact sapling.append_reconstruct)
  have outOrchard := appendRegion Orchard.WireV5.append (view.orchard.materialize cursor.bytes)
    outSapling orchard.advances Orchard.WireV5.append_prefix (by
      rw [← outSapling.sameBytes]
      exact orchard.append_reconstruct)
  unfold append View.materialize View.bytes
  rw [backing]
  exact outOrchard.original

/-- Re-encoding a neutral physical front recovers exactly its source extent. -/
theorem FrontWireSpec.append_reconstruct {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    append ByteArray.empty view.materialize = cursor.bytes.extract cursor.position next.position := by
  obtain ⟨backing, _, _, afterEnvelope, envelope, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have outEnvelope : AppendReplay cursor afterEnvelope
      (Envelope.append ByteArray.empty ⟨view.version, some view.groupId⟩) :=
    (AppendReplay.initial cursor).advance envelope.advances (by simpa using envelope.append_reconstruct)
  have outBranch := outEnvelope.fixed (wordConsumes branch) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec branch).symm
  have outLock := outBranch.fixed (wordConsumes lock) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec lock).symm
  have outExpiry := outLock.fixed (wordConsumes expiry) (appendUInt32_prefix _ _)
    (appendUInt32_extract_of_spec expiry).symm
  have outInputs := outExpiry.counted inputs Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.appendInput
    Transparent.Wire.appendInput_prefix Transparent.Wire.input_append_extract
  have outOutputs := outInputs.counted outputs Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.appendOutput
    Transparent.Wire.appendOutput_prefix Transparent.Wire.output_append_extract
  have outSapling := appendRegion Sapling.WireV5.append (view.sapling.materialize cursor.bytes)
    outOutputs sapling.advances Sapling.WireV5.append_prefix (by
      rw [← outOutputs.sameBytes]
      exact sapling.append_reconstruct)
  have outOrchard := appendRegion Orchard.WireV5.append (view.orchard.materialize cursor.bytes)
    outSapling orchard.advances Orchard.WireV5.append_prefix (by
      rw [← outSapling.sameBytes]
      exact orchard.append_reconstruct)
  unfold append View.materialize View.bytes
  rw [backing]
  exact outOrchard.original

theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ append ByteArray.empty value = bytes := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed]

/-- Checked encoding retains exactly the consumed bytes, excluding any suffix. -/
theorem ViewWireSpec.encode_original {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    encode view.materialize = some (view.span.extract view.bytes) := by
  refine (encode_eq_some_iff _ _).mpr ⟨wire.materialize_wellFormed, ?_⟩
  simpa only [Span.extract, View.bytes, wire.cursor_eq, wire.start_eq, wire.stop_eq] using wire.append_reconstruct

private theorem append_suffix {α : Type} (writer : ByteArray → α → ByteArray)
    (law : ∀ out value, writer out value = out ++ writer ByteArray.empty value)
    (out : ByteArray) (value : α) (suffix : ByteArray) :
    writer out value ++ suffix = out ++ (writer ByteArray.empty value ++ suffix) := by
  rw [law out, ByteArray.append_assoc]

/-- Construct the grammar from each writer's local witness, with any accumulator and suffix. -/
theorem wireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.WellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    WireSpec ⟨bytes, leading.size, bytes.size⟩ value ⟨bytes, written.size, bytes.size⟩ := by
  obtain ⟨selected, ic, oc, idom, odom, sdom, jdom⟩ := valid
  let env : Envelope.Value := ⟨value.version, some value.groupId⟩
  let h := Envelope.append leading env
  let b := appendUInt32 h value.branchId
  let l := appendUInt32 b value.lockTime
  let e := appendUInt32 l value.expiryHeight
  let i := appendCounted e Transparent.Wire.appendInput value.inputs
  let o := appendCounted i Transparent.Wire.appendOutput value.outputs
  let s := Sapling.WireV5.append o value.sapling
  let written := Orchard.WireV5.append s value.orchard
  let bytes := written ++ suffix
  let c (pos : Nat) : Cursor := ⟨bytes, pos, bytes.size⟩
  let so := Orchard.WireV5.append ByteArray.empty value.orchard ++ suffix
  let os := Sapling.WireV5.append ByteArray.empty value.sapling ++ so
  let oi := appendCounted ByteArray.empty Transparent.Wire.appendOutput value.outputs ++ os
  let ie := appendCounted ByteArray.empty Transparent.Wire.appendInput value.inputs ++ oi
  let el := appendUInt32 ByteArray.empty value.expiryHeight ++ ie
  let lb := appendUInt32 ByteArray.empty value.lockTime ++ el
  let bh := appendUInt32 ByteArray.empty value.branchId ++ lb
  have ats : bytes = s ++ so := append_suffix _ Orchard.WireV5.append_prefix _ _ _
  have ato : bytes = o ++ os := ats.trans (append_suffix _ Sapling.WireV5.append_prefix _ _ _)
  have ati : bytes = i ++ oi := ato.trans (append_suffix _
    (appendCounted_prefix Transparent.Wire.appendOutput _ Transparent.Wire.appendOutput_prefix · ·) _ _ _)
  have ate : bytes = e ++ ie := ati.trans (append_suffix _
    (appendCounted_prefix Transparent.Wire.appendInput _ Transparent.Wire.appendInput_prefix · ·) _ _ _)
  have atl : bytes = l ++ el := ate.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have atb : bytes = b ++ lb := atl.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have ath : bytes = h ++ bh := atb.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have hsource : Envelope.WireSpec (c leading.size) env (c h.size) := by
    have ok : env.WellFormed := by simp [env, Envelope.Value.WellFormed, selected.1]
    dsimp only [c]
    rw [ath]
    exact Envelope.wireSpec_append_with_suffix leading bh env ok
  have bsource : UInt32WireSpec (c h.size) value.branchId (c b.size) := by
    dsimp only [c]
    rw [atb]
    exact appendUInt32_spec_with_suffix h value.branchId lb
  have lsource : UInt32WireSpec (c b.size) value.lockTime (c l.size) := by
    dsimp only [c]
    rw [atl]
    exact appendUInt32_spec_with_suffix b value.lockTime el
  have esource : UInt32WireSpec (c l.size) value.expiryHeight (c e.size) := by
    dsimp only [c]
    rw [ate]
    exact appendUInt32_spec_with_suffix l value.expiryHeight ie
  have isource : CountedSpec Transparent.Wire.InputValueWireSpec (c e.size) value.inputs (c i.size) := by
    dsimp only [c]
    rw [ati]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.InputValueWireSpec
      Transparent.Wire.appendInput (Transparent.Wire.appendInput ByteArray.empty)
      Transparent.Wire.appendInput_prefix e value.inputs oi
        (fun before after input member =>
          Transparent.Wire.appendInput_value_spec_with_suffix before after input (idom input member)) ic
  have osource : CountedSpec Transparent.Wire.OutputValueWireSpec (c i.size) value.outputs (c o.size) := by
    dsimp only [c]
    rw [ato]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.OutputValueWireSpec
      Transparent.Wire.appendOutput (Transparent.Wire.appendOutput ByteArray.empty)
      Transparent.Wire.appendOutput_prefix i value.outputs os
        (fun before after output member =>
          Transparent.Wire.appendOutput_value_spec_with_suffix before after output
            (odom output member).1 (odom output member).2) oc
  have ssource : ∃ v, Sapling.WireV5.ViewWireSpec (c o.size) v (c s.size) ∧
      v.materialize bytes = value.sapling := by
    dsimp only [c]
    rw [ats]
    exact Sapling.WireV5.wireSpec_append_with_suffix o so value.sapling sdom
  have jsource : ∃ v, Orchard.WireV5.ViewWireSpec (c s.size) v (c written.size) ∧
      v.materialize bytes = value.orchard :=
    Orchard.WireV5.wireSpec_append_with_suffix s suffix value.orchard jdom
  obtain ⟨envelope, envelopeWire, envelopeValue⟩ := hsource
  have envelopeSpan : envelope.span = ⟨leading.size, h.size⟩ := by
    change (⟨envelope.span.start, envelope.span.stop⟩ : Span) = _
    rw [envelopeWire.1, envelopeWire.2.1]
  have envelopeEq : envelope = ⟨⟨leading.size, h.size⟩, env⟩ := by
    change (⟨envelope.span, envelope.value⟩ : Envelope.View) = _
    rw [envelopeSpan, envelopeValue]
  subst envelope
  obtain ⟨inputs, inputsWire, sameInputs⟩ := Transparent.Wire.inputCounted_views isource
  obtain ⟨outputs, outputsWire, sameOutputs⟩ := Transparent.Wire.outputCounted_views osource
  obtain ⟨sapling, saplingWire, sameSapling⟩ := ssource
  obtain ⟨orchard, orchardWire, sameOrchard⟩ := jsource
  let view : View := ⟨c leading.size, ⟨leading.size, written.size⟩, value.version, value.groupId,
    value.branchId, value.lockTime, value.expiryHeight, inputs, outputs, sapling, orchard⟩
  refine ⟨view, ⟨rfl, rfl, rfl, c h.size, envelopeWire, selected,
    ⟨c b.size, c l.size, c e.size, c i.size, c o.size, c s.size, bsource, lsource, esource,
      inputsWire, outputsWire, saplingWire, orchardWire⟩⟩, ?_⟩
  cases value
  simp only [view, View.materialize, View.bytes, c, sameInputs, sameOutputs, sameSapling, sameOrchard]


/-- A flagged common front has the same physical writer grammar regardless of
which modern version/group pair selected the body. -/
theorem frontWireSpec_append_with_suffix (leading suffix : ByteArray) (value : Value)
    (valid : value.FrontWellFormed) :
    let written := append leading value
    let bytes := written ++ suffix
    ∃ view, FrontWireSpec ⟨bytes, leading.size, bytes.size⟩ view
      ⟨bytes, written.size, bytes.size⟩ ∧ view.materialize = value := by
  obtain ⟨flagged, ic, oc, idom, odom, sdom, jdom⟩ := valid
  let env : Envelope.Value := ⟨value.version, some value.groupId⟩
  let h := Envelope.append leading env
  let b := appendUInt32 h value.branchId
  let l := appendUInt32 b value.lockTime
  let e := appendUInt32 l value.expiryHeight
  let i := appendCounted e Transparent.Wire.appendInput value.inputs
  let o := appendCounted i Transparent.Wire.appendOutput value.outputs
  let s := Sapling.WireV5.append o value.sapling
  let written := Orchard.WireV5.append s value.orchard
  let bytes := written ++ suffix
  let c (pos : Nat) : Cursor := ⟨bytes, pos, bytes.size⟩
  let so := Orchard.WireV5.append ByteArray.empty value.orchard ++ suffix
  let os := Sapling.WireV5.append ByteArray.empty value.sapling ++ so
  let oi := appendCounted ByteArray.empty Transparent.Wire.appendOutput value.outputs ++ os
  let ie := appendCounted ByteArray.empty Transparent.Wire.appendInput value.inputs ++ oi
  let el := appendUInt32 ByteArray.empty value.expiryHeight ++ ie
  let lb := appendUInt32 ByteArray.empty value.lockTime ++ el
  let bh := appendUInt32 ByteArray.empty value.branchId ++ lb
  have ats : bytes = s ++ so := append_suffix _ Orchard.WireV5.append_prefix _ _ _
  have ato : bytes = o ++ os := ats.trans (append_suffix _ Sapling.WireV5.append_prefix _ _ _)
  have ati : bytes = i ++ oi := ato.trans (append_suffix _
    (appendCounted_prefix Transparent.Wire.appendOutput _ Transparent.Wire.appendOutput_prefix · ·) _ _ _)
  have ate : bytes = e ++ ie := ati.trans (append_suffix _
    (appendCounted_prefix Transparent.Wire.appendInput _ Transparent.Wire.appendInput_prefix · ·) _ _ _)
  have atl : bytes = l ++ el := ate.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have atb : bytes = b ++ lb := atl.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have ath : bytes = h ++ bh := atb.trans (append_suffix _ appendUInt32_prefix _ _ _)
  have hsource : Envelope.WireSpec (c leading.size) env (c h.size) := by
    have ok : env.WellFormed := by simp [env, Envelope.Value.WellFormed, flagged]
    dsimp only [c]
    rw [ath]
    exact Envelope.wireSpec_append_with_suffix leading bh env ok
  have bsource : UInt32WireSpec (c h.size) value.branchId (c b.size) := by
    dsimp only [c]
    rw [atb]
    exact appendUInt32_spec_with_suffix h value.branchId lb
  have lsource : UInt32WireSpec (c b.size) value.lockTime (c l.size) := by
    dsimp only [c]
    rw [atl]
    exact appendUInt32_spec_with_suffix b value.lockTime el
  have esource : UInt32WireSpec (c l.size) value.expiryHeight (c e.size) := by
    dsimp only [c]
    rw [ate]
    exact appendUInt32_spec_with_suffix l value.expiryHeight ie
  have isource : CountedSpec Transparent.Wire.InputValueWireSpec (c e.size) value.inputs (c i.size) := by
    dsimp only [c]
    rw [ati]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.InputValueWireSpec
      Transparent.Wire.appendInput (Transparent.Wire.appendInput ByteArray.empty)
      Transparent.Wire.appendInput_prefix e value.inputs oi
        (fun before after input member =>
          Transparent.Wire.appendInput_value_spec_with_suffix before after input (idom input member)) ic
  have osource : CountedSpec Transparent.Wire.OutputValueWireSpec (c i.size) value.outputs (c o.size) := by
    dsimp only [c]
    rw [ato]
    exact appendCounted_spec_with_suffix_of_mem Transparent.Wire.OutputValueWireSpec
      Transparent.Wire.appendOutput (Transparent.Wire.appendOutput ByteArray.empty)
      Transparent.Wire.appendOutput_prefix i value.outputs os
        (fun before after output member =>
          Transparent.Wire.appendOutput_value_spec_with_suffix before after output
            (odom output member).1 (odom output member).2) oc
  have ssource : ∃ v, Sapling.WireV5.ViewWireSpec (c o.size) v (c s.size) ∧
      v.materialize bytes = value.sapling := by
    dsimp only [c]
    rw [ats]
    exact Sapling.WireV5.wireSpec_append_with_suffix o so value.sapling sdom
  have jsource : ∃ v, Orchard.WireV5.ViewWireSpec (c s.size) v (c written.size) ∧
      v.materialize bytes = value.orchard :=
    Orchard.WireV5.wireSpec_append_with_suffix s suffix value.orchard jdom
  obtain ⟨envelope, envelopeWire, envelopeValue⟩ := hsource
  have envelopeSpan : envelope.span = ⟨leading.size, h.size⟩ := by
    change (⟨envelope.span.start, envelope.span.stop⟩ : Span) = _
    rw [envelopeWire.1, envelopeWire.2.1]
  have envelopeEq : envelope = ⟨⟨leading.size, h.size⟩, env⟩ := by
    change (⟨envelope.span, envelope.value⟩ : Envelope.View) = _
    rw [envelopeSpan, envelopeValue]
  subst envelope
  obtain ⟨inputs, inputsWire, sameInputs⟩ := Transparent.Wire.inputCounted_views isource
  obtain ⟨outputs, outputsWire, sameOutputs⟩ := Transparent.Wire.outputCounted_views osource
  obtain ⟨sapling, saplingWire, sameSapling⟩ := ssource
  obtain ⟨orchard, orchardWire, sameOrchard⟩ := jsource
  let view : View := ⟨c leading.size, ⟨leading.size, written.size⟩, value.version, value.groupId,
    value.branchId, value.lockTime, value.expiryHeight, inputs, outputs, sapling, orchard⟩
  refine ⟨view, ⟨rfl, rfl, rfl, c h.size, envelopeWire,
    ⟨c b.size, c l.size, c e.size, c i.size, c o.size, c s.size, bsource, lsource, esource,
      inputsWire, outputsWire, saplingWire, orchardWire⟩⟩, ?_⟩
  cases value
  simp only [view, View.materialize, View.bytes, c, sameInputs, sameOutputs, sameSapling, sameOrchard]
/-- Successful checked encoding reads back to the exact supplied value. -/
theorem decodeExact_of_encode (value : Value) (bytes : ByteArray)
    (encoded : encode value = some bytes) :
    ∃ view, decodeExact ⟨bytes, 0, bytes.size⟩ = .ok view ∧ view.materialize = value := by
  obtain ⟨valid, rfl⟩ := (encode_eq_some_iff value bytes).1 encoded
  obtain ⟨view, wire, same⟩ := wireSpec_append_with_suffix ByteArray.empty ByteArray.empty value valid
  exact ⟨view, (decodeExact_view_iff _ _).2 (by simpa only [ByteArray.append_empty, ByteArray.size_empty] using wire), same⟩

theorem encode_injective_on_success {left right : Value} {bytes : ByteArray}
    (a : encode left = some bytes) (b : encode right = some bytes) : left = right := by
  obtain ⟨av, ap, am⟩ := decodeExact_of_encode left bytes a
  obtain ⟨bv, bp, bm⟩ := decodeExact_of_encode right bytes b
  cases Except.ok.inj (ap.symm.trans bp)
  exact am.symm.trans bm

end Zcash.Transaction.V5
