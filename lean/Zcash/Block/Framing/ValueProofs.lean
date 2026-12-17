module

public import Zcash.Block.Framing.Proofs
public import Zcash.Header.Wire.Proofs

@[expose] public section

namespace Zcash.Block.Framing

open Zcash.Encoding.Fields
open Zcash.Header

variable {α β : Type} {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}

private def MaterializedSpec (elementSpec : Cursor → α → Cursor → Prop) (materialize : α → β)
    (cursor : Cursor) (value : β) (next : Cursor) : Prop :=
  ∃ item, elementSpec cursor item next ∧ materialize item = value

private theorem steps_materialize {materialize : α → β} {count : Nat} {cursor next : Cursor}
    {items : List α} (steps : Steps elementSpec count cursor items next) :
    Steps (MaterializedSpec elementSpec materialize) count cursor (items.map materialize) next := by
  induction steps with
  | nil => exact .nil _
  | cons item _ tail => exact .cons ⟨_, item, rfl⟩ tail

private theorem steps_views {materialize : α → β} {count : Nat} {cursor next : Cursor}
    {values : List β} (steps : Steps (MaterializedSpec elementSpec materialize) count cursor values next) :
    ∃ items, Steps elementSpec count cursor items next ∧ items.map materialize = values := by
  induction steps with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons head _ tail =>
      obtain ⟨item, h, same⟩ := head
      obtain ⟨items, t, listEq⟩ := tail
      exact ⟨item :: items, .cons h t, by simp [same, listEq]⟩

private theorem steps_domain (domain : α → Prop)
    (elementDomain : ∀ {cursor value next}, elementSpec cursor value next → domain value)
    {count : Nat} {cursor next : Cursor} {items : List α}
    (steps : Steps elementSpec count cursor items next) : ∀ item ∈ items, domain item := by
  induction steps with
  | nil => simp
  | cons source _ tail =>
      intro item member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact elementDomain source
      · exact tail item inTail

/-- The independent frame implies the encoder's count and value domains. -/
theorem WireSpec.materialized_wellFormed {cursor next : Cursor} {view : View α}
    (source : WireSpec elementSpec cursor view next) (materialize : α → β) (domain : β → Prop)
    (elementDomain : ∀ {c item n}, elementSpec c item n → domain (materialize item)) :
    Value.WellFormed domain (view.materialize materialize) := by
  obtain ⟨_, header, ⟨count, _, countSource, length, steps⟩, _⟩ := source.2.2.2
  have bound := CompactSize64Spec_value_range countSource
  refine ⟨header.materialize_wellFormed, ?_, ?_⟩
  · simpa only [View.materialize, List.length_map, length] using bound
  · intro value member
    obtain ⟨item, within, rfl⟩ := List.mem_map.mp member
    exact steps_domain (domain ∘ materialize) elementDomain steps item within

/-- Re-encoding a view reconstructs exactly the consumed bytes if the lawful
materialized element encoder reconstructs each individual source interval. -/
theorem WireSpec.append_original {cursor next : Cursor} {view : View α}
    (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec) (materialize : α → β)
    (appendElement : ByteArray → β → ByteArray)
    (appends : AppendElementSpec appendElement (appendElement ByteArray.empty))
    (reconstruct : ∀ {c item n}, elementSpec c item n →
      appendElement ByteArray.empty (materialize item) = c.bytes.extract c.position n.position) :
    append appendElement ByteArray.empty (view.materialize materialize) = view.span.extract cursor.bytes := by
  obtain ⟨afterHeader, header, ⟨count, afterCount, countSource, length, steps⟩, _⟩ := source.2.2.2
  have headerBytes : Wire.append ByteArray.empty view.header.materialize =
      cursor.bytes.extract cursor.position afterHeader.position := by
    simpa [Span.extract, Wire.View.bytes, header.cursor_eq, header.start_eq, header.stop_eq] using
      header.append_reconstruct
  have minValue : ElementMinimum minimum (MaterializedSpec elementSpec materialize) :=
    fun ⟨_, h, _⟩ => minimumBound h
  have counted : CountedSpec (MaterializedSpec elementSpec materialize) afterHeader
      (view.transactions.map materialize) next :=
    ⟨count, afterCount, countSource, by simpa using length, steps_materialize steps⟩
  have elems := appendCounted_extract_of_spec (Wire.append ByteArray.empty view.header.materialize)
    (MaterializedSpec elementSpec materialize) minimum appendElement appends
    (fun ⟨_, h, same⟩ => same ▸ (reconstruct h).symm) minValue counted
  have first := header.advances
  have second := counted.advances minValue
  have full : cursor.bytes.extract cursor.position next.position =
      cursor.bytes.extract cursor.position afterHeader.position ++
        cursor.bytes.extract afterHeader.position next.position :=
    ByteArray.extract_eq_extract_append_extract afterHeader.position first.position_le second.position_le
  change appendCounted (Wire.append ByteArray.empty view.header.materialize) appendElement
    (view.transactions.map materialize) = cursor.bytes.extract view.span.start view.span.stop
  rw [elems, headerBytes, first.2.1, source.2.1, source.2.2.1]
  exact full.symm

/-- Build the independent frame of an encoded block, using the header writer
and the caller's lawful element appender in the same bounded source. -/
theorem wireSpec_append_with_suffix (materialize : α → β)
    (appendElement : ByteArray → β → ByteArray)
    (appends : AppendElementSpec appendElement (appendElement ByteArray.empty))
    (leading suffix : ByteArray) (value : Value β)
    (headerDomain : value.header.WellFormed) (countDomain : value.transactions.length ≤ maxCompactSize64)
    (elementForward : ∀ (before after : ByteArray) (tx : β), tx ∈ value.transactions →
      let encoded := appendElement before tx
      let bytes := encoded ++ after
      ∃ item, elementSpec ⟨bytes, before.size, bytes.size⟩ item ⟨bytes, encoded.size, bytes.size⟩ ∧
        materialize item = tx) :
    let encoded := append appendElement leading value
    let bytes := encoded ++ suffix
    ∃ view, WireSpec elementSpec ⟨bytes, leading.size, bytes.size⟩ view
      ⟨bytes, encoded.size, bytes.size⟩ ∧ view.materialize materialize = value := by
  let headerBytes := Wire.append leading value.header
  let encoded := appendCounted headerBytes appendElement value.transactions
  let bytes := encoded ++ suffix
  have byteEq : bytes = headerBytes ++ (appendCounted ByteArray.empty appendElement value.transactions ++ suffix) := by
    dsimp only [bytes, encoded]
    rw [appendCounted_prefix appendElement _ appends headerBytes, ByteArray.append_assoc]
  have headerSource : ∃ header, Wire.RawHeaderWireSpec ⟨bytes, leading.size, bytes.size⟩ header
      ⟨bytes, headerBytes.size, bytes.size⟩ ∧ header.materialize = value.header := by
    rw [byteEq]
    exact Wire.wireSpec_append_with_suffix leading
      (appendCounted ByteArray.empty appendElement value.transactions ++ suffix) value.header headerDomain
  have valueSource := appendCounted_spec_with_suffix_of_mem (MaterializedSpec elementSpec materialize)
    appendElement _ appends headerBytes value.transactions suffix
    (fun before after tx member => by
      simpa only [MaterializedSpec, appends before tx, ByteArray.size_append] using
        elementForward before after tx member)
    countDomain
  obtain ⟨header, headerWire, sameHeader⟩ := headerSource
  obtain ⟨count, afterCount, countWire, _, valueSteps⟩ := valueSource
  obtain ⟨items, steps, sameList⟩ := steps_views valueSteps
  let cursor : Cursor := ⟨bytes, leading.size, bytes.size⟩
  let afterHeader : Cursor := ⟨bytes, headerBytes.size, bytes.size⟩
  let next : Cursor := ⟨bytes, encoded.size, bytes.size⟩
  let view : View α := ⟨cursor, ⟨leading.size, encoded.size⟩, header,
    ⟨headerBytes.size, headerBytes.size + compactSizeWidth items.length⟩, items⟩
  refine ⟨view, ⟨rfl, rfl, rfl, afterHeader, headerWire,
    ⟨count, afterCount, countWire, steps.length_eq, steps⟩, rfl⟩, ?_⟩
  cases value
  simp_all only [view, View.materialize]

end Zcash.Block.Framing
