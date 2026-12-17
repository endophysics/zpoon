module

public import Zcash.Encoding.Fields.CompositionProofs

@[expose] public section

namespace Zcash.Encoding.Fields

/-- Agreement on an enclosing range restricts to any of its subranges. -/
theorem Span.Agrees.subspan {inner outer : Span} {left right : ByteArray}
    (agree : outer.Agrees left right) (within : inner.Within outer) :
    inner.Agrees left right :=
  fun i first last => agree i (Nat.le_trans within.1 first) (Nat.lt_of_lt_of_le last within.2)

/-- Within both backing arrays, pointwise agreement is equivalent to equality
of the exact extracted bytes. Both bounds rule out saturating extraction. -/
theorem Span.agrees_iff_extract_eq {span : Span} {left right : ByteArray}
    (leftValid : span.ValidFor left) (rightValid : span.ValidFor right) :
    span.Agrees left right ↔ span.extract left = span.extract right := by
  rcases span with ⟨start, stop⟩
  rcases leftValid with ⟨ordered, leftBound⟩
  rcases rightValid with ⟨_, rightBound⟩
  change start ≤ stop at ordered
  change stop ≤ left.size at leftBound
  change stop ≤ right.size at rightBound
  have endEq : start + (stop - start) = stop := by omega
  change (∀ i, start ≤ i → i < stop → byteAt left i = byteAt right i) ↔
    left.extract start stop = right.extract start stop
  rw [← endEq, ByteArray.extract_eq_extract_iff_getElem (by omega) (by omega)]
  constructor
  · intro agree i bound
    have same := agree (start + i) (by omega) (by omega)
    simpa only [byteAt, getElem?_pos left (start + i) (by omega : start + i < left.size),
      getElem?_pos right (start + i) (by omega : start + i < right.size), Option.some.injEq] using same
  · intro same i first last
    obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le first
    simpa only [byteAt, getElem?_pos left (start + offset) (by omega : start + offset < left.size),
      getElem?_pos right (start + offset) (by omega : start + offset < right.size), Option.some.injEq] using
      same offset (by omega)

/-- Exact consumption supplies a lower bound and preserves the cursor view. -/
theorem Cursor.Consumes.advances {cursor next : Cursor} {width : Nat}
    (consumes : cursor.Consumes next width) : cursor.AdvancesAtLeast next width :=
  ⟨consumes.1, consumes.bytes_eq, consumes.limit_eq,
    consumes.position_eq.symm ▸ Nat.le_refl _, consumes.2.2⟩

/-- A source advance cannot move backwards. -/
theorem Cursor.AdvancesAtLeast.position_le {cursor next : Cursor} {width : Nat}
    (advance : cursor.AdvancesAtLeast next width) : cursor.position ≤ next.position :=
  Nat.le_trans (Nat.le_add_right _ _) advance.2.2.2.1

/-- A cursor advance preserves its limit and cannot increase available bytes. -/
theorem Cursor.AdvancesAtLeast.remaining_le {cursor next : Cursor} {n : Nat}
    (advance : cursor.AdvancesAtLeast next n) : next.remaining ≤ cursor.remaining := by
  unfold Cursor.remaining
  rw [advance.2.2.1]
  exact Nat.sub_le_sub_left advance.position_le _

/-- Split agreement at an intermediate cursor in the same source. -/
theorem Cursor.Replacement.split {cursor middle next replacement : Cursor} {minimum : Nat}
    (frame : cursor.Replacement next replacement)
    (first : cursor.AdvancesAtLeast middle minimum) (last : middle.position ≤ next.position) :
    cursor.Replacement middle replacement ∧
      middle.Replacement next { replacement with position := middle.position } := by
  have fits := Nat.le_trans last frame.fits
  refine ⟨⟨frame.valid, frame.start_eq, fits, frame.agrees.subspan ⟨Nat.le_refl _, last⟩⟩,
    ⟨⟨fits, frame.valid.2⟩, rfl, frame.fits, ?_⟩⟩
  change (⟨middle.position, next.position⟩ : Span).Agrees middle.bytes replacement.bytes
  rw [first.2.1]
  exact frame.agrees.subspan ⟨first.position_le, Nat.le_refl _⟩

private theorem Cursor.Replacement.advance_eq {cursor next replacement : Cursor} {width : Nat}
    (frame : cursor.Replacement next replacement) (endEq : next.position = cursor.position + width) :
    replacement.advance width = { replacement with position := next.position } := by
  simp only [Cursor.advance, frame.start_eq, endEq]

private theorem Cursor.Replacement.width_fits {cursor next replacement : Cursor} {width : Nat}
    (frame : cursor.Replacement next replacement) (endEq : next.position = cursor.position + width) :
    replacement.position + width ≤ replacement.limit := by
  rw [frame.start_eq, ← endEq]
  exact frame.fits

private theorem Cursor.Replacement.offset_agrees {cursor next replacement : Cursor} {width : Nat}
    (frame : cursor.Replacement next replacement) (endEq : next.position = cursor.position + width)
    (i : Nat) (bound : i < width) :
    byteAt cursor.bytes (cursor.position + i) = byteAt replacement.bytes (replacement.position + i) := by
  rw [frame.start_eq]
  exact frame.agrees _ (Nat.le_add_right _ _) (by
    change cursor.position + i < next.position
    rw [endEq]
    omega)

/-- A bounded unsigned field transports to the same coordinates in a replacement view. -/
theorem LESpec.replace_source {width value : Nat} {cursor next replacement : Cursor}
    (source : LESpec width cursor value next) (frame : cursor.Replacement next replacement) :
    LESpec width replacement value { replacement with position := next.position } := by
  have endpoint := source.1.position_eq
  rw [← frame.advance_eq endpoint]
  exact source.relink frame.valid (frame.width_fits endpoint) (frame.offset_agrees endpoint)

/-- A bounded signed field transports with the same signed value. -/
theorem I64Spec.replace_source {value : Int} {cursor next replacement : Cursor}
    (source : I64Spec cursor value next) (frame : cursor.Replacement next replacement) :
    I64Spec replacement value { replacement with position := next.position } := by
  have endpoint := source.1.position_eq
  rw [← frame.advance_eq endpoint]
  exact source.relink frame.valid (frame.width_fits endpoint) (frame.offset_agrees endpoint)

/-- The canonical count consumes exactly its minimal width. -/
theorem CompactSize64Spec.consumes {value : Nat} {cursor next : Cursor}
    (source : CompactSize64Spec cursor value next) : cursor.Consumes next (compactSizeWidth value) := by
  rcases source with ⟨width, canonical, consumed⟩
  simpa only [canonical.1] using consumed

/-- Transport the canonical count and its original endpoint. -/
theorem CompactSize64Spec.replace_source {value : Nat} {cursor next replacement : Cursor}
    (source : CompactSize64Spec cursor value next) (frame : cursor.Replacement next replacement) :
    CompactSize64Spec replacement value { replacement with position := next.position } := by
  have endpoint := source.consumes.position_eq
  rw [← frame.advance_eq endpoint]
  exact source.relink frame.valid (frame.width_fits endpoint) (frame.offset_agrees endpoint)

/-- An opaque span keeps its exact coordinates in the replacement view. -/
theorem BytesSpec.replace_source {count : Nat} {span : Span} {cursor next replacement : Cursor}
    (source : BytesSpec count cursor span next) (frame : cursor.Replacement next replacement) :
    BytesSpec count replacement span { replacement with position := next.position } :=
  ⟨⟨frame.valid, (frame.advance_eq source.1.position_eq).symm, frame.fits⟩,
    source.2.1.trans frame.start_eq.symm, source.2.2⟩

/-- An opaque length-prefixed field consumes its canonical count and payload. -/
theorem VarBytesSpec.advances {span : Span} {cursor next : Cursor}
    (source : VarBytesSpec cursor span next) : cursor.AdvancesAtLeast next 0 := by
  rcases source with ⟨count, middle, compact, payload⟩
  have consumed := compact.consumes.trans payload.1
  exact ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq,
    by simpa only [Nat.add_zero] using consumed.advances.position_le, consumed.2.2⟩

/-- Transport both the canonical length and the exact opaque payload coordinates. -/
theorem VarBytesSpec.replace_source {span : Span} {cursor next replacement : Cursor}
    (source : VarBytesSpec cursor span next) (frame : cursor.Replacement next replacement) :
    VarBytesSpec replacement span { replacement with position := next.position } := by
  rcases source with ⟨count, middle, compact, payload⟩
  rcases frame.split compact.consumes.advances payload.1.advances.position_le with ⟨countFrame, bodyFrame⟩
  exact ⟨count, _, compact.replace_source countFrame, payload.replace_source bodyFrame⟩

/-- Ordered source steps transport if their element relations do. -/
theorem Steps.replace_source {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum count : Nat} {cursor next replacement : Cursor} {values : List α}
    (steps : Steps elementSpec count cursor values next)
    (minimumBound : ElementMinimum minimum elementSpec)
    (localElement : ∀ {c n d value}, elementSpec c value n → c.Replacement n d →
      elementSpec d value { d with position := n.position })
    (frame : cursor.Replacement next replacement) :
    Steps elementSpec count replacement values { replacement with position := next.position } := by
  induction steps generalizing replacement with
  | nil cursor =>
      rw [← frame.start_eq]
      cases replacement
      exact .nil _
  | cons first rest ih =>
      have last := (steps_preserve_view minimumBound rest).2.2
      rcases frame.split (minimumBound first) last with ⟨headFrame, tailFrame⟩
      exact .cons (localElement first headFrame) (ih tailFrame)

/-- The whole counted field preserves its source view from count through elements. -/
theorem CountedSpec.advances {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List α}
    (source : CountedSpec elementSpec cursor values next)
    (minimumBound : ElementMinimum minimum elementSpec) : cursor.AdvancesAtLeast next 0 := by
  rcases source with ⟨count, middle, compact, length, steps⟩
  have consumed := compact.consumes
  rcases steps_preserve_view minimumBound steps with ⟨bytesEq, limitEq, ordered⟩
  have last := steps_endpoint_within minimumBound steps consumed.valid
  rw [consumed.limit_eq] at last
  exact ⟨consumed.1, bytesEq.trans consumed.bytes_eq, limitEq.trans consumed.limit_eq,
    by simpa only [Nat.add_zero] using Nat.le_trans consumed.advances.position_le ordered, last⟩

/-- Transport the canonical count and every ordered element without a budget premise. -/
theorem CountedSpec.replace_source {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next replacement : Cursor} {values : List α}
    (source : CountedSpec elementSpec cursor values next)
    (minimumBound : ElementMinimum minimum elementSpec)
    (localElement : ∀ {c n d value}, elementSpec c value n → c.Replacement n d →
      elementSpec d value { d with position := n.position })
    (frame : cursor.Replacement next replacement) :
    CountedSpec elementSpec replacement values { replacement with position := next.position } := by
  rcases source with ⟨count, middle, compact, length, steps⟩
  have last := (steps_preserve_view minimumBound steps).2.2
  rcases frame.split compact.consumes.advances last with ⟨countFrame, itemsFrame⟩
  exact ⟨count, _, compact.replace_source countFrame, length,
    steps.replace_source minimumBound localElement itemsFrame⟩

/-- Select the original ordered step, not just an arbitrary equal member. -/
theorem Steps.at_index {α : Type} {element : Cursor → α → Cursor → Prop}
    {minimum count index : Nat} {cursor next : Cursor} {values : List α} {value : α}
    (steps : Steps element count cursor values next) (bound : ElementMinimum minimum element)
    (indexed : values[index]? = some value) :
    ∃ first last, element first value last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ cursor.position ≤ first.position ∧ last.position ≤ next.position := by
  induction steps generalizing index with
  | nil => simp at indexed
  | @cons _ start after _ head rest step steps ih =>
      cases index with
      | zero =>
          have eq : head = value := by simpa using indexed
          subst head
          exact ⟨start, after, step, rfl, rfl, Nat.le_refl _, (steps_preserve_view bound steps).2.2⟩
      | succ index =>
          obtain ⟨first, last, source, bytes, limit, lower, upper⟩ :=
            ih (index := index) (by simpa using indexed)
          have advanced := bound step
          exact ⟨first, last, source, bytes.trans advanced.2.1, limit.trans advanced.2.2.1,
            Nat.le_trans advanced.position_le lower, upper⟩

/-- Bridge the original canonical count to the same-index source step. -/
theorem CountedSpec.at_index {α : Type} {element : Cursor → α → Cursor → Prop}
    {minimum index : Nat} {cursor next : Cursor} {values : List α} {value : α}
    (wire : CountedSpec element cursor values next) (bound : ElementMinimum minimum element)
    (indexed : values[index]? = some value) :
    ∃ first last, element first value last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ cursor.position ≤ first.position ∧ last.position ≤ next.position := by
  obtain ⟨_, _, count, _, steps⟩ := wire
  obtain ⟨first, last, source, bytes, limit, lower, upper⟩ := steps.at_index bound indexed
  have countAdvance := count.consumes.advances
  exact ⟨first, last, source, bytes.trans countAdvance.2.1, limit.trans countAdvance.2.2.1,
    Nat.le_trans countAdvance.position_le lower, upper⟩

/-- Select one independently framed member along with its coordinates within the counted field. -/
theorem CountedSpec.member_range {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List α} {value : α}
    (wire : CountedSpec elementSpec cursor values next) (minimumBound : ElementMinimum minimum elementSpec)
    (member : value ∈ values) :
    ∃ first last, elementSpec first value last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
      cursor.position ≤ first.position ∧ last.position ≤ next.position := by
  obtain ⟨_, _, count, _, steps⟩ := wire
  obtain ⟨first, last, entry, data, limit, start, stop⟩ := steps_member_range minimumBound steps value member
  exact ⟨first, last, entry, data.trans count.consumes.bytes_eq, limit.trans count.consumes.limit_eq,
    Nat.le_trans count.consumes.advances.position_le start, stop⟩

/-- A canonical counted field establishes the encoder's count domain. -/
theorem CountedSpec.length_bound {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {cursor next : Cursor} {values : List α} (wire : CountedSpec elementSpec cursor values next) :
    values.length ≤ maxCompactSize64 := by
  obtain ⟨count, _, countField, length, _⟩ := wire
  rw [length]
  exact CompactSize64Spec_value_range countField

/-- Extraction at any valid subrange of an agreeing replacement is unchanged. -/
theorem Cursor.Replacement.extract_eq {cursor next replacement : Cursor} {span : Span}
    (frame : cursor.Replacement next replacement) (valid : span.ValidFor cursor.bytes)
    (start : cursor.position ≤ span.start) (stop : span.stop ≤ next.position) :
    span.extract replacement.bytes = span.extract cursor.bytes :=
  ((Span.agrees_iff_extract_eq valid ⟨valid.1, Nat.le_trans stop (Nat.le_trans frame.fits frame.valid.2)⟩).mp
    (frame.agrees.subspan ⟨start, stop⟩)).symm

/-- Lift materialization locality through a counted sequence with preserved coordinates. -/
theorem CountedSpec.materialize_replace_source {α β : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next replacement : Cursor} {values : List α}
    (wire : CountedSpec elementSpec cursor values next) (minimumBound : ElementMinimum minimum elementSpec)
    (materialize : ByteArray → α → β)
    (locality : ∀ {c n d value}, elementSpec c value n → c.Replacement n d →
      materialize d.bytes value = materialize c.bytes value)
    (frame : cursor.Replacement next replacement) :
    values.map (materialize replacement.bytes) = values.map (materialize cursor.bytes) := by
  apply List.map_congr_left
  intro value member
  obtain ⟨first, last, entry, bytes, _, lower, upper⟩ := wire.member_range minimumBound member
  have available := Nat.le_trans upper frame.fits
  have startFits := Nat.le_trans (minimumBound entry).position_le available
  let repl := { replacement with position := first.position }
  have localFrame : first.Replacement last repl := by
    refine ⟨⟨startFits, frame.valid.2⟩, rfl, available, ?_⟩
    change (⟨first.position, last.position⟩ : Span).Agrees first.bytes replacement.bytes
    rw [bytes]
    exact frame.agrees.subspan ⟨lower, upper⟩
  simpa only [repl, bytes] using locality entry localFrame

theorem CountedSpec.count_advances {α : Type} {elementSpec : Cursor → α → Cursor → Prop}
    {minimum : Nat} {cursor next : Cursor} {values : List α}
    (wire : CountedSpec elementSpec cursor values next)
    (minBound : ElementMinimum minimum elementSpec) : cursor.position + 1 ≤ next.position := by
  obtain ⟨count, _, countWire, _, steps⟩ := wire
  have countEnd := countWire.consumes.position_eq
  have tail := (steps_preserve_view minBound steps).2.2
  have width := compactSizeWidth_positive count
  omega

end Zcash.Encoding.Fields
