import Zcash.Block.Framing.Exec
import Zcash.Header.Wire.RefinementProofs
import Zcash.Encoding.Fields.LocalityProofs

namespace Zcash.Block.Framing

open Zcash.Encoding.Fields
open Zcash.Header

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

variable {α ε : Type} {elementSpec : Cursor → α → Cursor → Prop}
variable {cursor next : Cursor} {view : View α} {minimum : Nat}

/-- An explicit-budget reader succeeds exactly for the source grammar with an
adequate count budget. Success is independent of its error representation. -/
theorem decodePrefixWithBudget_iff (budget : Nat)
    (readElement : Cursor → Except ε (α × Cursor))
    (readerIff : ∀ c tx n, readElement c = .ok (tx, n) ↔ elementSpec c tx n)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec) :
    decodePrefixWithBudget minimum budget readElement cursor = .ok (view, next) ↔
      WireSpec elementSpec cursor view next ∧ view.transactions.length ≤ budget := by
  constructor
  · intro decoded
    cases headerDecoded : Wire.decodePrefix cursor with
    | error error => simp [decodePrefixWithBudget, headerDecoded] at decoded
    | ok pair =>
        obtain ⟨header, afterHeader⟩ := pair
        cases countDecoded : readCompactSize64 afterHeader with
        | error error => simp [decodePrefixWithBudget, headerDecoded, countDecoded] at decoded
        | ok pair =>
            obtain ⟨count, afterCount⟩ := pair
            cases bodyDecoded : readCountedBody minimum budget count readElement elementError
                fieldError afterCount with
            | error error =>
                simp [decodePrefixWithBudget, headerDecoded, countDecoded, bodyDecoded] at decoded
            | ok pair =>
                obtain ⟨txs, last⟩ := pair
                have result :
                    (⟨cursor, ⟨cursor.position, last.position⟩, header,
                      ⟨afterHeader.position, afterCount.position⟩, txs⟩ : View α) = view ∧
                      last = next := by
                  simpa [decodePrefixWithBudget, headerDecoded, countDecoded, bodyDecoded] using decoded
                obtain ⟨rfl, rfl⟩ := result
                have headerSource := (Wire.decodePrefix_view_iff _ _ _).mp headerDecoded
                have countSource := (readCompactSize64_iff _ _ _).mp countDecoded
                obtain ⟨steps, budgeted⟩ := readCountedBody_sound minimum budget count
                  readElement elementError fieldError elementSpec readerIff bodyDecoded
                exact ⟨⟨rfl, rfl, rfl, afterHeader, headerSource,
                  ⟨count, afterCount, countSource, steps.length_eq, steps⟩,
                  by rw [steps.length_eq, countSource.consumes.position_eq]⟩,
                  by rwa [steps.length_eq]⟩
  · rintro ⟨⟨cursorEq, startEq, stopEq, afterHeader, headerSource,
      ⟨count, afterCount, countSource, lengthEq, steps⟩, countSpanEq⟩, budgeted⟩
    have headerDecoded := (Wire.decodePrefix_view_iff _ _ _).mpr headerSource
    have countDecoded := (readCompactSize64_iff _ _ _).mpr countSource
    have bodyDecoded := readCountedBody_complete minimum budget count readElement elementError
      fieldError elementSpec readerIff positive minimumBound countSource.consumes.nextValid steps
      (lengthEq ▸ budgeted)
    rw [lengthEq, ← countSource.consumes.position_eq] at countSpanEq
    rcases view with ⟨_, ⟨_, _⟩, _, _, _⟩
    simp_all [decodePrefixWithBudget]

/-- All source-described elements fit the default budget by their positive
serialized minimum and the enclosing byte bound. -/
theorem WireSpec.default_budget (source : WireSpec elementSpec cursor view next)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec) :
    view.transactions.length ≤ cursor.remaining / minimum := by
  obtain ⟨afterHeader, header, counted, _⟩ := source.2.2.2
  have remaining : afterHeader.remaining ≤ cursor.remaining := by
    have advance := header.advances
    have order := advance.position_le
    simp only [Cursor.remaining, advance.2.2.1]
    omega
  exact (Nat.le_div_iff_mul_le positive).2 (Nat.le_trans
    (countedSpec_minimum_le_remaining minimumBound counted) remaining)

/-- Default prefix parsing has no extra resource premise beyond positive element widths. -/
theorem decodePrefix_view_iff (readElement : Cursor → Except ε (α × Cursor))
    (readerIff : ∀ c tx n, readElement c = .ok (tx, n) ↔ elementSpec c tx n)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec) :
    decodePrefix minimum readElement cursor = .ok (view, next) ↔
      WireSpec elementSpec cursor view next := by
  rw [decodePrefix, decodePrefixWithBudget_iff _ readElement readerIff positive minimumBound]
  exact ⟨And.left, fun source => ⟨source, source.default_budget positive minimumBound⟩⟩

/-- The final cursor retains its source bytes and its enclosing limit. -/
theorem WireSpec.advances (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec) : cursor.AdvancesAtLeast next 141 := by
  obtain ⟨_, header, counted, _⟩ := source.2.2.2
  have first := header.advances
  have last := counted.advances minimumBound
  exact ⟨first.1, last.2.1.trans first.2.1, last.2.2.1.trans first.2.2.1,
    Nat.le_trans first.2.2.2.1 last.position_le, first.2.2.1 ▸ last.2.2.2.2⟩

theorem WireSpec.next_eq (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec) : view.next = next := by
  have advance := source.advances minimumBound
  have bytesEq := advance.2.1
  have limitEq := advance.2.2.1
  rw [View.next, source.1, source.2.2.1]
  cases cursor
  cases next
  simp_all

theorem WireSpec.span_valid (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec) : view.span.ValidFor cursor.bytes := by
  have advance := source.advances minimumBound
  exact ⟨source.2.1.symm ▸ source.2.2.1.symm ▸ advance.position_le,
    source.2.2.1.symm ▸ Nat.le_trans advance.2.2.2.2 advance.1.2⟩

/-- The original count field is a canonical CompactSize word for the exact
length of the ordered transaction list. -/
theorem WireSpec.count (source : WireSpec elementSpec cursor view next) :
    let first := { cursor with position := view.countSpan.start }
    let last := { cursor with position := view.countSpan.stop }
    CompactSize64Spec first view.transactions.length last := by
  obtain ⟨afterHeader, header, ⟨count, afterCount, countSource, length, _⟩, span⟩ := source.2.2.2
  have headerAdvance := header.advances
  have countAdvance := countSource.consumes
  have first : afterHeader = { cursor with position := view.countSpan.start } := by
    have hBytes := headerAdvance.2.1
    have hLimit := headerAdvance.2.2.1
    rw [span]
    cases cursor
    cases afterHeader
    simp_all
  have last : afterCount = { cursor with position := view.countSpan.stop } := by
    rw [countAdvance.2.1, first, Cursor.advance, span, length]
  simpa only [length, ← first, ← last] using countSource

private theorem exact_iff_prefix (budget : Nat)
    (readElement : Cursor → Except ε (α × Cursor)) :
    decodeExactWithBudget minimum budget readElement cursor = .ok view ↔
      ∃ next, decodePrefixWithBudget minimum budget readElement cursor = .ok (view, next) ∧
        next.position = cursor.limit := by
  cases parsed : decodePrefixWithBudget minimum budget readElement cursor with
  | error error => simp [decodeExactWithBudget, parsed]
  | ok pair =>
      obtain ⟨actual, last⟩ := pair
      by_cases endEq : last.position = cursor.limit
      · simp [decodeExactWithBudget, parsed, endEq, and_assoc]
      · simp [decodeExactWithBudget, parsed, endEq]

/-- Exact decoding adds equality with the supplied limit, retaining the
explicit count budget as its only additional premise. -/
theorem decodeExactWithBudget_view_iff (budget : Nat)
    (readElement : Cursor → Except ε (α × Cursor))
    (readerIff : ∀ c tx n, readElement c = .ok (tx, n) ↔ elementSpec c tx n)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec) :
    decodeExactWithBudget minimum budget readElement cursor = .ok view ↔
      WireSpec elementSpec cursor view { cursor with position := cursor.limit } ∧
        view.transactions.length ≤ budget := by
  rw [exact_iff_prefix]
  constructor
  · rintro ⟨last, parsed, endEq⟩
    obtain ⟨source, ok⟩ := (decodePrefixWithBudget_iff budget readElement readerIff
      positive minimumBound).1 parsed
    have same := source.advances minimumBound
    have bytesEq := same.2.1
    have limitEq := same.2.2.1
    have rebind : last = { cursor with position := cursor.limit } := by
      cases cursor
      cases last
      simp_all
    exact ⟨rebind ▸ source, ok⟩
  · rintro ⟨source, ok⟩
    exact ⟨_, (decodePrefixWithBudget_iff budget readElement readerIff positive minimumBound).2
      ⟨source, ok⟩, rfl⟩

theorem decodeExact_view_iff (readElement : Cursor → Except ε (α × Cursor))
    (readerIff : ∀ c tx n, readElement c = .ok (tx, n) ↔ elementSpec c tx n)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec) :
    decodeExact minimum readElement cursor = .ok view ↔
      WireSpec elementSpec cursor view { cursor with position := cursor.limit } := by
  rw [decodeExact, decodeExactWithBudget_view_iff _ readElement readerIff positive minimumBound]
  exact ⟨And.left, fun source => ⟨source, source.default_budget positive minimumBound⟩⟩

theorem decodeExact_rejects_trailing (readElement : Cursor → Except ε (α × Cursor))
    (parsed : decodePrefix minimum readElement cursor = .ok (view, next))
    (trailing : next.position < cursor.limit) :
    decodeExact minimum readElement cursor = .error (.malformed .trailingBytes) := by
  unfold decodePrefix at parsed
  simp [decodeExact, decodeExactWithBudget, parsed, Nat.ne_of_lt trailing, throw, throwThe, MonadExceptOf.throw]

private theorem steps_cover (span : α → Span) (spans : ElementSpan elementSpec span)
    (positive : 0 < minimum) (minimumBound : ElementMinimum minimum elementSpec)
    {count : Nat} {items : List α} (steps : Steps elementSpec count cursor items next) :
    Covers cursor.position (items.map span) next.position := by
  induction steps with
  | nil => exact Covers.nil _
  | @cons _ start after _ value _ h _ tail =>
      obtain ⟨first, last⟩ := spans h
      have advanced := (minimumBound h).2.2.2.1
      have increasing : (span value).start < (span value).stop := by rw [first, last]; omega
      rw [← first]
      exact Covers.cons increasing (last.symm ▸ tail)

/-- Header, canonical count, and transaction spans form a strictly positive,
ordered partition of the exact span consumed by the block. -/
theorem WireSpec.coverage (source : WireSpec elementSpec cursor view next)
    (span : α → Span) (spans : ElementSpan elementSpec span) (positive : 0 < minimum)
    (minimumBound : ElementMinimum minimum elementSpec) :
    Covers view.span.start (view.header.span :: view.countSpan :: view.transactions.map span)
      view.span.stop := by
  obtain ⟨afterHeader, header, ⟨count, afterCount, countSource, length, steps⟩, countSpan⟩ :=
    source.2.2.2
  have countEnd := countSource.consumes.position_eq
  rw [length, ← countEnd] at countSpan
  have headerWidth := header.advances.2.2.2.1
  have headerIncreasing : view.header.span.start < view.header.span.stop := by
    rw [header.start_eq, header.stop_eq]
    omega
  have countIncreasing : view.countSpan.start < view.countSpan.stop := by
    change view.countSpan.start < view.countSpan.stop
    rw [countSpan]
    change afterHeader.position < afterCount.position
    have positiveCount := compactSizeWidth_positive count
    omega
  rw [source.2.1, ← header.start_eq, source.2.2.1]
  apply Covers.cons headerIncreasing
  rw [header.stop_eq, ← show view.countSpan.start = afterHeader.position from congrArg Span.start countSpan]
  apply Covers.cons countIncreasing
  simpa only [countSpan] using steps_cover span spans positive minimumBound steps

private theorem steps_at (minimumBound : ElementMinimum minimum elementSpec)
    {count index : Nat} {values : List α} {value : α}
    (steps : Steps elementSpec count cursor values next) (atIndex : values[index]? = some value) :
    ∃ first last, elementSpec first value last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ cursor.position ≤ first.position ∧ last.position ≤ next.position := by
  induction steps generalizing index with
  | nil => simp at atIndex
  | @cons _ start after _ head rest step steps ih =>
      cases index with
      | zero =>
          have eq : head = value := by simpa using atIndex
          subst head
          exact ⟨start, after, step, rfl, rfl, Nat.le_refl _,
            (steps_preserve_view minimumBound steps).2.2⟩
      | succ index =>
          obtain ⟨first, last, element, bytesEq, limitEq, firstPos, lastPos⟩ :=
            ih (index := index) (by simpa using atIndex)
          have advanced := minimumBound step
          exact ⟨first, last, element, bytesEq.trans advanced.2.1, limitEq.trans advanced.2.2.1,
            Nat.le_trans advanced.position_le firstPos, lastPos⟩

/-- An in-range list lookup selects the original ordered element relation,
within the enclosing block and with exactly its backing array and limit. -/
theorem WireSpec.transaction_at (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec) (span : α → Span)
    (spans : ElementSpan elementSpec span) {index : Nat} {value : α}
    (atIndex : view.transactions[index]? = some value) :
    ∃ first last, elementSpec first value last ∧ first.bytes = cursor.bytes ∧
      first.limit = cursor.limit ∧ (span value).Within view.span := by
  obtain ⟨_, header, ⟨_, _, count, _, steps⟩, _⟩ := source.2.2.2
  obtain ⟨first, last, element, bytesEq, limitEq, firstPos, lastPos⟩ :=
    steps_at minimumBound steps atIndex
  have h := header.advances
  have c := count.consumes.advances
  obtain ⟨startEq, stopEq⟩ := spans element
  refine ⟨first, last, element, bytesEq.trans (c.2.1.trans h.2.1),
    limitEq.trans (c.2.2.1.trans h.2.2.1), ?_⟩
  exact ⟨source.2.1.symm ▸ startEq.symm ▸ Nat.le_trans h.position_le (Nat.le_trans c.position_le firstPos),
    source.2.2.1.symm ▸ stopEq.symm ▸ lastPos⟩

private theorem Covers.member_start {start stop : Nat} {spans : List Span} {span : Span}
    (cover : Covers start spans stop) (member : span ∈ spans) : start ≤ span.start := by
  induction cover with
  | nil => simp at member
  | cons increasing tail ih =>
      rcases List.mem_cons.mp member with rfl | inTail
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt increasing) (ih inTail)

/-- Different ordered indices have disjoint extents, even if their materialized
transactions are equal. -/
theorem Covers.separated {start stop i j : Nat} {spans : List Span} {left right : Span}
    (cover : Covers start spans stop) (order : i < j)
    (earlier : spans[i]? = some left) (later : spans[j]? = some right) : left.stop ≤ right.start := by
  induction cover generalizing i j with
  | nil => simp at earlier
  | @cons first rest _ increasing tail ih =>
      cases j with
      | zero => omega
      | succ j =>
          have rightInTail : rest[j]? = some right := by simpa using later
          cases i with
          | zero =>
              have equal : first = left := by simpa using earlier
              subst left
              exact tail.member_start (List.mem_of_getElem? rightInTail)
          | succ i =>
              exact ih (i := i) (j := j) (by omega) (by simpa using earlier) rightInTail

/-- Embed every transaction relation without changing the header, count span, or block endpoint. -/
theorem WireSpec.map_elements {other : Cursor → β → Cursor → Prop}
    (wire : WireSpec elementSpec cursor view next) (embed : α → β)
    (source : ∀ {c n item}, elementSpec c item n → other c (embed item) n) :
    WireSpec other cursor (view.mapElements embed) next := by
  obtain ⟨c, a, b, afterHeader, header, count, extent⟩ := wire
  refine ⟨c, a, b, afterHeader, header, count.map_elements embed source, ?_⟩
  simpa only [View.mapElements, List.length_map] using extent

/-- For an exact and uniquely framed payload, occurrence is just the original ordered lookup. -/
theorem occurs_iff_getElem? (spanOf : α → Span) {raw : ByteArray} {view : View α} {index : Nat} {span : Span}
    (wire : WireSpec elementSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩)
    (unique : ∀ other, WireSpec elementSpec ⟨raw, 0, raw.size⟩ other ⟨raw, raw.size, raw.size⟩ → view = other) :
    Occurs elementSpec spanOf raw index span ↔
      ∃ item, view.transactions[index]? = some item ∧ spanOf item = span := by
  constructor
  · rintro ⟨other, item, source, found, same⟩
    rw [← unique other source] at found
    exact ⟨item, found, same⟩
  · rintro ⟨item, found, same⟩
    exact ⟨view, item, wire, found, same⟩

/-- Different source indices have disjoint transactions, including byte-identical values. -/
theorem WireSpec.transactions_ordered (wire : WireSpec elementSpec cursor view next)
    (spanOf : α → Span) (spans : ElementSpan elementSpec spanOf) (positive : 0 < minimum)
    (minimumBound : ElementMinimum minimum elementSpec) {i j : Nat} {left right : α}
    (order : i < j) (earlier : view.transactions[i]? = some left) (later : view.transactions[j]? = some right) :
    (spanOf left).stop ≤ (spanOf right).start := by
  apply (wire.coverage spanOf spans positive minimumBound).separated (i := i + 2) (j := j + 2) (by omega)
  · change (view.transactions.map spanOf)[i]? = some (spanOf left)
    simp [List.getElem?_map, earlier]
  · change (view.transactions.map spanOf)[j]? = some (spanOf right)
    simp [List.getElem?_map, later]

end Zcash.Block.Framing
