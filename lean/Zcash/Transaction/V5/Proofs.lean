module

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Orchard.WireV5.ReaderProofs
public import Zcash.Pools.Sapling.WireV5.ExtentProofs
public import Zcash.Pools.Sapling.WireV5.RefinementProofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Transaction.V5.Exec

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

attribute [local simp] bind pure Except.bind Except.pure

private theorem bind_success {ε α β : Type} (action : Except ε α)
    (rest : α → Except ε β) (result : β) :
    (action >>= rest) = .ok result ↔ ∃ value, action = .ok value ∧ rest value = .ok result := by
  cases action <;> simp

private theorem mapError_success {ε δ α : Type} (action : Except ε α)
    (translate : ε → δ) (result : α) :
    action.mapError translate = .ok result ↔ action = .ok result := by
  cases action <;> simp [Except.mapError]

private theorem pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by
  simp

theorem selectsV5_iff (version : VersionWord.Word) (groupId : UInt32) :
    selectsV5 version groupId = true ↔ SelectsV5 version groupId := by
  simp [selectsV5, SelectsV5, and_assoc]

/-- Selection is exactly the original flagged header and group pair in ZIP 225. -/
theorem selects_original_iff (version : VersionWord.Word) (groupId : UInt32) :
    SelectsV5 version groupId ↔ version.original = 0x80000005 ∧ groupId = nu5GroupId := by
  constructor
  · rintro ⟨flag, raw, group⟩
    refine ⟨UInt32.toNat.inj ?_, group⟩
    have lower : 2147483648 ≤ version.original.toNat :=
      of_decide_eq_true flag
    have upper := version.original.toNat_lt_size
    change version.original.toNat < 4294967296 at upper
    change version.original.toNat % 2147483648 = 5 at raw
    change version.original.toNat = 2147483653
    omega
  · rintro ⟨header, group⟩
    exact ⟨by simp [VersionWord.Word.overwintered, VersionWord.overwinterFlag, header],
      by simp [VersionWord.Word.raw, VersionWord.overwinterFlag, header], group⟩

theorem SelectsV5.sourceEffective {version : VersionWord.Word} {groupId : UInt32}
    (selected : SelectsV5 version groupId) : VersionWord.SourceEffective version 5 := by
  rw [VersionWord.sourceEffective_iff, VersionWord.effectiveVersion]
  simp [selected.1, selected.2.1]

theorem ViewWireSpec.cursor_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.cursor = cursor := wire.1

theorem ViewWireSpec.start_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.span.start = cursor.position := wire.2.1

theorem ViewWireSpec.stop_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.span.stop = next.position := wire.2.2.1

theorem ViewWireSpec.selected {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : SelectsV5 view.version view.groupId :=
  wire.2.2.2.choose_spec.2.1

theorem ViewWireSpec.envelope_binding {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterEnvelope, Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
      SelectsV5 view.version view.groupId := by
  obtain ⟨_, _, _, afterEnvelope, envelope, selected, _⟩ := wire
  exact ⟨afterEnvelope, envelope, selected⟩

/-- The neutral front retains the actual flagged envelope independently of
which modern body selection consumes it. -/
theorem FrontWireSpec.envelope_binding {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    ∃ afterEnvelope, Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope := by
  obtain ⟨afterEnvelope, envelope, _⟩ := wire.2.2.2
  exact ⟨afterEnvelope, envelope⟩

theorem FrontWireSpec.cursor_eq {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : view.cursor = cursor := wire.1

theorem FrontWireSpec.start_eq {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : view.span.start = cursor.position := wire.2.1

theorem FrontWireSpec.stop_eq {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : view.span.stop = next.position := wire.2.2.1

theorem FrontWireSpec.body_source {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) :
    ∃ afterEnvelope, Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
      BodyWireSpec afterEnvelope view next := wire.2.2.2

/-- Traversal is exactly the source body at this cursor under the declared budget. -/
theorem readBody_iff (budget : Budget) (origin : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (cursor : Cursor) (view : View) (next : Cursor) :
    readBody budget origin version groupId cursor = .ok (view, next) ↔
      view.cursor = origin ∧ view.span = ⟨origin.position, next.position⟩ ∧
      view.version = version ∧ view.groupId = groupId ∧ BodyWireSpec cursor view next ∧ budget.Allows view := by
  simp only [readBody, bind_success, Prod.exists, pure_success, Prod.mk.injEq]
  constructor
  · rintro ⟨branch, ab, db, lock, al, dl, expiry, ae, de, inputs, ai, di, outputs, ao, dout,
      sapling, sa, ds, orchard, _, dj, rfl, rfl⟩
    obtain ⟨i, bi⟩ := readCounted_sound 41 budget.inputs Transparent.Wire.readInput _
      Transparent.Wire.readInput_iff ae inputs ai di
    obtain ⟨o, bo⟩ := readCounted_sound 9 budget.outputs Transparent.Wire.readOutput _
      Transparent.Wire.readOutput_iff ai outputs ao dout
    obtain ⟨s, bs, bso⟩ := (Sapling.WireV5.read_iff _ _ _ _ _).mp ds
    obtain ⟨j, bj, bp⟩ := (Orchard.WireV5.read_iff _ _ _ _ _).mp dj
    exact ⟨rfl, rfl, rfl, rfl, ⟨ab, al, ae, ai, ao, sa, (readUInt32_iff _ _ _).mp db,
      (readUInt32_iff _ _ _).mp dl, (readUInt32_iff _ _ _).mp de, i, o, s, j⟩,
      bi, bo, bs, bso, bj, bp⟩
  · rintro ⟨originEq, spanEq, versionEq, groupEq, body, bi, bo, bs, bso, bj, bp⟩
    obtain ⟨ab, al, ae, ai, ao, sa, branch, lock, expiry, i, o, s, j⟩ := body
    refine ⟨view.branchId, ab, (readUInt32_iff _ _ _).mpr branch,
      view.lockTime, al, (readUInt32_iff _ _ _).mpr lock,
      view.expiryHeight, ae, (readUInt32_iff _ _ _).mpr expiry,
      view.inputs, ai, ?_, view.outputs, ao, ?_,
      view.sapling, sa, (Sapling.WireV5.read_iff _ _ _ _ _).mpr ⟨s, bs, bso⟩,
      view.orchard, next, (Orchard.WireV5.read_iff _ _ _ _ _).mpr ⟨j, bj, bp⟩, ?_, rfl⟩
    · exact (readCounted_iff 41 _ _ _ Transparent.Wire.readInput_iff (by decide)
        Transparent.Wire.inputWireMinimum _ _ _ bi).mpr i
    · exact (readCounted_iff 9 _ _ _ Transparent.Wire.readOutput_iff (by decide)
        Transparent.Wire.outputWireMinimum _ _ _ bo).mpr o
    · cases view
      simp_all

/-- A selected traversal is tied to these original discriminators and their actual endpoint. -/
theorem decodeSelected_iff (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) (view : View) (next : Cursor)
    (envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩ afterEnvelope) :
    decodeSelected budget cursor version groupId afterEnvelope = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ budget.Allows view := by
  constructor
  · intro decoded
    cases chosen : selectsV5 version groupId with
    | false => simp [decodeSelected, chosen] at decoded
    | true =>
      have bodyRead := (mapError_success _ _ _).mp (by simpa only [decodeSelected, chosen, ite_true] using decoded)
      obtain ⟨originEq, spanEq, rfl, rfl, wire, allowed⟩ := (readBody_iff _ _ _ _ _ _ _).mp bodyRead
      exact ⟨⟨originEq, congrArg Span.start spanEq, congrArg Span.stop spanEq,
        afterEnvelope, envelope, (selectsV5_iff _ _).mp chosen, wire⟩, allowed⟩
  · rintro ⟨⟨originEq, startEq, stopEq, after, actual, selected, body⟩, allowed⟩
    have eq := Except.ok.inj (((Envelope.read_iff _ _ _).mpr actual).symm.trans
      ((Envelope.read_iff _ _ _).mpr envelope))
    obtain ⟨ev, rfl⟩ := Prod.mk.inj eq
    have ve : view.version = version := congrArg (fun x : Envelope.View => x.value.version) ev
    have ge : view.groupId = groupId := Option.some.inj (congrArg (fun x : Envelope.View => x.value.groupId) ev)
    have selected' : selectsV5 version groupId = true := (selectsV5_iff _ _).mpr (ve ▸ ge ▸ selected)
    have span : view.span = ⟨cursor.position, next.position⟩ := by
      change (⟨view.span.start, view.span.stop⟩ : Span) = _
      rw [startEq, stopEq]
    have read := (readBody_iff _ _ _ _ _ _ _).mpr ⟨originEq, span, ve, ge, body, allowed⟩
    simp [decodeSelected, selected', read, Except.mapError]

theorem decodePrefixWithBudget_iff (budget : Budget) (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefixWithBudget budget cursor = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ budget.Allows view := by
  constructor
  · intro decoded
    simp only [decodePrefixWithBudget, bind_success, Prod.exists, mapError_success] at decoded
    obtain ⟨envelope, after, read, selected⟩ := decoded
    have wire := (Envelope.read_iff _ _ _).mp read
    rcases envelope with ⟨⟨start, stop⟩, version, group⟩
    obtain ⟨rfl, rfl, wordEnd, word, groupWire⟩ := wire
    cases group with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at selected
    | some groupId => exact (decodeSelected_iff _ _ _ _ _ _ _ ⟨rfl, rfl, wordEnd, word, groupWire⟩).mp selected
  · rintro ⟨wire, allowed⟩
    obtain ⟨after, envelope, _⟩ := wire.envelope_binding
    have body := (decodeSelected_iff _ _ _ _ _ _ _ envelope).mpr ⟨wire, allowed⟩
    simp [decodePrefixWithBudget, (Envelope.read_iff _ _ _).mpr envelope, body, Except.mapError]

private theorem seq {a b c : Cursor} {m n : Nat}
    (ab : a.AdvancesAtLeast b m) (bc : b.AdvancesAtLeast c n) : a.AdvancesAtLeast c (m + n) := by
  refine ⟨ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, ?_, ab.2.2.1 ▸ bc.2.2.2.2⟩
  have middle := ab.2.2.2.1
  have final := bc.2.2.2.1
  omega

private theorem countAdvance {α : Type} {element : Cursor → α → Cursor → Prop} {minimum : Nat}
    {a b : Cursor} {values : List α} (wire : CountedSpec element a values b)
    (bound : ElementMinimum minimum element) : a.AdvancesAtLeast b 1 :=
  ⟨(wire.advances bound).1, (wire.advances bound).2.1, (wire.advances bound).2.2.1,
    wire.count_advances bound, (wire.advances bound).2.2.2.2⟩

theorem wordConsumes {a b : Cursor} {value : UInt32} (wire : UInt32WireSpec a value b) :
    a.Consumes b 4 := by
  obtain ⟨_, word, _⟩ := wire
  exact word.1

theorem BodyWireSpec.advances {cursor next : Cursor} {view : View}
    (body : BodyWireSpec cursor view next) : cursor.AdvancesAtLeast next 17 := by
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  exact seq (seq (seq (seq (seq (seq (wordConsumes branch).advances (wordConsumes lock).advances)
    (wordConsumes expiry).advances) (countAdvance inputs Transparent.Wire.inputWireMinimum))
    (countAdvance outputs Transparent.Wire.outputWireMinimum)) sapling.advances) orchard.advances

/-- Five four-byte words and five canonical counts give the minimum V5 wire size of 25. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 25 := by
  obtain ⟨_, _, _, afterEnvelope, envelope, selected, body⟩ := wire
  have head : cursor.AdvancesAtLeast afterEnvelope 8 := by simpa [selected.1] using envelope.advances
  exact seq head body.advances

theorem elementMinimum : ElementMinimum 25 ViewWireSpec := fun wire => wire.advances

/-- The version-neutral front still has the physical V5 minimum: a flagged
envelope, three words, and the five counted regions. -/
theorem FrontWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : cursor.AdvancesAtLeast next 25 := by
  obtain ⟨_, _, _, afterEnvelope, envelope, body⟩ := wire
  have flagged : view.version.overwintered = true := by
    have form := envelope.wellFormed
    simpa only [Envelope.Value.WellFormed, Option.isSome_some] using form.symm
  have head : cursor.AdvancesAtLeast afterEnvelope 8 := by
    simpa [flagged] using envelope.advances
  exact seq head body.advances

theorem FrontWireSpec.next_eq {cursor next : Cursor} {view : View}
    (wire : FrontWireSpec cursor view next) : view.next = next := by
  have data := wire.advances.2.1
  have limit := wire.advances.2.2.1
  unfold View.next
  rw [wire.cursor_eq, wire.stop_eq]
  cases cursor
  cases next
  simp_all

theorem ViewWireSpec.next_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.next = next := by
  have data := wire.advances.2.1
  have limit := wire.advances.2.2.1
  unfold View.next
  rw [wire.cursor_eq, wire.stop_eq]
  cases cursor
  cases next
  simp_all

/-- Every independently described source fits the reader's byte-derived default budgets. -/
theorem ViewWireSpec.defaultBudgetAdequate {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : (Budget.forCursor cursor).Allows view := by
  obtain ⟨_, _, _, _, envelope, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have e := seq (seq (seq envelope.advances (wordConsumes branch).advances)
    (wordConsumes lock).advances) (wordConsumes expiry).advances
  have i := seq e (inputs.advances Transparent.Wire.inputWireMinimum)
  have o := seq i (outputs.advances Transparent.Wire.outputWireMinimum)
  have s := seq o sapling.advances
  obtain ⟨bs, bso⟩ := sapling.counts_fit
  obtain ⟨bj, bp⟩ := orchard.counts_fit
  exact ⟨Nat.le_trans (countedSpec_le_remaining_div (by decide) Transparent.Wire.inputWireMinimum inputs)
      (Nat.div_le_div_right e.remaining_le),
    Nat.le_trans (countedSpec_le_remaining_div (by decide) Transparent.Wire.outputWireMinimum outputs)
      (Nat.div_le_div_right i.remaining_le),
    Nat.le_trans bs (Nat.div_le_div_right o.remaining_le), Nat.le_trans bso (Nat.div_le_div_right o.remaining_le),
    Nat.le_trans bj (Nat.div_le_div_right s.remaining_le), Nat.le_trans bp s.remaining_le⟩

theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  rw [decodePrefix, decodePrefixWithBudget_iff]
  exact ⟨And.left, fun wire => ⟨wire, wire.defaultBudgetAdequate⟩⟩

theorem decodeExactWithBudget_iff (budget : Budget) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧ budget.Allows view := by
  constructor
  · intro decoded
    simp only [decodeExactWithBudget, bind_success, Prod.exists] at decoded
    obtain ⟨actual, next, parsed, exactResult⟩ := decoded
    by_cases endpoint : next.position = cursor.limit
    · have eq : actual = view := by simpa [endpoint] using exactResult
      subst actual
      have source := (decodePrefixWithBudget_iff _ _ _ _).mp parsed
      have data := source.1.advances.2.1
      have limit := source.1.advances.2.2.1
      have final : next = { cursor with position := cursor.limit } := by cases cursor; cases next; simp_all
      exact final ▸ source
    · simp [endpoint, throw, throwThe, MonadExceptOf.throw] at exactResult
  · intro source
    have read := (decodePrefixWithBudget_iff _ _ _ _).mpr source
    simp [decodeExactWithBudget, read]

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  rw [decodeExact, decodeExactWithBudget_iff]
  exact ⟨And.left, fun wire => ⟨wire, wire.defaultBudgetAdequate⟩⟩

theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsed : decodePrefix cursor = .ok (view, next)) (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) := by
  unfold decodePrefix at parsed
  simp [decodeExact, decodeExactWithBudget, parsed, trailing, throw, throwThe, MonadExceptOf.throw]

/-- Raw fields and the consumed endpoint are unique for a bounded original cursor. -/
theorem ViewWireSpec.unique {cursor a b : Cursor} {left right : View}
    (first : ViewWireSpec cursor left a) (second : ViewWireSpec cursor right b) : left = right ∧ a = b :=
  Prod.mk.inj (Except.ok.inj (((decodePrefix_view_iff _ _ _).mpr first).symm.trans
    ((decodePrefix_view_iff _ _ _).mpr second)))

end Zcash.Transaction.V5
