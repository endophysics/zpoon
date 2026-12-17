module

public import Lean.Elab.Tactic.Omega
public import Zcash.Pools.Orchard.WireV5.ReaderProofs
public import Zcash.Pools.Sapling.WireV5.ExtentProofs
public import Zcash.Pools.Sapling.WireV5.RefinementProofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Transaction.V6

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

theorem selectsV6_iff (version : VersionWord.Word) (groupId : UInt32) :
    selectsV6 version groupId = true ↔ SelectsV6 version groupId := by
  simp [selectsV6, SelectsV6, and_assoc]

/-- Selection is precisely the original ZIP 229 flagged word/group pair. -/
theorem selects_original_iff (version : VersionWord.Word) (groupId : UInt32) :
    SelectsV6 version groupId ↔ version.original = 0x80000006 ∧ groupId = nu6GroupId := by
  constructor
  · rintro ⟨flag, raw, group⟩
    refine ⟨UInt32.toNat.inj ?_, group⟩
    have lower : 2147483648 ≤ version.original.toNat := of_decide_eq_true flag
    have upper := version.original.toNat_lt_size
    change version.original.toNat < 4294967296 at upper
    change version.original.toNat % 2147483648 = 6 at raw
    change version.original.toNat = 2147483654
    omega
  · rintro ⟨header, group⟩
    exact ⟨by simp [VersionWord.Word.overwintered, VersionWord.overwinterFlag, header],
      by simp [VersionWord.Word.raw, VersionWord.overwinterFlag, header], group⟩

theorem SelectsV6.sourceEffective {version : VersionWord.Word} {groupId : UInt32}
    (selected : SelectsV6 version groupId) : VersionWord.SourceEffective version 6 := by
  rw [VersionWord.sourceEffective_iff, VersionWord.effectiveVersion]
  simp [selected.1, selected.2.1]

theorem ViewWireSpec.cursor_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.cursor = cursor := wire.1

theorem ViewWireSpec.start_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.span.start = cursor.position := wire.2.1

theorem ViewWireSpec.stop_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.stop = next.position := wire.2.2.choose_spec.2.2.2

theorem ViewWireSpec.selected {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : SelectsV6 view.version view.groupId :=
  wire.2.2.choose_spec.2.1

/-- Retain the common front source, including its original envelope. -/
theorem ViewWireSpec.front_source {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ middle, V5.FrontWireSpec cursor view.common middle :=
  ⟨wire.2.2.choose, wire.2.2.choose_spec.1⟩

/-- Retain both distinct source components in their physical order. -/
theorem ViewWireSpec.pool_source {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ middle, V5.FrontWireSpec cursor view.common middle ∧
      Orchard.WireV5.ViewWireSpec middle view.ironwood next :=
  ⟨wire.2.2.choose, wire.2.2.choose_spec.1, wire.2.2.choose_spec.2.2.1⟩

/-- The Ironwood region begins exactly after the source-bound common front. -/
theorem ViewWireSpec.ironwood_source {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ middle, Orchard.WireV5.ViewWireSpec middle view.ironwood next :=
  ⟨wire.2.2.choose, wire.2.2.choose_spec.2.2.1⟩

/-- The physical front is tied to the V6 discriminators, before Ironwood is read. -/
theorem ViewWireSpec.envelope_binding {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterEnvelope, Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
      SelectsV6 view.version view.groupId := by
  obtain ⟨middle, front, selected, _, _⟩ := wire.2.2
  exact ⟨front.envelope_binding.choose, front.envelope_binding.choose_spec, selected⟩

/-- V6 body traversal preserves the physical V5 front and then consumes one
independent Ironwood component. -/
theorem readBody_iff (budget : Budget) (origin : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (cursor : Cursor) (view : View) (next : Cursor) :
    readBody budget origin version groupId cursor = .ok (view, next) ↔
      ∃ middle, view.common.cursor = origin ∧
        view.common.span = ⟨origin.position, middle.position⟩ ∧
        view.common.version = version ∧ view.common.groupId = groupId ∧ view.stop = next.position ∧
        V5.BodyWireSpec cursor view.common middle ∧
        Orchard.WireV5.ViewWireSpec middle view.ironwood next ∧ budget.Allows view := by
  constructor
  · intro decoded
    simp only [readBody, bind_success, Prod.exists, pure_success, Prod.mk.injEq] at decoded
    obtain ⟨common, afterOrchard, commonRead, ironwood, actualNext, ironwoodRead, viewEq, nextEq⟩ :=
      decoded
    subst view
    subst actualNext
    obtain ⟨co, cs, cv, cg, body, commonAllowed⟩ :=
      (V5.readBody_iff _ _ _ _ _ _ _).mp commonRead
    obtain ⟨ironwoodWire, actions, proofBytes⟩ :=
      (Orchard.WireV5.read_iff _ _ _ _ _).mp ironwoodRead
    exact ⟨afterOrchard, co, cs, cv, cg, rfl, body, ironwoodWire,
      ⟨commonAllowed, actions, proofBytes⟩⟩
  · rintro ⟨middle, commonOrigin, commonSpan, versionEq, groupEq, stopEq, body, ironwoodWire,
      commonAllowed, actions, proofBytes⟩
    have commonRead : V5.readBody budget.common origin version groupId cursor =
        .ok (view.common, middle) :=
      (V5.readBody_iff _ _ _ _ _ _ _).mpr ⟨commonOrigin, commonSpan, versionEq, groupEq,
        body, commonAllowed⟩
    have readIronwood : Orchard.WireV5.read budget.ironwoodActions budget.ironwoodProofBytes middle =
        .ok (view.ironwood, next) :=
      (Orchard.WireV5.read_iff _ _ _ _ _).mpr ⟨ironwoodWire, actions, proofBytes⟩
    simp [readBody, commonRead, readIronwood]
    cases view
    simp_all

/-- Selected parsing is equivalent to the sequential original-source relation. -/
theorem decodeSelected_iff (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) (view : View) (next : Cursor)
    (envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩ afterEnvelope) :
    decodeSelected budget cursor version groupId afterEnvelope = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ budget.Allows view := by
  constructor
  · intro decoded
    cases chosen : selectsV6 version groupId with
    | false => simp [decodeSelected, chosen] at decoded
    | true =>
      have bodyRead := (mapError_success _ _ _).mp
        (by simpa only [decodeSelected, chosen, ite_true] using decoded)
      obtain ⟨middle, co, cs, cv, cg, stop, body, ironwood, allowed⟩ :=
        (readBody_iff _ _ _ _ _ _ _).mp bodyRead
      have front : V5.FrontWireSpec cursor view.common middle := by
        refine ⟨co, congrArg Span.start cs, congrArg Span.stop cs, afterEnvelope, ?_, body⟩
        simpa only [cv, cg] using envelope
      have selected : SelectsV6 view.version view.groupId := by
        change SelectsV6 view.common.version view.common.groupId
        rw [cv, cg]
        exact (selectsV6_iff version groupId).mp chosen
      exact ⟨⟨co, congrArg Span.start cs, middle, front, selected, ironwood, stop⟩, allowed⟩
  · rintro ⟨wire, allowed⟩
    obtain ⟨middle, front, selected, ironwood, stop⟩ := wire.2.2
    obtain ⟨actualAfter, actualEnvelope, body⟩ := front.body_source
    have same := Except.ok.inj (((Envelope.read_iff _ _ _).mpr actualEnvelope).symm.trans
      ((Envelope.read_iff _ _ _).mpr envelope))
    obtain ⟨sameView, sameAfter⟩ := Prod.mk.inj same
    have versionEq : view.common.version = version := congrArg (fun x : Envelope.View => x.value.version) sameView
    have groupEq : view.common.groupId = groupId :=
      Option.some.inj (congrArg (fun x : Envelope.View => x.value.groupId) sameView)
    have selected' : selectsV6 version groupId = true :=
      (selectsV6_iff _ _).mpr (versionEq ▸ groupEq ▸ selected)
    have commonSpan : view.common.span = ⟨cursor.position, middle.position⟩ := by
      change (⟨view.common.span.start, view.common.span.stop⟩ : Span) = _
      rw [front.start_eq, front.stop_eq]
    have parsed := (readBody_iff _ _ _ _ _ _ _).mpr
      ⟨middle, front.cursor_eq, commonSpan, versionEq, groupEq, stop, body, ironwood,
        allowed.1, allowed.2.1, allowed.2.2⟩
    subst actualAfter
    simp [decodeSelected, selected', parsed, Except.mapError]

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
    | some groupId => exact
      (decodeSelected_iff _ _ _ _ _ _ _ ⟨rfl, rfl, wordEnd, word, groupWire⟩).mp selected
  · rintro ⟨wire, allowed⟩
    obtain ⟨after, envelope, _⟩ := wire.envelope_binding
    have body := (decodeSelected_iff _ _ _ _ _ _ _ envelope).mpr ⟨wire, allowed⟩
    simp [decodePrefixWithBudget, (Envelope.read_iff _ _ _).mpr envelope, body, Except.mapError]

/-- Enlarging every independent operational cap preserves a successful prefix
result without changing its source view or endpoint. -/
theorem decodePrefixWithBudget_mono {small large : Budget} {cursor next : Cursor} {view : View}
    (decoded : decodePrefixWithBudget small cursor = .ok (view, next))
    (inputs : small.inputs ≤ large.inputs) (outputs : small.outputs ≤ large.outputs)
    (spends : small.spends ≤ large.spends) (saplingOutputs : small.saplingOutputs ≤ large.saplingOutputs)
    (actions : small.actions ≤ large.actions)
    (orchardProofBytes : small.orchardProofBytes ≤ large.orchardProofBytes)
    (ironwoodActions : small.ironwoodActions ≤ large.ironwoodActions)
    (ironwoodProofBytes : small.ironwoodProofBytes ≤ large.ironwoodProofBytes) :
    decodePrefixWithBudget large cursor = .ok (view, next) := by
  obtain ⟨wire, allowed⟩ := (decodePrefixWithBudget_iff _ _ _ _).mp decoded
  exact (decodePrefixWithBudget_iff _ _ _ _).mpr ⟨wire,
    allowed.mono inputs outputs spends saplingOutputs actions orchardProofBytes
      ironwoodActions ironwoodProofBytes⟩

private theorem seq {a b c : Cursor} {m n : Nat}
    (ab : a.AdvancesAtLeast b m) (bc : b.AdvancesAtLeast c n) : a.AdvancesAtLeast c (m + n) := by
  refine ⟨ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, ?_, ab.2.2.1 ▸ bc.2.2.2.2⟩
  have middle := ab.2.2.2.1
  have final := bc.2.2.2.1
  omega

/-- Five common words, six canonical counts, and no empty-pool tail give the
mandatory 26-byte V6 minimum. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 26 := by
  obtain ⟨middle, front, _, ironwood, _⟩ := wire.2.2
  exact seq front.advances ironwood.advances

theorem elementMinimum : ElementMinimum 26 ViewWireSpec := fun wire => wire.advances

theorem ViewWireSpec.next_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.next = next := by
  have data := wire.advances.2.1
  have limit := wire.advances.2.2.1
  unfold View.next
  rw [wire.cursor_eq, wire.stop_eq]
  cases cursor
  cases next
  simp_all

/-- Default limits derive from the selected physical interval and keep the two
Orchard-protocol components independent. -/
theorem ViewWireSpec.defaultBudgetAdequate {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : (Budget.forCursor cursor).Allows view := by
  obtain ⟨middle, front, _, ironwood, _⟩ := wire.2.2
  obtain ⟨afterEnvelope, envelope, body⟩ := front.body_source
  obtain ⟨_, _, _, _, _, _, branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have e := seq (seq (seq envelope.advances (V5.wordConsumes branch).advances)
    (V5.wordConsumes lock).advances) (V5.wordConsumes expiry).advances
  have i := seq e (inputs.advances Transparent.Wire.inputWireMinimum)
  have o := seq i (outputs.advances Transparent.Wire.outputWireMinimum)
  have s := seq o sapling.advances
  obtain ⟨bs, bso⟩ := sapling.counts_fit
  obtain ⟨bj, bp⟩ := orchard.counts_fit
  obtain ⟨ij, ip⟩ := ironwood.counts_fit
  exact ⟨⟨Nat.le_trans (countedSpec_le_remaining_div (by decide) Transparent.Wire.inputWireMinimum inputs)
      (Nat.div_le_div_right e.remaining_le),
    Nat.le_trans (countedSpec_le_remaining_div (by decide) Transparent.Wire.outputWireMinimum outputs)
      (Nat.div_le_div_right i.remaining_le),
    Nat.le_trans bs (Nat.div_le_div_right o.remaining_le), Nat.le_trans bso (Nat.div_le_div_right o.remaining_le),
    Nat.le_trans bj (Nat.div_le_div_right s.remaining_le), Nat.le_trans bp s.remaining_le⟩,
    Nat.le_trans ij (Nat.div_le_div_right front.advances.remaining_le),
    Nat.le_trans ip front.advances.remaining_le⟩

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

theorem ViewWireSpec.unique {cursor a b : Cursor} {left right : View}
    (first : ViewWireSpec cursor left a) (second : ViewWireSpec cursor right b) : left = right ∧ a = b :=
  Prod.mk.inj (Except.ok.inj (((decodePrefix_view_iff _ _ _).mpr first).symm.trans
    ((decodePrefix_view_iff _ _ _).mpr second)))

theorem ViewWireSpec.materialize_unique {cursor a b : Cursor} {left right : View}
    (first : ViewWireSpec cursor left a) (second : ViewWireSpec cursor right b) :
    left.materialize = right.materialize := by
  obtain ⟨same, _⟩ := first.unique second
  cases same
  rfl

end Zcash.Transaction.V6
