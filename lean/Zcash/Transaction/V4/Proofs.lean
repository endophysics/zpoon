module
import all Zcash.Transaction.V4.Exec

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Pools.Sapling.WireV4.Proofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Transaction.V4.Exec

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Pools
open Zcash.Transaction.JoinSplitAuthorization
attribute [local simp] bind pure Except.bind Except.pure

private theorem bind_success {ε α β : Type} (action : Except ε α)
    (rest : α → Except ε β) (result : β) :
    (action >>= rest) = .ok result ↔ ∃ value, action = .ok value ∧ rest value = .ok result := by
  cases action <;> simp [bind, Except.bind]

private theorem mapError_success {ε δ α : Type} (action : Except ε α)
    (translate : ε → δ) (result : α) :
    action.mapError translate = .ok result ↔ action = .ok result := by
  cases action <;> simp [Except.mapError]

private theorem pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by
  simp [pure, Except.pure]

theorem selectsV4_iff (version : VersionWord.Word) (groupId : UInt32) :
    selectsV4 version groupId = true ↔ SelectsV4 version groupId := by
  simp [selectsV4, SelectsV4, and_assoc]

theorem SelectsV4.sourceEffective {version : VersionWord.Word} {groupId : UInt32}
    (selected : SelectsV4 version groupId) : VersionWord.SourceEffective version 4 := by
  rw [VersionWord.sourceEffective_iff, VersionWord.effectiveVersion]
  simp [selected.1, selected.2.1]

/-- The selected representation agrees with historical format identity, not contextual admission. -/
theorem selectsV4_historical_iff (version : VersionWord.Word) (groupId : UInt32) (expiry : Nat) :
    SelectsV4 version groupId ↔ Historical.Format.overwinteredV4.acceptsVersion
      (Int.ofNat version.raw) version.overwintered groupId.toNat expiry = true := by
  have groupEq : groupId.toNat = 0x892f2085 ↔ groupId = saplingV4GroupId := by
    change groupId.toNat = saplingV4GroupId.toNat ↔ _
    exact ⟨UInt32.toNat.inj, congrArg UInt32.toNat⟩
  simp [Historical.Format.acceptsVersion, SelectsV4, groupEq, and_assoc]
  omega

theorem ViewWireSpec.selected {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : SelectsV4 view.version view.groupId :=
  wire.2.2.2.choose_spec.2.1

theorem ViewWireSpec.envelope_binding {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    ∃ afterEnvelope, Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
      SelectsV4 view.version view.groupId := by
  obtain ⟨_, _, _, afterEnvelope, envelope, selected, _⟩ := wire
  exact ⟨afterEnvelope, envelope, selected⟩

theorem readBinding_iff (present : Bool) (cursor : Cursor) (signature : Option Span) (next : Cursor) :
    readBinding present cursor = .ok (signature, next) ↔ BindingWireSpec present cursor signature next := by
  cases present with
  | false => cases signature <;> simp [readBinding, BindingWireSpec, eq_comm]
  | true =>
    cases parsed : readBytes 64 cursor with
    | error error =>
      cases signature <;> simp [readBinding, BindingWireSpec, ← readBytes_iff, parsed]
    | ok result =>
      obtain ⟨sig, after⟩ := result
      cases signature <;> simp [readBinding, BindingWireSpec, ← readBytes_iff, parsed]

theorem readTails_iff (present : Bool) (joins : List α) (cursor : Cursor)
    (authorization : Option AuthorizationView) (signature : Option Span) (next : Cursor) :
    readTails present joins cursor = .ok (authorization, signature, next) ↔
      ∃ after, AuthorizationOptionWireSpec cursor joins authorization after ∧
        BindingWireSpec present after signature next := by
  constructor
  · intro decoded
    simp only [readTails, bind_success, Prod.exists, pure_success, Prod.mk.injEq] at decoded
    obtain ⟨_, after, auth, _, _, binding, rfl, rfl, rfl⟩ := decoded
    exact ⟨after, (readAuthorizationOption_iff _ _ _ _).mp auth, (readBinding_iff _ _ _ _).mp binding⟩
  · rintro ⟨after, auth, binding⟩
    simp [readTails, (readAuthorizationOption_iff _ _ _ _).mpr auth, (readBinding_iff _ _ _ _).mpr binding]

theorem BindingWireSpec.present_iff {present : Bool} {cursor next : Cursor} {signature : Option Span}
    (wire : BindingWireSpec present cursor signature next) : signature.isSome = present := by
  cases present <;> cases signature <;> simp [BindingWireSpec] at wire ⊢

theorem BindingWireSpec.position_eq {present : Bool} {cursor next : Cursor} {signature : Option Span}
    (wire : BindingWireSpec present cursor signature next) :
    next.position = cursor.position + (if present then 64 else 0) := by
  cases present <;> cases signature <;> simp [BindingWireSpec] at wire ⊢
  · exact congrArg Cursor.position wire
  · exact wire.1.position_eq

theorem BindingWireSpec.advances {present : Bool} {cursor next : Cursor} {signature : Option Span}
    (valid : cursor.Valid) (wire : BindingWireSpec present cursor signature next) :
    cursor.AdvancesAtLeast next (if present then 64 else 0) := by
  cases present <;> cases signature <;> simp [BindingWireSpec] at wire ⊢
  · subst next
    exact ⟨valid, rfl, rfl, by simp, valid.1⟩
  · exact wire.1.advances

theorem BindingWireSpec.replace_source {present : Bool} {cursor next replacement : Cursor}
    {signature : Option Span} (wire : BindingWireSpec present cursor signature next)
    (frame : cursor.Replacement next replacement) :
    BindingWireSpec present replacement signature { replacement with position := next.position } := by
  cases present <;> cases signature <;> simp [BindingWireSpec] at wire ⊢
  · subst next
    rw [← frame.start_eq]
  · exact wire.replace_source frame

theorem BindingWireSpec.materialize_replace_source {present : Bool} {cursor next replacement : Cursor}
    {signature : Option Span} (wire : BindingWireSpec present cursor signature next)
    (frame : cursor.Replacement next replacement) :
    signature.map (·.extract replacement.bytes) = signature.map (·.extract cursor.bytes) := by
  cases present <;> cases signature <;> simp [BindingWireSpec] at wire ⊢
  exact frame.extract_eq (bytesSpec_span_valid wire)
    (wire.2.1.symm ▸ Nat.le_refl _) (wire.2.2.symm ▸ Nat.le_refl _)

theorem BindingWireSpec.materialize_wellFormed {present : Bool} {cursor next : Cursor}
    {signature : Option Span} (wire : BindingWireSpec present cursor signature next) :
    BindingWellFormed present (signature.map (·.extract cursor.bytes)) := by
  cases present <;> cases signature <;> simp [BindingWireSpec, BindingWellFormed] at wire ⊢
  rw [Span.extract_size (bytesSpec_span_valid wire), bytesSpec_length wire]

theorem BindingWireSpec.append_reconstruct {present : Bool} {cursor next : Cursor}
    {signature : Option Span} (wire : BindingWireSpec present cursor signature next) :
    appendBinding ByteArray.empty (signature.map (·.extract cursor.bytes)) =
      cursor.bytes.extract cursor.position next.position := by
  cases present <;> cases signature <;> simp [BindingWireSpec, appendBinding, appendBytes] at wire ⊢
  · rw [wire]; simp
  · exact bytesSpec_extract wire

theorem appendBinding_prefix (out : ByteArray) (signature : Option ByteArray) :
    appendBinding out signature = out ++ appendBinding ByteArray.empty signature := by
  cases signature <;> simp [appendBinding, appendBytes]

theorem appendBinding_spec_with_suffix (out suffix : ByteArray) (present : Bool)
    (signature : Option ByteArray) (valid : BindingWellFormed present signature) :
    let written := appendBinding out signature
    let bytes := written ++ suffix
    ∃ span, BindingWireSpec present ⟨bytes, out.size, bytes.size⟩ span ⟨bytes, written.size, bytes.size⟩ ∧
      span.map (·.extract bytes) = signature := by
  cases present <;> cases signature <;> simp [BindingWellFormed] at valid
  · exact ⟨none, rfl, rfl⟩
  · rename_i sig
    refine ⟨some ⟨out.size, (appendBytes out sig).size⟩, ?_, ?_⟩
    · simpa only [BindingWireSpec, appendBinding, ByteArray.size_append, valid] using
        appendBytes_spec_with_suffix out sig suffix
    · change some ((appendBytes out sig ++ suffix).extract out.size (appendBytes out sig).size) = some sig
      apply congrArg some
      rw [appendBytes, ByteArray.fastAppend_eq, ByteArray.size_append, ByteArray.append_assoc]
      have split := ByteArray.extract_append_size_add (a := out) (b := sig ++ suffix) (i := 0) (j := sig.size)
      calc
        _ = (sig ++ suffix).extract 0 sig.size := by simpa only [Nat.add_zero] using split
        _ = sig := ByteArray.extract_append_eq_left rfl

private theorem bindingFlag {α β : Type} (spends : List α) (outputs : List β) :
    (!spends.isEmpty || !outputs.isEmpty) = decide (spends.length + outputs.length ≠ 0) := by
  cases spends <;> cases outputs <;> simp <;> omega

theorem ViewWireSpec.authorization_iff_nonempty {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.authorization.isSome ↔ view.joinSplits ≠ [] := by
  obtain ⟨_, _, _, _, _, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, authorization, _⟩ := body
  exact authorization.present_iff_nonempty

theorem ViewWireSpec.binding_iff_nonempty {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) :
    view.bindingSig.isSome ↔ 0 < view.spends.length + view.saplingOutputs.length := by
  obtain ⟨_, _, _, _, _, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, binding⟩ := body
  change (view.bindingSig.isSome = true) ↔ _
  rw [binding.present_iff]
  simp only [decide_eq_true_eq, Nat.pos_iff_ne_zero]

/-- Correspondence for the ordered body, before attaching the actual envelope witness. -/
theorem readBody_iff (budget : Budget) (origin : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (cursor : Cursor) (view : View) (next : Cursor) :
    readBody budget origin version groupId cursor = .ok (view, next) ↔
      view.cursor = origin ∧ view.span = ⟨origin.position, next.position⟩ ∧
      view.version = version ∧ view.groupId = groupId ∧ BodyWireSpec cursor view next ∧ budget.Allows view := by
  simp only [readBody, bind_success, Prod.exists, pure_success, Prod.mk.injEq]
  constructor
  · rintro ⟨inputs, ai, di, outputs, ao, dout, lock, al, dl, expiry, ae, de,
      balance, ab, db, spends, asp, ds, saplingOutputs, aso, dso, joins, aj, dj,
      auth, binding, n, dTails, rfl, rfl⟩
    have i := readCounted_sound 41 budget.inputs Transparent.Wire.readInput _
      Transparent.Wire.readInput_iff cursor inputs ai di
    have o := readCounted_sound 9 budget.outputs Transparent.Wire.readOutput _
      Transparent.Wire.readOutput_iff ai outputs ao dout
    have s := readCounted_sound 384 budget.spends Sapling.WireV4.Spend.read _
      Sapling.WireV4.Spend.read_iff ab spends asp ds
    have so := readCounted_sound 948 budget.saplingOutputs Sapling.WireV4.Output.read _
      Sapling.WireV4.Output.read_iff asp saplingOutputs aso dso
    have j := readCounted_sound 1698 budget.joinSplits Sprout.Groth16Wire.read _
      Sprout.Groth16Wire.read_iff aso joins aj dj
    obtain ⟨aa, a, b⟩ := (readTails_iff _ _ _ _ _ _).mp dTails
    exact ⟨rfl, rfl, rfl, rfl, ⟨ai, ao, al, ae, ab, asp, aso, aj, aa, i.1, o.1,
      (Words.readUInt32_iff _ _ _).mp dl, rfl, (Words.readUInt32_iff _ _ _).mp de, rfl,
      (readI64_iff _ _ _).mp db, s.1, so.1, j.1, a, bindingFlag spends saplingOutputs ▸ b⟩,
      i.2, o.2, s.2, so.2, j.2⟩
  · rintro ⟨originEq, spanEq, versionEq, groupEq, body, bi, bo, bs, bso, bj⟩
    obtain ⟨ai, ao, al, ae, ab, asp, aso, aj, aa, i, o, l, es, e, bas, b, s, so, j, a, binding⟩ := body
    refine ⟨view.inputs, ai, ?_, view.outputs, ao, ?_, view.lockTime, al, (Words.readUInt32_iff _ _ _).mpr l,
      view.expiryHeight, ae, (Words.readUInt32_iff _ _ _).mpr e, view.saplingBalance, ab,
      (readI64_iff _ _ _).mpr b, view.spends, asp, ?_, view.saplingOutputs, aso, ?_,
      view.joinSplits, aj, ?_, view.authorization, view.bindingSig, next, ?_, ?_, rfl⟩
    · exact (readCounted_iff 41 _ _ _ Transparent.Wire.readInput_iff (by decide)
        Transparent.Wire.inputWireMinimum _ _ _ bi).mpr i
    · exact (readCounted_iff 9 _ _ _ Transparent.Wire.readOutput_iff (by decide)
        Transparent.Wire.outputWireMinimum _ _ _ bo).mpr o
    · exact (readCounted_iff 384 _ _ _ Sapling.WireV4.Spend.read_iff (by decide)
        Sapling.WireV4.Spend.elementMinimum _ _ _ bs).mpr s
    · exact (readCounted_iff 948 _ _ _ Sapling.WireV4.Output.read_iff (by decide)
        Sapling.WireV4.Output.elementMinimum _ _ _ bso).mpr so
    · exact (readCounted_iff 1698 _ _ _ Sprout.Groth16Wire.read_iff (by decide)
        Sprout.Groth16Wire.elementMinimum _ _ _ bj).mpr j
    · exact (readTails_iff _ _ _ _ _ _).mpr ⟨aa, a, (bindingFlag _ _).symm ▸ binding⟩
    · cases view
      simp_all

/-- The selected reader is equivalent to the full grammar only at the actual
successor of the original envelope, under the explicit traversal budget. -/
theorem decodeSelected_iff (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) (view : View) (next : Cursor)
    (envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩ afterEnvelope) :
    decodeSelected budget cursor version groupId afterEnvelope = .ok (view, next) ↔
      ViewWireSpec cursor view next ∧ budget.Allows view := by
  constructor
  · intro decoded
    cases chosen : selectsV4 version groupId with
    | false => simp [decodeSelected, chosen] at decoded
    | true =>
      have bodyRead := (mapError_success _ _ _).mp (by simpa only [decodeSelected, chosen, ite_true] using decoded)
      obtain ⟨originEq, spanEq, rfl, rfl, wire, allowed⟩ := (readBody_iff _ _ _ _ _ _ _).mp bodyRead
      exact ⟨⟨originEq, congrArg Span.start spanEq, congrArg Span.stop spanEq,
        afterEnvelope, envelope, (selectsV4_iff _ _).mp chosen, wire⟩, allowed⟩
  · rintro ⟨⟨originEq, startEq, stopEq, after, actual, selected, body⟩, allowed⟩
    have eq := Except.ok.inj (((Envelope.read_iff _ _ _).mpr actual).symm.trans
      ((Envelope.read_iff _ _ _).mpr envelope))
    obtain ⟨ev, rfl⟩ := Prod.mk.inj eq
    have ve : view.version = version := congrArg (fun x : Envelope.View => x.value.version) ev
    have ge : view.groupId = groupId := Option.some.inj (congrArg (fun x : Envelope.View => x.value.groupId) ev)
    have selected' : selectsV4 version groupId = true := (selectsV4_iff _ _).mpr (ve ▸ ge ▸ selected)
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
    simp [decodePrefixWithBudget, (Envelope.read_iff _ _ _).mpr envelope, body,
      bind, Except.bind, Except.mapError]

private theorem seq {a b c : Cursor} {m n : Nat}
    (ab : a.AdvancesAtLeast b m) (bc : b.AdvancesAtLeast c n) : a.AdvancesAtLeast c (m + n) := by
  refine ⟨ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, ?_, ab.2.2.1 ▸ bc.2.2.2.2⟩
  have middle := ab.2.2.2.1
  have final := bc.2.2.2.1
  omega

private theorem atLeastOne {α : Type} {element : Cursor → α → Cursor → Prop} {minimum : Nat}
    {a b : Cursor} {values : List α} (wire : CountedSpec element a values b)
    (minimumBound : ElementMinimum minimum element) : a.AdvancesAtLeast b 1 := by
  obtain ⟨valid, bytes, limit, _, endpoint⟩ := wire.advances minimumBound
  exact ⟨valid, bytes, limit, wire.count_advances minimumBound, endpoint⟩

private theorem u32Consumes {a b : Cursor} {u : UInt32} (wire : Words.UInt32WireSpec a u b) :
    a.Consumes b 4 := by
  obtain ⟨_, word, _⟩ := wire
  exact word.1

theorem BodyWireSpec.advances {cursor next : Cursor} {view : View}
    (body : BodyWireSpec cursor view next) : cursor.AdvancesAtLeast next 21 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, i, o, l, _, e, _, b, s, so, j, a, binding⟩ := body
  have through := seq (seq (seq (seq (seq (seq (seq (atLeastOne i Transparent.Wire.inputWireMinimum)
    (atLeastOne o Transparent.Wire.outputWireMinimum)) (u32Consumes l).advances) (u32Consumes e).advances)
    b.1.advances) (atLeastOne s Sapling.WireV4.Spend.elementMinimum))
    (atLeastOne so Sapling.WireV4.Output.elementMinimum)) (atLeastOne j Sprout.Groth16Wire.elementMinimum)
  have auth := authorizationOption_advances (through.nextValid through.1) a
  have tail := binding.advances (auth.nextValid auth.1)
  have total := seq (seq through auth) tail
  refine ⟨total.1, total.2.1, total.2.2.1, ?_, total.2.2.2.2⟩
  have endpoint := total.2.2.2.1
  omega

/-- Five canonical counts and the fixed scalars consume at least 29 bytes. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 29 := by
  obtain ⟨_, _, _, afterEnvelope, envelope, selected, body⟩ := wire
  have header : cursor.AdvancesAtLeast afterEnvelope 8 := by simpa [selected.1] using envelope.advances
  exact seq header body.advances

theorem elementMinimum : ElementMinimum 29 ViewWireSpec := fun wire => wire.advances

theorem ViewWireSpec.next_eq {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : view.next = next := by
  have data := wire.advances.2.1
  have limit := wire.advances.2.2.1
  unfold View.next
  rw [wire.1, wire.2.2.1]
  cases cursor
  cases next
  simp_all

private theorem counted_fits {α : Type} {element : Cursor → α → Cursor → Prop} {minimum width : Nat}
    {a b c : Cursor} {values : List α} (before : a.AdvancesAtLeast b width)
    (wire : CountedSpec element b values c) (minimumBound : ElementMinimum minimum element)
    (positive : 0 < minimum) : values.length ≤ a.remaining / minimum :=
  (Nat.le_div_iff_mul_le positive).mpr
    (Nat.le_trans (countedSpec_minimum_le_remaining minimumBound wire) before.remaining_le)

/-- Preallocation-independent byte-derived bounds suffice for every source derivation. -/
theorem ViewWireSpec.defaultBudgetAdequate {cursor next : Cursor} {view : View}
    (wire : ViewWireSpec cursor view next) : (Budget.forCursor cursor).Allows view := by
  obtain ⟨_, _, _, _, envelope, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, _, i, o, l, _, e, _, b, s, so, j, _, _⟩ := body
  have ei := seq envelope.advances (i.advances Transparent.Wire.inputWireMinimum)
  have beforeSpends := seq (seq (seq (seq ei (o.advances Transparent.Wire.outputWireMinimum))
    (u32Consumes l).advances) (u32Consumes e).advances) b.1.advances
  have beforeOutputs := seq beforeSpends (s.advances Sapling.WireV4.Spend.elementMinimum)
  have beforeJoins := seq beforeOutputs (so.advances Sapling.WireV4.Output.elementMinimum)
  exact ⟨counted_fits envelope.advances i Transparent.Wire.inputWireMinimum (by decide),
    counted_fits ei o Transparent.Wire.outputWireMinimum (by decide),
    counted_fits beforeSpends s Sapling.WireV4.Spend.elementMinimum (by decide),
    counted_fits beforeOutputs so Sapling.WireV4.Output.elementMinimum (by decide),
    counted_fits beforeJoins j Sprout.Groth16Wire.elementMinimum (by decide)⟩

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
    · have eq : actual = view := by simpa [endpoint, pure, Except.pure] using exactResult
      subst actual
      have source := (decodePrefixWithBudget_iff _ _ _ _).mp parsed
      have data := source.1.advances.2.1
      have limit := source.1.advances.2.2.1
      have final : next = { cursor with position := cursor.limit } := by cases cursor; cases next; simp_all
      exact final ▸ source
    · simp [endpoint, throw, throwThe, MonadExceptOf.throw] at exactResult
  · intro source
    have read := (decodePrefixWithBudget_iff _ _ _ _).mpr source
    simp [decodeExactWithBudget, read, bind, pure, Except.bind, Except.pure]

theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  rw [decodeExact, decodeExactWithBudget_iff]
  exact ⟨And.left, fun wire => ⟨wire, wire.defaultBudgetAdequate⟩⟩

theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsed : decodePrefix cursor = .ok (view, next)) (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) := by
  unfold decodePrefix at parsed
  simp [decodeExact, decodeExactWithBudget, parsed, trailing, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

end Zcash.Transaction.V4
