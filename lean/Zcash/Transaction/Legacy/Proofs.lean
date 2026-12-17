module

public import Zcash.Transaction.Legacy.Exec
public import Zcash.Transaction.EffectiveV2.LocalityProofs
public import Zcash.Transaction.V1.LocalityProofs

@[expose] public section

namespace Zcash.Transaction.Legacy

open Zcash.Encoding.Fields

attribute [local simp] bind pure Except.bind Except.pure

private theorem wrapV1_ok {result : Except V1.Error (V1.View × Cursor)} {view : View} {next : Cursor} :
    wrapV1 result = .ok (view, next) ↔ ∃ body, result = .ok (body, next) ∧ view = .v1 body := by
  cases result with
  | error => simp [wrapV1]
  | ok pair =>
      obtain ⟨body, endpoint⟩ := pair
      simp only [wrapV1, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩

private theorem wrapEffectiveV2_ok {result : Except EffectiveV2.Error (EffectiveV2.View × Cursor)}
    {view : View} {next : Cursor} :
    wrapEffectiveV2 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .effectiveV2 body := by
  cases result with
  | error e => cases e <;> simp [wrapEffectiveV2]
  | ok pair =>
      obtain ⟨body, endpoint⟩ := pair
      simp only [wrapEffectiveV2, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩

private theorem onV1 {cursor after : Cursor} {word : VersionWord.Word}
    (readWord : VersionWord.read cursor = .ok (word, after)) (select : V1.selectsV1 word = true) :
    decodePrefix cursor = wrapV1 (V1.decodePrefix cursor) := by
  simp [decodePrefix, readWord, select, V1.decodePrefix,
    V1.decodeSelected_eq_decodePrefixWithBudget _ _ _ _ readWord select]

private theorem onEffectiveV2 {cursor after : Cursor} {word : VersionWord.Word}
    (readWord : VersionWord.read cursor = .ok (word, after)) (select : V1.selectsV1 word = false) :
    decodePrefix cursor = wrapEffectiveV2 (EffectiveV2.decodePrefix cursor) := by
  simp [decodePrefix, readWord, select, EffectiveV2.decodePrefix,
    EffectiveV2.decodePrefixWithBudget, EffectiveV2.liftFieldError,
    bind, Except.bind]

/-- Prefix execution refines the child grammar selected by the original word. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    cases readWord : VersionWord.read cursor with
    | error error => simp [decodePrefix, readWord] at decoded
    | ok pair =>
      obtain ⟨word, after⟩ := pair
      cases select : V1.selectsV1 word with
      | true =>
        rw [onV1 readWord select, wrapV1_ok] at decoded
        obtain ⟨body, observed, rfl⟩ := decoded
        exact (V1.decodePrefix_view_iff _ _ _).1 observed
      | false =>
        rw [onEffectiveV2 readWord select, wrapEffectiveV2_ok] at decoded
        obtain ⟨body, observed, rfl⟩ := decoded
        exact (EffectiveV2.decodePrefix_view_iff _ _ _).1 observed
  · intro source
    cases view with
    | v1 body =>
      have wire : V1.ViewWireSpec cursor body next := source
      obtain ⟨after, _, _, word, selection, _, _, _⟩ := wire.2.2.2
      have readWord := (VersionWord.read_iff _ _ _).2 word
      rw [onV1 readWord ((V1.selectsV1_iff _).2 selection), wrapV1_ok]
      exact ⟨body, (V1.decodePrefix_view_iff _ _ _).2 wire, rfl⟩
    | effectiveV2 body =>
      have wire : EffectiveV2.ViewWireSpec cursor body next := source
      obtain ⟨after, _, _, _, _, word, selection, _, _, _, _, _⟩ := wire.2.2.2
      have noV1 : V1.selectsV1 body.version = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have one := ((V1.selectsV1_iff _).1 yes).2
        have two := selection.2
        omega
      have readWord := (VersionWord.read_iff _ _ _).2 word
      rw [onEffectiveV2 readWord noV1, wrapEffectiveV2_ok]
      exact ⟨body, (EffectiveV2.decodePrefix_view_iff _ _ _).2 wire, rfl⟩

variable {cursor next replacement : Cursor} {view : View}

theorem ViewWireSpec.cursor_eq (source : ViewWireSpec cursor view next) : view.cursor = cursor := by
  cases view with
  | v1 body => exact (show V1.ViewWireSpec cursor body next from source).1
  | effectiveV2 body => exact (show EffectiveV2.ViewWireSpec cursor body next from source).1

theorem ViewWireSpec.start_eq (source : ViewWireSpec cursor view next) : view.span.start = cursor.position := by
  cases view with
  | v1 body => exact (show V1.ViewWireSpec cursor body next from source).2.1
  | effectiveV2 body => exact (show EffectiveV2.ViewWireSpec cursor body next from source).2.1

theorem ViewWireSpec.stop_eq (source : ViewWireSpec cursor view next) : view.span.stop = next.position := by
  cases view with
  | v1 body => exact (show V1.ViewWireSpec cursor body next from source).2.2.1
  | effectiveV2 body => exact (show EffectiveV2.ViewWireSpec cursor body next from source).2.2.1

theorem ViewWireSpec.next_eq (source : ViewWireSpec cursor view next) : view.next = next := by
  cases view with
  | v1 body => exact (show V1.ViewWireSpec cursor body next from source).next_eq
  | effectiveV2 body => exact (show EffectiveV2.ViewWireSpec cursor body next from source).next_eq

/-- Both children preserve cursor ownership and advance by the common ten-byte minimum. -/
theorem ViewWireSpec.advances (source : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 10 := by
  cases view with
  | v1 body => exact V1.elementMinimum (show V1.ViewWireSpec cursor body next from source)
  | effectiveV2 body =>
      have ⟨valid, bytes, limit, minimum, stop⟩ :=
        EffectiveV2.elementMinimum (show EffectiveV2.ViewWireSpec cursor body next from source)
      exact ⟨valid, bytes, limit, by omega, stop⟩

theorem elementMinimum : ElementMinimum 10 ViewWireSpec := fun source => source.advances

/-- The version in either child view denotes the same four original bytes and
its own independent selection predicate. -/
theorem ViewWireSpec.version_binding (source : ViewWireSpec cursor view next) :
    ∃ afterWord, VersionWord.WireSpec cursor view.version afterWord ∧
      match view with
      | .v1 body => V1.SelectsV1 body.version
      | .effectiveV2 body => EffectiveV2.SelectsEffectiveV2 body.version := by
  cases view with
  | v1 body =>
      obtain ⟨after, _, _, word, selection, _, _, _⟩ := (show V1.ViewWireSpec cursor body next from source).2.2.2
      exact ⟨after, word, selection⟩
  | effectiveV2 body =>
      obtain ⟨after, _, _, _, _, word, selection, _, _, _, _, _⟩ :=
        (show EffectiveV2.ViewWireSpec cursor body next from source).2.2.2
      exact ⟨after, word, selection⟩

/-- Exact decoding consumes the caller's entire bounded view. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    unfold decodeExact at decoded
    cases parsed : decodePrefix cursor with
    | error error => simp [parsed] at decoded
    | ok pair =>
      obtain ⟨child, next⟩ := pair
      by_cases last : next.position = cursor.limit
      · have eq : child = view := by simpa [parsed, last] using decoded
        subst child
        have source := (decodePrefix_view_iff _ _ _).1 parsed
        have atLimit : next = { cursor with position := cursor.limit } := by
          rw [← source.next_eq]
          simp only [View.next, source.cursor_eq, source.stop_eq, last]
        simpa only [atLimit] using source
      · simp [parsed, last, throw, throwThe, MonadExceptOf.throw] at decoded
  · intro wire
    have parsed := (decodePrefix_view_iff _ _ _).2 wire
    simp [decodeExact, parsed]

theorem ViewWireSpec.replace_source (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.withCursor replacement) { replacement with position := next.position } := by
  cases view with
  | v1 body => exact (show V1.ViewWireSpec cursor body next from source).replace_source frame
  | effectiveV2 body => exact (show EffectiveV2.ViewWireSpec cursor body next from source).replace_source frame

theorem ViewWireSpec.materialize_replace_source (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    (view.withCursor replacement).materialize = view.materialize := by
  cases view with
  | v1 body =>
      exact congrArg Value.v1 ((show V1.ViewWireSpec cursor body next from source).materialize_replace_source frame)
  | effectiveV2 body =>
      exact congrArg Value.effectiveV2
        ((show EffectiveV2.ViewWireSpec cursor body next from source).materialize_replace_source frame)

theorem decodePrefix_locality (decoded : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.withCursor replacement,
      { replacement with position := next.position }) ∧
      (view.withCursor replacement).materialize = view.materialize := by
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  exact ⟨(decodePrefix_view_iff _ _ _).2 (source.replace_source frame), source.materialize_replace_source frame⟩

/-- Cut an agreeing replacement to the exact grammar endpoint. -/
theorem ViewWireSpec.restrict_replacement (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    ViewWireSpec exactCursor (view.withCursor exactCursor) { exactCursor with position := exactCursor.limit } ∧
      (view.withCursor exactCursor).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have restricted : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ source.advances.position_le, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  exact ⟨source.replace_source restricted, source.materialize_replace_source restricted⟩

/-- The original prefix view can be used as an exact transaction without
including any bytes of its successor in the new cursor limit. -/
theorem ViewWireSpec.restrict_exact (source : ViewWireSpec cursor view next) :
    let exactCursor := { cursor with limit := next.position }
    ViewWireSpec exactCursor (view.withCursor exactCursor) { exactCursor with position := exactCursor.limit } :=
  (source.restrict_replacement (replacement := cursor)
    ⟨source.advances.1, rfl, source.advances.2.2.2.2, fun _ _ _ => rfl⟩).1

theorem decodeExact_restrict_to_prefix (decoded : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (view.withCursor exactCursor) ∧
      (view.withCursor exactCursor).materialize = view.materialize := by
  have ⟨wire, materialized⟩ := ((decodePrefix_view_iff _ _ _).1 decoded).restrict_replacement frame
  exact ⟨(decodeExact_view_iff _ _).2 wire, materialized⟩

theorem decodeExact_rejects_trailing (decoded : decodePrefix cursor = .ok (view, next))
    (trailing : next.position < cursor.limit) : decodeExact cursor = .error (.malformed .trailingBytes) := by
  simp [decodeExact, decoded, Nat.ne_of_lt trailing, throw, throwThe, MonadExceptOf.throw]

end Zcash.Transaction.Legacy
