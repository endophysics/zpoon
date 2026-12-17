module

public import Zcash.Transaction.Supported.Proofs
public import Zcash.Transaction.V3.LocalityProofs
public import Zcash.Transaction.V4.LocalityProofs
public import Zcash.Transaction.V5.LocalityProofs
public import Zcash.Transaction.V6.LocalityProofs

@[expose] public section

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields

variable {cursor next replacement : Cursor} {view : View}

/-- Transport the selected source grammar without changing any coordinates or
materialized field. -/
theorem ViewWireSpec.replace_source (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.withCursor replacement)
      { replacement with position := next.position } := by
  cases view with
  | legacy body =>
    exact (show Legacy.ViewWireSpec cursor body next from source).replace_source frame
  | v3 body =>
    exact (show V3.ViewWireSpec cursor body next from source).replace_source frame
  | v4 body =>
    exact (show V4.ViewWireSpec cursor body next from source).replace_source frame
  | v5 body =>
    exact (show V5.ViewWireSpec cursor body next from source).replace_source frame
  | v6 body =>
    exact (show V6.ViewWireSpec cursor body next from source).replace_source frame

theorem ViewWireSpec.materialize_replace_source (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    (view.withCursor replacement).materialize = view.materialize := by
  cases view with
  | legacy body =>
    exact congrArg Value.legacy
      ((show Legacy.ViewWireSpec cursor body next from source).materialize_replace_source frame)
  | v3 body =>
    exact congrArg Value.v3
      ((show V3.ViewWireSpec cursor body next from source).materialize_replace_source frame)
  | v4 body =>
    exact congrArg Value.v4
      ((show V4.ViewWireSpec cursor body next from source).materialize_replace_source frame)
  | v5 body =>
    exact congrArg Value.v5
      ((show V5.ViewWireSpec cursor body next from source).materialize_replace_source frame)
  | v6 body =>
    exact congrArg Value.v6
      ((show V6.ViewWireSpec cursor body next from source).materialize_replace_source frame)

theorem decodePrefix_locality (decoded : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.withCursor replacement,
      { replacement with position := next.position }) ∧
      (view.withCursor replacement).materialize = view.materialize := by
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  exact ⟨(decodePrefix_view_iff _ _ _).2 (source.replace_source frame),
    source.materialize_replace_source frame⟩

theorem ViewWireSpec.restrict_replacement (source : ViewWireSpec cursor view next)
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    ViewWireSpec exactCursor (view.withCursor exactCursor)
      { exactCursor with position := exactCursor.limit } ∧
      (view.withCursor exactCursor).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have restricted : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ source.advances.position_le, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  exact ⟨source.replace_source restricted, source.materialize_replace_source restricted⟩

theorem ViewWireSpec.restrict_exact (source : ViewWireSpec cursor view next) :
    let exactCursor := { cursor with limit := next.position }
    ViewWireSpec exactCursor (view.withCursor exactCursor)
      { exactCursor with position := exactCursor.limit } :=
  (source.restrict_replacement (replacement := cursor)
    ⟨source.advances.1, rfl, source.advances.2.2.2.2, fun _ _ _ => rfl⟩).1

theorem decodeExact_restrict_to_prefix (decoded : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (view.withCursor exactCursor) ∧
      (view.withCursor exactCursor).materialize = view.materialize := by
  have ⟨wire, materialized⟩ :=
    ((decodePrefix_view_iff _ _ _).1 decoded).restrict_replacement frame
  exact ⟨(decodeExact_view_iff _ _).2 wire, materialized⟩

theorem decodePrefix_locality_with_trailing (decoded : decodePrefix cursor = .ok (view, next))
    (frame : cursor.Replacement next replacement) (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (view.withCursor replacement,
      { replacement with position := next.position }) ∧
      (view.withCursor replacement).materialize = view.materialize ∧
      decodeExact replacement = .error .trailingBytes := by
  obtain ⟨samePrefix, equal⟩ := decodePrefix_locality decoded frame
  exact ⟨samePrefix, equal, decodeExact_rejects_trailing samePrefix trailing⟩

end Zcash.Transaction.Supported
