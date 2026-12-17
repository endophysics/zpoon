module

public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Pools.Sprout.Wire.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.LocalityProofs
public import Zcash.Transaction.V3.Proofs

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- Transport every V3 source field and opaque range to an agreeing replacement
cursor while retaining all source coordinates. -/
private theorem ViewWireSpec.transport {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, versionSpec, groupSpec, selectedSpec,
    inputSpec, outputSpec, lockTimeSpec, expiryStartSpec, expirySpec, joinSplitsSpec,
    authorizationSpec⟩
  obtain ⟨lockRaw, lockLE, lockEq⟩ := lockTimeSpec.raw_eq_toNat
  obtain ⟨expiryRaw, expiryLE, expiryEq⟩ := expirySpec.raw_eq_toNat
  obtain ⟨groupRaw, groupLE, groupEq⟩ := groupSpec.raw_eq_toNat
  have versionAdvance := versionSpec.1.1.advances
  have groupAdvance := groupLE.1.advances
  have inputAdvance := inputSpec.advances Transparent.Wire.inputWireMinimum
  have outputAdvance := outputSpec.advances Transparent.Wire.outputWireMinimum
  have lockAdvance := lockLE.1.advances
  have expiryAdvance := expiryLE.1.advances
  have joinSplitsAdvance := joinSplitsSpec.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorizationSpec
  have inputToEnd : afterInputs.position ≤ next.position := by
    exact Nat.le_trans outputAdvance.position_le (Nat.le_trans lockAdvance.position_le
      (Nat.le_trans expiryAdvance.position_le
        (Nat.le_trans joinSplitsAdvance.position_le authorizationAdvance.position_le)))
  have outputToEnd : afterOutputs.position ≤ next.position := by
    exact Nat.le_trans lockAdvance.position_le (Nat.le_trans expiryAdvance.position_le
      (Nat.le_trans joinSplitsAdvance.position_le authorizationAdvance.position_le))
  have lockToEnd : afterLock.position ≤ next.position := by
    exact Nat.le_trans expiryAdvance.position_le
      (Nat.le_trans joinSplitsAdvance.position_le authorizationAdvance.position_le)
  have expiryToEnd : afterExpiry.position ≤ next.position :=
    Nat.le_trans joinSplitsAdvance.position_le authorizationAdvance.position_le
  have joinSplitsToEnd : afterJoins.position ≤ next.position := authorizationAdvance.position_le
  have groupToEnd : afterGroup.position ≤ next.position := Nat.le_trans inputAdvance.position_le inputToEnd
  have versionToEnd : afterVersion.position ≤ next.position := Nat.le_trans groupAdvance.position_le groupToEnd
  obtain ⟨versionFrame, rest⟩ := frame.split versionAdvance versionToEnd
  obtain ⟨groupFrame, rest⟩ := rest.split groupAdvance groupToEnd
  obtain ⟨inputFrame, rest⟩ := rest.split inputAdvance inputToEnd
  obtain ⟨outputFrame, rest⟩ := rest.split outputAdvance outputToEnd
  obtain ⟨lockFrame, rest⟩ := rest.split lockAdvance lockToEnd
  obtain ⟨expiryFrame, rest⟩ := rest.split expiryAdvance expiryToEnd
  obtain ⟨joinSplitsFrame, authorizationFrame⟩ :=
    rest.split joinSplitsAdvance joinSplitsToEnd
  refine ⟨⟨rfl, startEq.trans frame.start_eq.symm, stopEq, _, _, _, _, _, _, _,
    ⟨versionSpec.1.replace_source versionFrame, versionSpec.2⟩,
    groupSpec.replace_source groupFrame, selectedSpec,
    inputSpec.replace_source Transparent.Wire.inputWireMinimum
      Transparent.Wire.InputWireSpec.replace_source inputFrame,
    outputSpec.replace_source Transparent.Wire.outputWireMinimum
      Transparent.Wire.OutputWireSpec.replace_source outputFrame,
    lockTimeSpec.replace_source lockFrame, expiryStartSpec,
    expirySpec.replace_source expiryFrame,
    joinSplitsSpec.replace_source Zcash.Pools.Sprout.Wire.elementMinimum
      Zcash.Pools.Sprout.Wire.ViewWireSpec.replace_source joinSplitsFrame,
    authorizationSpec.replace_source authorizationFrame⟩, ?_⟩
  have inputsSame := inputSpec.materialize_replace_source Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize Transparent.Wire.InputWireSpec.materialize_replace_source inputFrame
  have outputsSame := outputSpec.materialize_replace_source Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize Transparent.Wire.OutputWireSpec.materialize_replace_source outputFrame
  have joinSplitsSame := joinSplitsSpec.materialize_replace_source Zcash.Pools.Sprout.Wire.elementMinimum
    Zcash.Pools.Sprout.Wire.View.materialize
    Zcash.Pools.Sprout.Wire.ViewWireSpec.materialize_replace_source joinSplitsFrame
  have authSame :
      view.authorization.map (AuthorizationView.materialize replacement.bytes) =
        view.authorization.map (AuthorizationView.materialize afterJoins.bytes) := by
    cases joinsEq : view.joinSplits <;> cases authorizationEq : view.authorization
    · rfl
    · simp [AuthorizationOptionWireSpec, joinsEq, authorizationEq] at authorizationSpec
    · simp [AuthorizationOptionWireSpec, joinsEq, authorizationEq] at authorizationSpec
    · rw [authorizationEq] at authorizationSpec
      simp only [AuthorizationOptionWireSpec, joinsEq] at authorizationSpec
      have same := AuthorizationWireSpec.materialize_replace_source authorizationSpec authorizationFrame
      exact congrArg some same
  simp only [View.materialize, View.bytes, View.replaceSource, cursorEq]
  rw [inputsSame, outputsSame, joinSplitsSame, authSame]
  simp only [joinSplitsAdvance.2.1, expiryAdvance.2.1, lockAdvance.2.1, outputAdvance.2.1,
    inputAdvance.2.1, groupAdvance.2.1, versionAdvance.2.1]

/-- Transport the independently specified V3 source ranges without changing
coordinates, including group and expiry footprints. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } :=
  (source.transport frame).1

/-- Materialized V3 fields, scripts, JoinSplit bytes, and authorization are
invariant under an agreeing replacement of the transaction interval. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    (view.replaceSource replacement).materialize = view.materialize :=
  (source.transport frame).2

/-- Default prefix decoding depends only on its consumed source interval at the
same start, including nonzero cursor starts. -/
theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  obtain ⟨wire, same⟩ := source.transport frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, same⟩

/-- Restrict an agreeing replacement to the original endpoint for exact V3
framing while preserving the materialized transaction. -/
theorem decodeExact_restrict_to_prefix {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    let exactCursor := { replacement with limit := next.position }
    decodeExact exactCursor = .ok (view.replaceSource exactCursor) ∧
      (view.replaceSource exactCursor).materialize = view.materialize := by
  let exactCursor := { replacement with limit := next.position }
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  have restricted : cursor.Replacement next exactCursor :=
    ⟨⟨frame.start_eq.symm ▸ source.advances.position_le, Nat.le_trans frame.fits frame.valid.2⟩,
      frame.start_eq, Nat.le_refl _, frame.agrees⟩
  obtain ⟨wire, same⟩ := source.transport restricted
  exact ⟨(decodeExact_view_iff _ _).2 wire, same⟩

/-- An agreeing buffer may retain a suffix for a following transaction; prefix
framing remains local while exact framing rejects that suffix. -/
theorem decodePrefix_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, sameValue⟩ := decodePrefix_locality decoded frame
  exact ⟨samePrefix, sameValue,
    decodeExact_rejects_trailing _ _ _ samePrefix (Nat.ne_of_lt trailing)⟩

end Zcash.Transaction.V3
