import Zcash.Encoding.Fields.LocalityProofs
import Zcash.Pools.Sprout.Wire.Proofs
import Zcash.Transaction.EffectiveV2.Proofs
import Zcash.Transaction.Transparent.Wire.LocalityProofs

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding
open Zcash.Encoding.Fields

/-- Transport an authorization's two fixed source ranges to an agreeing
replacement cursor without changing either range coordinate. -/
theorem AuthorizationWireSpec.replace_source {cursor next replacement : Cursor}
    {authorization : AuthorizationView}
    (source : AuthorizationWireSpec cursor authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationWireSpec replacement authorization { replacement with position := next.position } := by
  rcases source with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have signatureOrder := signatureSpec.1.advances.position_le
  obtain ⟨publicKeyFrame, signatureFrame⟩ :=
    frame.split publicKeySpec.1.advances signatureOrder
  exact ⟨_, publicKeySpec.replace_source publicKeyFrame,
    signatureSpec.replace_source signatureFrame⟩

/-- Transport conditional authorization presence without creating or dropping a
tail. The empty branch remains an exact zero-width transition. -/
theorem AuthorizationOptionWireSpec.replace_source {cursor next replacement : Cursor}
    {joinSplits : List Pools.Sprout.Wire.View} {authorization : Option AuthorizationView}
    (source : AuthorizationOptionWireSpec cursor joinSplits authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationOptionWireSpec replacement joinSplits authorization
      { replacement with position := next.position } := by
  cases joinSplits with
  | nil =>
    cases authorization with
    | none =>
      change next = cursor at source
      change { replacement with position := next.position } = replacement
      subst next
      rw [← frame.start_eq]
    | some authorization => simp [AuthorizationOptionWireSpec] at source
  | cons joinSplit joinSplits =>
    cases authorization with
    | none => simp [AuthorizationOptionWireSpec] at source
    | some authorization =>
      exact AuthorizationWireSpec.replace_source source frame

/-- Authorization materialization is invariant under any agreeing replacement
of the complete authorization source interval. -/
theorem AuthorizationWireSpec.materialize_replace_source {cursor next replacement : Cursor}
    {authorization : AuthorizationView}
    (source : AuthorizationWireSpec cursor authorization next)
    (frame : cursor.Replacement next replacement) :
    AuthorizationView.materialize replacement.bytes authorization =
      AuthorizationView.materialize cursor.bytes authorization := by
  rcases source with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
  have publicKeyValid := bytesSpec_span_valid publicKeySpec
  have signatureValidAtAfter := bytesSpec_span_valid signatureSpec
  have afterPublicKeyBytes : afterPublicKey.bytes = cursor.bytes := publicKeySpec.1.bytes_eq
  have signatureValid : authorization.signature.ValidFor cursor.bytes := by
    simpa only [afterPublicKeyBytes] using signatureValidAtAfter
  have publicKeyStart : cursor.position ≤ authorization.publicKey.start := by
    rw [publicKeySpec.2.1]
    exact Nat.le_refl _
  have publicKeyStop : authorization.publicKey.stop ≤ next.position := by
    rw [publicKeySpec.2.2]
    exact signatureSpec.1.advances.position_le
  have signatureStart : cursor.position ≤ authorization.signature.start := by
    rw [signatureSpec.2.1, publicKeySpec.1.position_eq]
    omega
  have signatureStop : authorization.signature.stop ≤ next.position := by
    rw [signatureSpec.2.2]
    exact Nat.le_refl _
  unfold AuthorizationView.materialize
  rw [frame.extract_eq publicKeyValid publicKeyStart publicKeyStop,
    frame.extract_eq signatureValid signatureStart signatureStop]

/-- The same interval split transports both the source relation and every
materialized field, including opaque scripts, proof bytes, and authorization. -/
private theorem ViewWireSpec.transport {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  rcases source with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have versionAdvance := versionSpec.1.1.advances
  have inputAdvance := inputSpec.advances Transparent.Wire.inputWireMinimum
  have outputAdvance := outputSpec.advances Transparent.Wire.outputWireMinimum
  have lockTimeAdvance := lockTimeLE.1.advances
  have joinSplitsAdvance := joinSplitsSpec.advances Zcash.Pools.Sprout.Wire.elementMinimum
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorizationSpec
  have inputToEnd : afterInputs.position ≤ next.position := by
    have outputPosition := outputAdvance.2.2.2.1
    have lockTimePosition := lockTimeAdvance.2.2.2.1
    have joinSplitsPosition := joinSplitsAdvance.2.2.2.1
    have authorizationPosition := authorizationAdvance.2.2.2.1
    omega
  have outputToEnd : afterOutputs.position ≤ next.position := by
    have lockTimePosition := lockTimeAdvance.2.2.2.1
    have joinSplitsPosition := joinSplitsAdvance.2.2.2.1
    have authorizationPosition := authorizationAdvance.2.2.2.1
    omega
  have lockTimeToEnd : afterLockTime.position ≤ next.position := by
    have joinSplitsPosition := joinSplitsAdvance.2.2.2.1
    have authorizationPosition := authorizationAdvance.2.2.2.1
    omega
  have joinSplitsToEnd : afterJoinSplits.position ≤ next.position :=
    authorizationAdvance.position_le
  have versionToEnd : afterVersion.position ≤ next.position := by
    have inputPosition := inputAdvance.2.2.2.1
    exact Nat.le_trans inputPosition inputToEnd
  obtain ⟨versionFrame, rest⟩ := frame.split versionAdvance versionToEnd
  obtain ⟨inputFrame, rest⟩ := rest.split inputAdvance inputToEnd
  obtain ⟨outputFrame, rest⟩ := rest.split outputAdvance outputToEnd
  obtain ⟨lockTimeFrame, rest⟩ := rest.split lockTimeAdvance lockTimeToEnd
  obtain ⟨joinSplitsFrame, authorizationFrame⟩ :=
    rest.split joinSplitsAdvance joinSplitsToEnd
  refine ⟨⟨rfl, startEq.trans frame.start_eq.symm, stopEq, _, _, _, _, _,
    ⟨versionSpec.1.replace_source versionFrame, versionSpec.2⟩, selectedSpec,
    inputSpec.replace_source Transparent.Wire.inputWireMinimum
      Transparent.Wire.InputWireSpec.replace_source inputFrame,
    outputSpec.replace_source Transparent.Wire.outputWireMinimum
      Transparent.Wire.OutputWireSpec.replace_source outputFrame,
    ⟨lockTimeRaw, lockTimeLE.replace_source lockTimeFrame, lockTimeEq⟩,
    joinSplitsSpec.replace_source Zcash.Pools.Sprout.Wire.elementMinimum
      Zcash.Pools.Sprout.Wire.ViewWireSpec.replace_source joinSplitsFrame,
    authorizationSpec.replace_source authorizationFrame⟩, ?_⟩
  have inputsSame := inputSpec.materialize_replace_source Transparent.Wire.inputWireMinimum
    Transparent.Wire.InputView.materialize
    Transparent.Wire.InputWireSpec.materialize_replace_source inputFrame
  have outputsSame := outputSpec.materialize_replace_source Transparent.Wire.outputWireMinimum
    Transparent.Wire.OutputView.materialize
    Transparent.Wire.OutputWireSpec.materialize_replace_source outputFrame
  have joinSplitsSame := joinSplitsSpec.materialize_replace_source Zcash.Pools.Sprout.Wire.elementMinimum
    Zcash.Pools.Sprout.Wire.View.materialize
    Zcash.Pools.Sprout.Wire.ViewWireSpec.materialize_replace_source joinSplitsFrame
  have authSame :
      view.authorization.map (AuthorizationView.materialize replacement.bytes) =
        view.authorization.map (AuthorizationView.materialize afterJoinSplits.bytes) := by
    cases js : view.joinSplits <;> cases auth : view.authorization
    · rfl
    · simp [AuthorizationOptionWireSpec, js, auth] at authorizationSpec
    · simp [AuthorizationOptionWireSpec, js, auth] at authorizationSpec
    · rw [auth] at authorizationSpec
      simp only [AuthorizationOptionWireSpec, js] at authorizationSpec
      have same := AuthorizationWireSpec.materialize_replace_source authorizationSpec authorizationFrame
      exact congrArg some same
  simp only [View.materialize, View.bytes, View.replaceSource, cursorEq]
  rw [inputsSame, outputsSame, joinSplitsSame, authSame]
  simp only [joinSplitsAdvance.2.1, lockTimeAdvance.2.1, outputAdvance.2.1,
    inputAdvance.2.1, versionAdvance.2.1]

/-- Transport the independently specified source ranges without changing their coordinates. -/
theorem ViewWireSpec.replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    ViewWireSpec replacement (view.replaceSource replacement)
      { replacement with position := next.position } :=
  (source.transport frame).1

/-- The transported view materializes every field, including opaque bytes, identically. -/
theorem ViewWireSpec.materialize_replace_source {cursor next replacement : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (frame : cursor.Replacement next replacement) :
    (view.replaceSource replacement).materialize = view.materialize :=
  (source.transport frame).2

/-- Default prefix framing depends only on the consumed interval, at the same start. -/
theorem decodePrefix_locality {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize := by
  have source := (decodePrefix_view_iff _ _ _).1 decoded
  obtain ⟨wire, same⟩ := source.transport frame
  exact ⟨(decodePrefix_view_iff _ _ _).2 wire, same⟩

/-- Cut an agreeing replacement to the original consumed endpoint. -/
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

/-- An agreeing buffer can add a suffix, but exact framing will not consume it. -/
theorem decodePrefix_locality_with_trailing {cursor next replacement : Cursor} {view : View}
    (decoded : decodePrefix cursor = .ok (view, next)) (frame : cursor.Replacement next replacement)
    (trailing : next.position < replacement.limit) :
    decodePrefix replacement = .ok (view.replaceSource replacement,
      { replacement with position := next.position }) ∧
      (view.replaceSource replacement).materialize = view.materialize ∧
      decodeExact replacement = .error (.malformed .trailingBytes) := by
  obtain ⟨samePrefix, sameValue⟩ := decodePrefix_locality decoded frame
  exact ⟨samePrefix, sameValue, decodeExact_rejects_trailing _ _ _ samePrefix (Nat.ne_of_lt trailing)⟩

end Zcash.Transaction.EffectiveV2
