module

public import Zcash.Transaction.AuthorizationCommitment.V6.Proofs
public import Zcash.Transaction.Identity.V6.Proofs
public import Zcash.Validation.Historical.V6ComputedProjectionExec
public import Zcash.Validation.Historical.V6ProjectionProofs

@[expose] public section

namespace Zcash.Validation.Historical.V6ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Transaction
open Zcash.Validation.Historical.V6Projection

private theorem computed_record (hash : Interpretation) {cursor next : Cursor} {view : V6.View}
    (wire : V6.ViewWireSpec cursor view next) {raw : ByteArray} (backing : view.bytes = raw)
    (admission : DTOAdmission (fields view)) : Record hash raw view (computed hash view admission) := by
  have localWire : V6.ViewWireSpec view.cursor view view.next := by
    rw [wire.cursor_eq, wire.next_eq]
    exact wire
  refine {
    admission
    identity := ⟨Identity.V6.digest hash view, Identity.V6.digest_spec (hash := hash) localWire, rfl⟩
    authorization := ⟨AuthorizationCommitment.V6.digest hash view,
      AuthorizationCommitment.V6.digest_spec hash wire, rfl⟩
    version := rfl
    overwintered := rfl
    groupId := rfl
    branchId := rfl
    lockTime := rfl
    expiryHeight := rfl
    rawSize := rfl
    inputs := ?_
    outputs := ?_
    joinSplits := rfl
    saplingBalance := rfl
    saplingSpends := ?_
    saplingCommitments := rfl
    orchard := rfl
    ironwood := rfl }
  · simp [computed, assembleDigests, fields, Body.transparentInputs, Body.inputs,
      Body.bytes, sourceTransparentInputs, backing]
  · simp [computed, assembleDigests, fields, Body.transparentOutputs, Body.outputs,
      Body.bytes, sourceTransparentOutputs, backing]
  · cases anchor : view.sapling.anchor <;>
      simp [computed, assembleDigests, fields, Body.saplingSpends, Body.sapling, sourceSaplingSpends, anchor]

/-- The actual public result has the source-prescribed fields and two
independent digest obligations on the same view. -/
theorem fromView_success {hash : Interpretation} {cursor next : Cursor} {view : V6.View}
    {raw : ByteArray} {tx : Transaction} (wire : V6.ViewWireSpec cursor view next)
    (backing : view.bytes = raw) (accepted : fromView hash view = .ok tx) : Record hash raw view tx := by
  cases guarded : checkAdmission (fields view) with
  | error error => simp [fromView, guarded, Except.mapError, bind, Except.bind] at accepted
  | ok admission =>
      have same : computed hash view admission.down = tx := by
        simpa [fromView, guarded, Except.mapError, bind, Except.bind, pure, Except.pure] using accepted
      rw [← same]
      exact computed_record hash wire backing admission.down

theorem fromView_complete (hash : Interpretation) (view : V6.View)
    (admission : DTOAdmission (fields view)) : ∃ tx, fromView hash view = .ok tx := by
  obtain ⟨checked, good⟩ := (checkAdmission_success_iff (fields view)).mpr admission
  exact ⟨computed hash view checked.down, by simp [fromView, good, Except.mapError, bind, Except.bind, pure, Except.pure]⟩

theorem decodeExact_success {hash : Interpretation} {cursor : Cursor} {tx : Transaction} {view : V6.View}
    (accepted : decodeExact hash cursor = .ok (tx, view)) : ExactComputed hash cursor view tx := by
  cases decoded : V6.decodeExact cursor with
  | error error => simp [decodeExact, decoded, Except.mapError, bind, Except.bind] at accepted
  | ok found =>
      cases result : fromView hash found with
      | error error => simp [decodeExact, decoded, result, Except.mapError, bind, Except.bind] at accepted
      | ok actual =>
          have same : (actual, found) = (tx, view) := by
            simpa [decodeExact, decoded, result, Except.mapError, bind, Except.bind, pure, Except.pure] using accepted
          cases same
          have wire := (V6.decodeExact_view_iff _ _).mp decoded
          exact ⟨wire, fromView_success wire (congrArg Cursor.bytes wire.1) result⟩

theorem decodeExact_complete (hash : Interpretation) {cursor : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view { cursor with position := cursor.limit })
    (admission : DTOAdmission (fields view)) : ∃ tx, decodeExact hash cursor = .ok (tx, view) := by
  obtain ⟨tx, computed⟩ := fromView_complete hash view admission
  exact ⟨tx, by simp [decodeExact, (V6.decodeExact_view_iff _ _).mpr source, computed,
    Except.mapError, bind, Except.bind, pure, Except.pure]⟩

theorem computedAt_success_at {hash : Interpretation} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {original view : V6.View} {tx : Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block ⟨raw, raw.size, raw.size⟩)
    (member : block.transactions[index]? = some (.v6 original))
    (accepted : computedAt hash block index = .ok (tx, view)) : BlockComputed hash raw block index original view tx := by
  have atIndex := bodyAt_v6 block index original member
  cases result : fromView hash (restrictOccurrence original) with
  | error error => simp [computedAt, atIndex, fields, result, bind, Except.bind] at accepted
  | ok actual =>
      have same : (actual, restrictOccurrence original) = (tx, view) := by
        simpa [computedAt, atIndex, fields, result, bind, Except.bind, pure, Except.pure] using accepted
      cases same
      obtain ⟨_, bytes, _, _⟩ := source.v6_transaction_at member
      obtain ⟨_, _, _, _, wire, _⟩ := bodyAt_v6_exact_slice source member
      have backing : (restrictOccurrence original).bytes = raw := bytes
      refine ⟨source, member, rfl, wire, ?_, fromView_success wire backing result⟩
      change original.bytes.extract original.span.start original.span.stop = _
      exact congrArg (fun raw => raw.extract original.span.start original.span.stop) bytes

theorem computedAt_success {hash : Interpretation} {raw : ByteArray} {block : Zcash.Block.Supported.View}
    {index : Nat} {view : V6.View} {tx : Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block ⟨raw, raw.size, raw.size⟩)
    (accepted : computedAt hash block index = .ok (tx, view)) :
    ∃ original, BlockComputed hash raw block index original view tx := by
  cases selected : block.transactions[index]? with
  | none => simp [computedAt, bodyAt, selected] at accepted
  | some occurrence =>
      cases occurrence with
      | legacy v => simp [computedAt, bodyAt, selected] at accepted
      | v3 v => simp [computedAt, bodyAt, selected] at accepted
      | v4 v => simp [computedAt, bodyAt, selected] at accepted
      | v5 v => simp [computedAt, bodyAt, selected] at accepted
      | v6 v => exact ⟨v, computedAt_success_at source selected accepted⟩

theorem decodeBlockAt_success {hash : Interpretation} {raw : ByteArray} {index : Nat}
    {view : V6.View} {tx : Transaction} (accepted : decodeBlockAt hash raw index = .ok (tx, view)) :
    ∃ block original, BlockComputed hash raw block index original view tx := by
  cases decoded : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | error error => simp [decodeBlockAt, decoded, Except.mapError, bind, Except.bind] at accepted
  | ok block =>
      have source := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp decoded
      have projected : computedAt hash block index = .ok (tx, view) := by
        simpa [decodeBlockAt, decoded, Except.mapError, bind, Except.bind] using accepted
      obtain ⟨original, actual⟩ := computedAt_success source projected
      exact ⟨block, original, actual⟩

end Zcash.Validation.Historical.V6ComputedProjection
