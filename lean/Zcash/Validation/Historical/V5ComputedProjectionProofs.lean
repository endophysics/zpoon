module

public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.AuthorizationCommitment.V5.Proofs
public import Zcash.Transaction.Identity.V5.Proofs
public import Zcash.Validation.Historical.V5ComputedProjectionExec
public import Zcash.Validation.Historical.V5ProjectionProofs

@[expose] public section

namespace Zcash.Validation.Historical.V5ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5Projection

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The DTO hash is the raw V5 TxID digest converted once into the historical
wire-order `Hash32` representation. -/
theorem assemble_hash (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (transactionId : Zcash.Transaction.Identity.V5.TxId)
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment)
    (bound : Scope.FromBody scope body) :
    (assemble scope body admission transactionId authorization bound).hash = digestHash32 transactionId.raw := rfl

/-- The separate authorization commitment occupies only `authDigest`; it is
not substituted for the TxID. -/
theorem assemble_authorization (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (transactionId : Zcash.Transaction.Identity.V5.TxId)
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment)
    (bound : Scope.FromBody scope body) :
    (assemble scope body admission transactionId authorization bound).authDigest =
      some (digestHash32 authorization.raw) := rfl

/-- Every non-digest DTO field is assembled exclusively from the digest-free
V5 body, preserving the existing field-admission witness. -/
theorem assemble_digest_free_fields (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (transactionId : Zcash.Transaction.Identity.V5.TxId)
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment)
    (bound : Scope.FromBody scope body) :
    let transaction := assemble scope body admission transactionId authorization bound
    transaction.version = Int.ofNat body.version.raw ∧
      transaction.overwintered = body.version.overwintered ∧
        transaction.versionGroupId = body.groupId.toNat ∧
          transaction.expiryHeight = body.expiryHeight.toNat ∧
            transaction.lockTime = body.lockTime.toNat ∧
              transaction.rawSize = body.size ∧
                transaction.inputs = body.transparentInputs ∧
                  transaction.outputs = body.transparentOutputs ∧
                    transaction.joinSplits = [] ∧ transaction.ironwood = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The output-capacity proof used by the computed DTO is exactly the retained
`DTOAdmission` guard, transferred through the field-for-field output map. -/
theorem assemble_preserves_admission (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (transactionId : Zcash.Transaction.Identity.V5.TxId)
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Commitment)
    (bound : Scope.FromBody scope body) :
    (assemble scope body admission transactionId authorization bound).outputs.length ≤ UInt32.size := by
  simpa [assemble, Body.transparentOutputs] using admission.outputsBounded

/-- The two installed roles are direct calls to their V5 constructions over one
view, rather than callbacks accompanied by a correctness premise. -/
theorem computed_roles (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    (view : V5.View) (admission : DTOAdmission (fields view)) :
    (computed hash index view admission).hash =
      digestHash32 (Zcash.Transaction.Identity.V5.digest hash view).raw ∧
      (computed hash index view admission).authDigest =
        some (digestHash32 (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view).raw) :=
  ⟨rfl, rfl⟩

/-- Exact V5 source composition is retained by a semantic raw computed
projection when both independently specified roles are the direct V5 outputs. -/
theorem rawComputed_of_source (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    {cursor : Cursor} {view : V5.View} (source : V5.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) (admission : DTOAdmission (fields view))
    (identity : Zcash.Transaction.Identity.V5.DigestSpec hash view
      (Zcash.Transaction.Identity.V5.digest hash view))
    (authorization : Zcash.Transaction.AuthorizationCommitment.V5.Spec hash cursor
      { cursor with position := cursor.limit } view
      (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view)) :
    RawComputed hash index cursor (computed hash index view admission) :=
  ⟨view, admission, Zcash.Transaction.Identity.V5.digest hash view,
    Zcash.Transaction.AuthorizationCommitment.V5.digest hash view, source, identity, authorization, rfl⟩

/-- The selected DTO is assembled from the same typed TxID and authorization
results carried by the independent exact block relation. -/
theorem BlockComputed.role_assembly {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    ∃ transactionId authorization,
      transaction = assemble (Scope.ofView index view) (fields view) computed.admission
        transactionId authorization ⟨rfl, rfl, rfl⟩ := by
  obtain ⟨transactionId, authorization, _, _, assembly⟩ := computed.roles
  exact ⟨transactionId, authorization, assembly⟩

/-- The block relation retains its V5 TxID source semantics independently of
the executable DTO construction. -/
theorem BlockComputed.identity_spec {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    ∃ transactionId, Zcash.Transaction.Identity.V5.DigestSpec hash view transactionId := by
  obtain ⟨transactionId, _, identity, _, _⟩ := computed.roles
  exact ⟨transactionId, identity⟩

/-- The authorization commitment remains a separate exact-source role over
the selected V5 interval. -/
theorem BlockComputed.authorization_spec {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    ∃ authorization, Zcash.Transaction.AuthorizationCommitment.V5.Spec hash view.cursor view.next
      view authorization := by
  obtain ⟨_, authorization, _, authorizationSource, _⟩ := computed.roles
  exact ⟨authorization, authorizationSource⟩

theorem BlockComputed.v5_source {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    V5.ViewWireSpec view.cursor view view.next := by
  obtain ⟨source, sourceBytes, _, _⟩ := computed.source.transaction_at computed.indexed
  change V5.ViewWireSpec view.cursor view view.next at source
  exact source

/-- The selected DTO's full digest-free body and source interval come from its
same exact block occurrence. -/
theorem BlockComputed.body_source {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    SourceAt (Scope.ofView index view) view (fields view) :=
  ⟨⟨rfl, rfl, rfl⟩, BlockComputed.v5_source computed, rfl⟩

/-- The original bytes used by both computed roles are the exact selected
transaction interval in the enclosing original block buffer. -/
theorem BlockComputed.original_slice {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction}
    (computed : BlockComputed hash raw blockView index view transaction) :
    (Scope.ofView index view).extract = raw.extract view.span.start view.span.stop := by
  obtain ⟨_, sourceBytes, _, _⟩ := computed.source.transaction_at computed.indexed
  change view.cursor.bytes = raw at sourceBytes
  simp [Scope.ofView, Scope.extract, V5.View.bytes, sourceBytes]

/-- Successful field-admission checking returns precisely a retained admission
witness. -/
theorem checkAdmission_success {body : Body} {admission : PLift (DTOAdmission body)}
    (accepted : checkAdmission body = .ok admission) : DTOAdmission body := by
  cases checked : checkAdmission body with
  | error error => simp [checked] at accepted
  | ok witness => exact witness.down

/-- A successful direct-view computation has a computed DTO with its returned
admission witness; no digest-correctness callback enters the conclusion. -/
theorem fromView_success {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {index : Nat} {view : V5.View} {transaction : Transaction}
    (accepted : fromView hash index view = .ok transaction) :
    ∃ admission : DTOAdmission (fields view), transaction = computed hash index view admission := by
  unfold fromView at accepted
  cases checked : checkAdmission (fields view) with
  | error error => simp [checked] at accepted
  | ok admission =>
      have equal : computed hash index view admission.down = transaction := by
        simpa [checked] using accepted
      exact ⟨admission.down, equal.symm⟩

/-- Exact decoding carries both independent semantic digest roles over its
original bounded V5 source. -/
theorem decodeExact_success_rawComputed {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {index : Nat} {cursor : Cursor} {transaction : Transaction} {view : V5.View}
    (accepted : decodeExact hash index cursor = .ok (transaction, view)) :
    RawComputed hash index cursor transaction := by
  unfold decodeExact at accepted
  cases parsed : V5.decodeExact cursor with
  | error error => simp [parsed] at accepted
  | ok parsedView =>
      cases checked : fromView hash index parsedView with
      | error error => simp [parsed, checked] at accepted
      | ok parsedTransaction =>
          have equal : (parsedTransaction, parsedView) = (transaction, view) := by
            simpa [parsed, checked] using accepted
          have viewEqual : parsedView = view := congrArg Prod.snd equal
          have transactionEqual : parsedTransaction = transaction := congrArg Prod.fst equal
          subst parsedView
          subst parsedTransaction
          obtain ⟨admission, computation⟩ := fromView_success checked
          rw [computation]
          have source : V5.ViewWireSpec cursor view { cursor with position := cursor.limit } :=
            (V5.decodeExact_view_iff cursor view).mp parsed
          have exactSource : V5.ViewWireSpec view.cursor view view.next := by
            simpa [V5.View.next, source.cursor_eq, source.stop_eq] using source
          exact rawComputed_of_source hash index source admission
            (Zcash.Transaction.Identity.V5.digest_refines_exact_source exactSource)
            (Zcash.Transaction.AuthorizationCommitment.V5.digest_refines hash source)

/-- A successful exact decoder installs the digest roles from the exact view
that it returned, rather than from an external correctness callback. -/
theorem decodeExact_success_roles {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {index : Nat} {cursor : Cursor} {transaction : Transaction} {view : V5.View}
    (accepted : decodeExact hash index cursor = .ok (transaction, view)) :
    transaction.hash = digestHash32 (Zcash.Transaction.Identity.V5.digest hash view).raw ∧
      transaction.authDigest = some
        (digestHash32 (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view).raw) := by
  unfold decodeExact at accepted
  cases parsed : V5.decodeExact cursor with
  | error error => simp [parsed] at accepted
  | ok parsedView =>
      cases checked : fromView hash index parsedView with
      | error error => simp [parsed, checked] at accepted
      | ok parsedTransaction =>
          have equal : (parsedTransaction, parsedView) = (transaction, view) := by
            simpa [parsed, checked] using accepted
          have viewEqual : parsedView = view := congrArg Prod.snd equal
          have transactionEqual : parsedTransaction = transaction := congrArg Prod.fst equal
          subst parsedView
          subst parsedTransaction
          obtain ⟨admission, computation⟩ := fromView_success checked
          subst transaction
          exact computed_roles hash index view admission

/-- Selection by `computedAt` stays at the actual V5 ordinal supplied by the
supported block view, retaining source semantics for both digest roles. -/
theorem computedAt_success_blockComputed {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {blockView : Zcash.Block.Supported.View} {index : Nat}
    {view : V5.View} {transaction : Transaction} (source :
      Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView
        { bytes := raw, position := raw.size, limit := raw.size })
    (indexed : blockView.transactions[index]? = some (.v5 view))
    (accepted : computedAt hash blockView index = .ok transaction) :
    ∃ _ : DTOAdmission (fields view), BlockComputed hash raw blockView index view transaction := by
  unfold computedAt at accepted
  rw [indexed] at accepted
  obtain ⟨admission, equal⟩ := fromView_success accepted
  obtain ⟨viewSource, _, _, _⟩ := source.transaction_at indexed
  change V5.ViewWireSpec view.cursor view view.next at viewSource
  refine ⟨admission, ⟨source, indexed, admission, ?_⟩⟩
  refine ⟨Zcash.Transaction.Identity.V5.digest hash view,
    Zcash.Transaction.AuthorizationCommitment.V5.digest hash view,
    Zcash.Transaction.Identity.V5.digest_refines_exact_source viewSource,
    Zcash.Transaction.AuthorizationCommitment.V5.digest_refines hash viewSource, ?_⟩
  simpa [computed] using equal

end Zcash.Validation.Historical.V5ComputedProjection
