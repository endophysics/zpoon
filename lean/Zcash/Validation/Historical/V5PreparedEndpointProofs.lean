module

public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
public import Zcash.Validation.Historical.V5PrefixProofs
public import Zcash.Validation.Historical.V5PreparedOriginProofs
public import Zcash.Validation.Historical.V5SignatureDigestProofs

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields (Cursor Span BytesSpec)
open Zcash.Transaction.SignatureDigest.V5 (DigestSpec LegalHashType digest_independent_iff)
open Zcash.Validation.Historical.V5ComputedProjection (computedAt computedAt_success_blockComputed fromView)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- Exact block decoding and the prefix check bind the selected transaction
and every earlier DTO before the actual prepared vector is read. -/
theorem preparedContextAtRaw_source {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction, V5BlockOccurrence hash raw block blockView index view transaction ∧
      OriginalPrefix sha hash raw blockView block index ∧
      prepareBlock state block receivedAt = .ok prepared ∧ prepared.scriptContexts[index]? = some previous := by
  cases parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | error error => simp [preparedContextAtRaw, parsed] at accepted
  | ok blockView =>
    cases wireAt : blockView.transactions[index]? with
    | none => simp [preparedContextAtRaw, parsed, wireAt] at accepted
    | some enclosing =>
      cases enclosing <;> try (simp [preparedContextAtRaw, parsed, wireAt] at accepted; done)
      case v5 selected =>
        cases dtoAt : block.transactions[index]? with
        | none => simp [preparedContextAtRaw, parsed, wireAt, dtoAt] at accepted
        | some transaction =>
          cases compute : fromView hash index selected with
          | error error => simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute] at accepted
          | ok projected =>
            by_cases exactDTO : projected = transaction
            · cases checked : checkPredecessors sha hash 0 index blockView.transactions block.transactions with
              | error error =>
                simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, checked] at accepted
              | ok passed =>
                cases passed
                cases preparing : prepareBlock state block receivedAt with
                | error error =>
                  simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, checked, preparing] at accepted
                | ok actual =>
                  cases contextAt : actual.scriptContexts[index]? with
                  | none =>
                    simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, checked, preparing,
                      contextAt] at accepted
                  | some resolved =>
                    have acceptedPair : (selected, actual, resolved) = (view, prepared, previous) := by
                      simpa [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, checked, preparing,
                        contextAt] using accepted
                    cases acceptedPair
                    have blockWire := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed
                    have computed : computedAt hash blockView index = .ok transaction := by
                      simpa [computedAt, wireAt, exactDTO] using compute
                    obtain ⟨_, source⟩ := computedAt_success_blockComputed blockWire wireAt computed
                    exact ⟨blockView, transaction, ⟨blockWire, wireAt, dtoAt, source⟩,
                      checkPredecessors_success blockWire checked, rfl, contextAt⟩
            · simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO] at accepted

private theorem ordinaryResolution {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {blockView : Zcash.Block.Supported.View} {transaction : Transaction}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (occurrence : V5BlockOccurrence hash raw block blockView index view transaction)
    (checkedPrefix : OriginalPrefix sha hash raw blockView block index)
    (preparation : prepareBlock state block receivedAt = .ok prepared)
    (indexed : prepared.scriptContexts[index]? = some previous) :
    ∃ before after spent total spentCoinbase,
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent previous
        total spentCoinbase ∧
      OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous := by
  obtain ⟨before, after, spent, resolved, total, spentCoinbase, context, resolution⟩ :=
    prepared_context_source_of_success invariant preparation ordinary occurrence.projected
  have atIndex : prepared.scriptContexts[index]? = some resolved := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found⟩ := context
    exact found.2
  have same : previous = resolved := Option.some.inj (indexed.symm.trans atIndex)
  subst resolved
  refine ⟨before, after, spent, total, spentCoinbase, context, ⟨resolution, ?_⟩,
    checkedPrefix.bindResolved (context.resolvedPredecessors resolution)⟩
  intro i wireInput dtoInput wireAt dtoAt
  obtain ⟨projected, _, projectedAt, fields⟩ := occurrence.input_at wireAt
  have equal : projected = dtoInput := Option.some.inj (projectedAt.symm.trans dtoAt)
  simpa only [equal] using fields

/-- Every resolved output is the matching input's exact parent lookup or an
output by ordinal of an earlier checked original occurrence. This proves
same-block provenance, not authenticity of the supplied parent. -/
theorem preparedContextAtRaw_ordinary {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction before after spent total spentCoinbase,
      V5BlockOccurrence hash raw block blockView index view transaction ∧
      OriginalPrefix sha hash raw blockView block index ∧
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent previous
        total spentCoinbase ∧
      OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous := by
  obtain ⟨blockView, transaction, occurrence, checkedPrefix, preparation, indexed⟩ :=
    preparedContextAtRaw_source accepted
  obtain ⟨before, after, spent, total, spentCoinbase, context, whole, origins⟩ :=
    ordinaryResolution invariant ordinary occurrence checkedPrefix preparation indexed
  exact ⟨blockView, transaction, before, after, spent, total, spentCoinbase,
    occurrence, checkedPrefix, context, whole, origins⟩

/-- Both signing targets retain the effective policy selected by actual
preparation, a literal empty coinbase placeholder, or an ordered ordinary
resolution scoped to the supplied parent and authenticated predecessor prefix. -/
theorem preparedContextAtRaw_spec {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state)
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    PreparedOriginalContext sha hash raw state block index view prepared previous := by
  obtain ⟨blockView, transaction, occurrence, checkedPrefix, preparation, indexed⟩ :=
    preparedContextAtRaw_source accepted
  refine ⟨blockView, transaction, occurrence, checkedPrefix,
    prepareBlock_success_binding state block receivedAt prepared preparation, ?_,
    fun ordinary => ordinaryResolution invariant ordinary occurrence checkedPrefix preparation indexed⟩
  intro coinbase
  subst index
  have fold := (prepareBlock_success_foldInvariant state block receivedAt prepared invariant preparation).1
  exact Option.some.inj (indexed.symm.trans (sourcePreparedFold_coinbase_context fold))

/-- A successful public transparent request uses the checked context executor's
result at the same ordinal; no second caller-supplied vector is used. -/
theorem preparedTransparentAtRaw_context {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      transparentDigest hash view prepared request previous = .ok signature := by
  cases observed : preparedContextAtRaw sha hash raw state block receivedAt index with
  | error error => simp [preparedTransparentAtRaw, observed] at accepted
  | ok selected =>
    obtain ⟨view, prepared, previous⟩ := selected
    exact ⟨view, prepared, previous, rfl, by simpa [preparedTransparentAtRaw, observed] using accepted⟩

/-- Every checked shielded use gets the very same whole-vector context path. -/
theorem preparedShieldedUseAtRaw_context {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      shieldedUseDigest hash view prepared use previous = .ok signature := by
  cases observed : preparedContextAtRaw sha hash raw state block receivedAt index with
  | error error => simp [preparedShieldedUseAtRaw, observed] at accepted
  | ok selected =>
    obtain ⟨view, prepared, previous⟩ := selected
    exact ⟨view, prepared, previous, rfl, by simpa [preparedShieldedUseAtRaw, observed] using accepted⟩


/-- The public selector succeeds exactly for the requested source authorization
span. It does not impose digest-admission guards. -/
theorem shieldedUseAuthorization_ok_iff {view : Zcash.Transaction.V5.View} {use : ShieldedUse}
    {span : Span} :
    shieldedUseAuthorization view use = .ok span ↔ ShieldedAuthorizationAt view use span := by
  cases use with
  | saplingSpend index =>
    cases spend : view.sapling.spends[index]? <;> cases signature : view.sapling.spendAuthSigs[index]? <;>
      simp [shieldedUseAuthorization, ShieldedAuthorizationAt, spend, signature]
  | saplingBinding =>
    cases spends : view.sapling.spends <;> cases outputs : view.sapling.outputs <;>
      cases signature : view.sapling.bindingSig <;>
      simp [shieldedUseAuthorization, ShieldedAuthorizationAt, spends, outputs, signature]
  | orchardAction index =>
    cases action : view.orchard.actions[index]? with
    | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action]
    | some actionView =>
      cases tail : view.orchard.tail with
      | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail]
      | some tailView =>
        cases signature : tailView.actionSigs[index]? <;>
          simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail, signature]
  | orchardBinding =>
    cases tail : view.orchard.tail <;>
      simp [shieldedUseAuthorization, ShieldedAuthorizationAt, tail]

/-- A successful public authorization locator starts at the same prepared
source occurrence as the digest endpoints, but performs no digest admission. -/
theorem preparedShieldedAuthorizationAtRaw_context {sha : LegacyHash} {hash : V5Hash}
    {raw : ByteArray} {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt index : Nat} {use : ShieldedUse} {span : Span}
    (accepted : preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
        shieldedUseAuthorization view use = .ok span := by
  cases observed : preparedContextAtRaw sha hash raw state block receivedAt index with
  | error error => simp [preparedShieldedAuthorizationAtRaw, observed] at accepted
  | ok selected =>
    obtain ⟨view, prepared, previous⟩ := selected
    exact ⟨view, prepared, previous, rfl,
      by simpa [preparedShieldedAuthorizationAtRaw, observed] using accepted⟩

private theorem shieldedAuthorizationAt_source {hash : V5Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V5.View} {transaction : Transaction}
    {use : ShieldedUse} {span : Span}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction)
    (selected : ShieldedAuthorizationAt view use span) :
    ∃ first last, BytesSpec 64 first span last ∧
      first.bytes = raw ∧ first.limit = raw.size ∧ span.Within view.span := by
  obtain ⟨_, cursorBytes, cursorLimit, _⟩ :=
    occurrence.source.v5_transaction_at occurrence.indexed
  change view.cursor.bytes = raw at cursorBytes
  change view.cursor.limit = raw.size at cursorLimit
  cases use with
  | saplingSpend index =>
    obtain ⟨spend, spendAt, selectedAt⟩ := selected
    obtain ⟨first, last, source, sourceBytes, sourceLimit, sourceWithin⟩ :=
      Zcash.Validation.Historical.V5Projection.fields_sapling_spend_authorization_source
        occurrence.v5_source
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using spendAt)
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using selectedAt)
    have spanWithin : span.Within view.span := by
      change view.span.start ≤ span.start ∧ span.stop ≤ view.span.stop
      rw [source.2.1, source.2.2]
      exact sourceWithin
    exact ⟨first, last,
      by simpa [Zcash.Pools.Sapling.WireV5.spendAuthSigBytes] using source,
      sourceBytes.trans cursorBytes, sourceLimit.trans cursorLimit, spanWithin⟩
  | saplingBinding =>
    obtain ⟨active, selectedAt⟩ := selected
    obtain ⟨first, last, source, sourceBytes, sourceLimit, sourceWithin⟩ :=
      Zcash.Validation.Historical.V5Projection.fields_sapling_binding_signature_source
        occurrence.v5_source
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using active)
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using selectedAt)
    have spanWithin : span.Within view.span := by
      change view.span.start ≤ span.start ∧ span.stop ≤ view.span.stop
      rw [source.2.1, source.2.2]
      exact sourceWithin
    exact ⟨first, last,
      by simpa [Zcash.Pools.Sapling.WireV5.bindingSigBytes] using source,
      sourceBytes.trans cursorBytes, sourceLimit.trans cursorLimit, spanWithin⟩
  | orchardAction index =>
    obtain ⟨action, tail, actionAt, tailAt, selectedAt⟩ := selected
    obtain ⟨sourceTail, signature, actionFirst, actionLast, afterActions, signatureFirst,
      signatureLast, sourceTailAt, signatureAt, actionWire, tailWire, signatureWire,
      actionBytes, signatureBytes, actionLimit, signatureLimit, actionLower,
      actionBeforeSignature, signatureUpper⟩ :=
      Zcash.Validation.Historical.V5Projection.fields_orchard_action_signature_association
        occurrence.v5_source
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using actionAt)
    have tailEq : sourceTail = tail := Option.some.inj (sourceTailAt.symm.trans tailAt)
    subst sourceTail
    have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)
    subst signature
    have spanWithin : span.Within view.span := by
      change view.span.start ≤ span.start ∧ span.stop ≤ view.span.stop
      rw [signatureWire.2.1, signatureWire.2.2, occurrence.v5_source.start_eq,
        occurrence.v5_source.stop_eq]
      exact ⟨Nat.le_trans actionLower
        (Nat.le_trans actionWire.consumes.advances.position_le actionBeforeSignature),
        signatureUpper⟩
    exact ⟨signatureFirst, signatureLast,
      by simpa [Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes] using signatureWire,
      signatureBytes.trans cursorBytes, signatureLimit.trans cursorLimit, spanWithin⟩
  | orchardBinding =>
    obtain ⟨tail, tailAt, selectedAt⟩ := selected
    obtain ⟨first, last, source, sourceBytes, sourceLimit, sourceWithin⟩ :=
      Zcash.Validation.Historical.V5Projection.fields_orchard_binding_signature_source
        occurrence.v5_source
          (by simpa [Zcash.Validation.Historical.V5Projection.fields] using tailAt)
    have selectedEq : tail.bindingSig = span := selectedAt
    subst span
    have spanWithin : tail.bindingSig.Within view.span := by
      change view.span.start ≤ tail.bindingSig.start ∧ tail.bindingSig.stop ≤ view.span.stop
      rw [source.2.1, source.2.2]
      exact sourceWithin
    exact ⟨first, last,
      by simpa [Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes] using source,
      sourceBytes.trans cursorBytes, sourceLimit.trans cursorLimit, spanWithin⟩

/-- Successful authorization-span location retains the prepared original
occurrence, checked prefix, exact selected field, and its 64-byte source
readback. This locator deliberately does not establish V5 era or branch
admission; those are digest-endpoint guards. -/
theorem preparedShieldedAuthorizationAtRaw_spec {sha : LegacyHash} {hash : V5Hash}
    {raw : ByteArray} {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt index : Nat} {use : ShieldedUse} {span : Span}
    (accepted : preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span) :
    ∃ view prepared previous blockView transaction first last,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
        V5BlockOccurrence hash raw block blockView index view transaction ∧
          OriginalPrefix sha hash raw blockView block index ∧
            ShieldedAuthorizationAt view use span ∧
              BytesSpec 64 first span last ∧ first.bytes = raw ∧ first.limit = raw.size ∧
                span.Within view.span ∧ span.ValidFor raw ∧ span.length = 64 ∧
                  span.extract raw = raw.extract first.position last.position := by
  obtain ⟨view, prepared, previous, context, authorization⟩ :=
    preparedShieldedAuthorizationAtRaw_context accepted
  obtain ⟨blockView, transaction, occurrence, original, preparation, indexed⟩ :=
    preparedContextAtRaw_source context
  have selected := shieldedUseAuthorization_ok_iff.mp authorization
  obtain ⟨first, last, source, sourceBytes, sourceLimit, within⟩ :=
    shieldedAuthorizationAt_source occurrence selected
  have valid := Zcash.Encoding.Fields.bytesSpec_span_valid source
  rw [sourceBytes] at valid
  have length := Zcash.Encoding.Fields.bytesSpec_length source
  have readback := Zcash.Encoding.Fields.bytesSpec_extract source
  rw [sourceBytes] at readback
  exact ⟨view, prepared, previous, blockView, transaction, first, last, context, occurrence,
    original, selected, source, sourceBytes, sourceLimit, within, valid, length, readback⟩
/-- Success for any shielded target establishes an actual authorization use
and the one common contextual digest, not a proof of signature validity. -/
theorem shieldedUseDigest_success {hash : V5Hash} {view : Zcash.Transaction.V5.View} {prepared : Prepared}
    {use : ShieldedUse} {previous : List Output} {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : shieldedUseDigest hash view prepared use previous = .ok signature) :
    RealShieldedUse view use ∧ rawDigest hash view prepared (shieldedContext previous) = .ok signature := by
  cases use with
  | saplingSpend index =>
    cases spend : view.sapling.spends[index]? <;> cases auth : view.sapling.spendAuthSigs[index]? <;>
      simp [shieldedUseDigest, shieldedUseAuthorization, RealShieldedUse, shieldedDigest, spend, auth] at accepted ⊢ <;> exact accepted
  | saplingBinding =>
    cases spends : view.sapling.spends <;> cases outputs : view.sapling.outputs <;>
      cases auth : view.sapling.bindingSig <;>
      simp [shieldedUseDigest, shieldedUseAuthorization, RealShieldedUse, shieldedDigest, spends, outputs, auth] at accepted ⊢ <;> exact accepted
  | orchardAction index =>
    cases action : view.orchard.actions[index]? with
    | none => simp [shieldedUseDigest, shieldedUseAuthorization, action] at accepted
    | some actionView =>
      cases bundle : view.orchard.tail with
      | none => simp [shieldedUseDigest, shieldedUseAuthorization, action, bundle] at accepted
      | some tail =>
        cases auth : tail.actionSigs[index]? <;>
          simp [shieldedUseDigest, shieldedUseAuthorization, RealShieldedUse, shieldedDigest, action, bundle, auth] at accepted ⊢ <;> exact accepted
  | orchardBinding =>
    cases bundle : view.orchard.tail <;>
      simp [shieldedUseDigest, shieldedUseAuthorization, RealShieldedUse, shieldedDigest, bundle] at accepted ⊢ <;> exact accepted

/-- A successful public transparent check has an independently specified
digest from the actual original context. Script-request provenance is a
separate premise about the exact selected signature and suffix. -/
theorem preparedTransparentAtRaw_spec_with_context {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      DigestSpec hash view (transparentContext request previous) signature ∧
      (∀ check, FaithfulTransparentRequest check view request →
        request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
          LegalHashType (Int.ofNat request.hashTypeByte.toNat)) := by
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedTransparentAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant selected
  have atOccurrence := original
  obtain ⟨_, _, occurrence, _⟩ := atOccurrence
  have guards := rawDigest_success_guards (by simpa [transparentDigest] using digest)
  have spec := (digest_independent_iff hash (transparentContext request previous)
    occurrence.v5_source signature).mp guards.2.2
  refine ⟨view, prepared, previous, selected, original, guards.1, guards.2.1, spec, ?_⟩
  intro check faithful
  have valid := spec.2.1
  exact ⟨faithful_request_suffix faithful, faithful_request_hashType faithful ▸ valid.2.2.2.1⟩

theorem preparedTransparentAtRaw_spec {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous, PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      DigestSpec hash view (transparentContext request previous) signature ∧
      (∀ check, FaithfulTransparentRequest check view request →
        request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
          LegalHashType (Int.ofNat request.hashTypeByte.toNat)) := by
  obtain ⟨view, prepared, previous, _, source⟩ := preparedTransparentAtRaw_spec_with_context invariant accepted
  exact ⟨view, prepared, previous, source⟩

/-- Every checked shielded use, including a coinbase or output-only binding,
has the same independent common-digest semantics and original context. -/
theorem preparedShieldedUseAtRaw_spec_with_context {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧ RealShieldedUse view use ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedShieldedUseAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant selected
  have atOccurrence := original
  obtain ⟨_, _, occurrence, _⟩ := atOccurrence
  have located := shieldedUseDigest_success digest
  have guards := rawDigest_success_guards located.2
  exact ⟨view, prepared, previous, selected, original, guards.1, guards.2.1, located.1,
    (digest_independent_iff hash (shieldedContext previous) occurrence.v5_source signature).mp guards.2.2⟩

theorem preparedShieldedUseAtRaw_spec {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous, PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧ RealShieldedUse view use ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, _, source⟩ := preparedShieldedUseAtRaw_spec_with_context invariant accepted
  exact ⟨view, prepared, previous, source⟩

end Zcash.Validation.Historical.V5SignatureDigest
