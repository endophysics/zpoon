import Zcash.Block.Supported.Proofs
import Zcash.Transaction.SignatureDigest.V5.RefinementProofs
import Zcash.Validation.Historical.V5PrefixProofs
import Zcash.Validation.Historical.V5PreparedOriginProofs
import Zcash.Validation.Historical.V5SignatureDigestProofs

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields (Cursor)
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
              | ok unit =>
                cases unit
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
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedTransparentAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant selected
  have atOccurrence := original
  obtain ⟨_, _, occurrence, _⟩ := atOccurrence
  have guards := rawDigest_success_guards (by simpa [transparentDigest] using digest)
  have spec := (digest_independent_iff hash (transparentContext request previous)
    occurrence.v5_source signature).mp guards.2.2
  refine ⟨view, prepared, previous, original, guards.1, guards.2.1, spec, ?_⟩
  intro check faithful
  have valid := spec.2.1
  exact ⟨faithful_request_suffix faithful, faithful_request_hashType faithful ▸ valid.2.2.2.1⟩

/-- Every checked shielded use, including a coinbase or output-only binding,
has the same independent common-digest semantics and original context. -/
theorem preparedShieldedUseAtRaw_spec {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous, PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧ RealShieldedUse view use ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedShieldedUseAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant selected
  have atOccurrence := original
  obtain ⟨_, _, occurrence, _⟩ := atOccurrence
  have located := shieldedUseDigest_success digest
  have guards := rawDigest_success_guards located.2
  exact ⟨view, prepared, previous, original, guards.1, guards.2.1, located.1,
    (digest_independent_iff hash (shieldedContext previous) occurrence.v5_source signature).mp guards.2.2⟩

end Zcash.Validation.Historical.V5SignatureDigest
