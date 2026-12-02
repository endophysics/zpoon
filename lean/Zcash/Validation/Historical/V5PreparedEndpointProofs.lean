import Zcash.Block.Supported.Proofs
import Zcash.Validation.Historical.V5SignatureDigestProofs

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical.V5ComputedProjection (computedAt computedAt_success_blockComputed fromView)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- The selected view and context are not supplied as equalities by the caller.
They follow from decoding the same original block, checking its chosen DTO,
and reading its actual prepared script-context ordinal. -/
theorem preparedContextAtRaw_source {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (accepted : preparedContextAtRaw hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction, V5BlockOccurrence hash raw block blockView index view transaction ∧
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
            · cases preparing : prepareBlock state block receivedAt with
              | error error => simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, preparing] at accepted
              | ok actual =>
                cases contextAt : actual.scriptContexts[index]? with
                | none =>
                    simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, preparing, contextAt] at accepted
                | some resolved =>
                  have acceptedPair : (selected, actual, resolved) = (view, prepared, previous) := by
                    simpa [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO, preparing, contextAt] using accepted
                  cases acceptedPair
                  have blockWire := (Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed
                  have computed : computedAt hash blockView index = .ok transaction := by
                    simpa [computedAt, wireAt, exactDTO] using compute
                  obtain ⟨_, source⟩ := computedAt_success_blockComputed blockWire wireAt computed
                  exact ⟨blockView, transaction, ⟨blockWire, wireAt, dtoAt, source⟩, rfl, contextAt⟩
            · simp [preparedContextAtRaw, parsed, wireAt, dtoAt, compute, exactDTO] at accepted

/-- Successful raw selection determines one ordinary context through the real
ordered input-removal and output-insertion relation. Parent authenticity and
fidelity of the other imported block DTOs are not inferred from lookup. -/
theorem preparedContextAtRaw_ordinary {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (accepted : preparedContextAtRaw hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction before after spent total spentCoinbase,
      V5BlockOccurrence hash raw block blockView index view transaction ∧
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent previous
        total spentCoinbase := by
  obtain ⟨blockView, transaction, occurrence, preparation, indexed⟩ := preparedContextAtRaw_source accepted
  obtain ⟨before, after, spent, resolved, total, spentCoinbase, context, resolution⟩ :=
    prepared_context_source_of_success invariant preparation ordinary occurrence.projected
  have atIndex : prepared.scriptContexts[index]? = some resolved := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found⟩ := context
    exact found.2
  have same : previous = resolved := Option.some.inj (indexed.symm.trans atIndex)
  subst resolved
  refine ⟨blockView, transaction, before, after, spent, total, spentCoinbase, occurrence, context, resolution, ?_⟩
  intro i wireInput dtoInput wireAt dtoAt
  obtain ⟨projected, _, projectedAt, fields⟩ := occurrence.input_at wireAt
  have equal : projected = dtoInput := Option.some.inj (projectedAt.symm.trans dtoAt)
  simpa only [equal] using fields

/-- A successful public transparent request uses the checked context executor's
result at the same ordinal; no second caller-supplied vector is used. -/
theorem preparedTransparentAtRaw_context {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : preparedTransparentAtRaw hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      transparentDigest hash view prepared request previous = .ok signature := by
  cases observed : preparedContextAtRaw hash raw state block receivedAt index with
  | error error => simp [preparedTransparentAtRaw, observed] at accepted
  | ok selected =>
    obtain ⟨view, prepared, previous⟩ := selected
    exact ⟨view, prepared, previous, rfl, by simpa [preparedTransparentAtRaw, observed] using accepted⟩

/-- Every checked shielded use gets the very same whole-vector context path. -/
theorem preparedShieldedUseAtRaw_context {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {use : ShieldedUse}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : preparedShieldedUseAtRaw hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      shieldedUseDigest hash view prepared use previous = .ok signature := by
  cases observed : preparedContextAtRaw hash raw state block receivedAt index with
  | error error => simp [preparedShieldedUseAtRaw, observed] at accepted
  | ok selected =>
    obtain ⟨view, prepared, previous⟩ := selected
    exact ⟨view, prepared, previous, rfl, by simpa [preparedShieldedUseAtRaw, observed] using accepted⟩

end Zcash.Validation.Historical.V5SignatureDigest
