module

public import Zcash.Transaction.SignatureDigest.V6.Proofs
public import Zcash.Validation.Historical.V6PreparedContextProofs
public import Zcash.Validation.Historical.V6ProjectionProofs
public import Zcash.Validation.Historical.V6SignatureDigestExec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V6ComputedProjection
open Zcash.Validation.Historical.V6Projection

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- A successful historical wrapper retains independent policy admission and
branch agreement before exposing the pure V6 checked construction. -/
theorem rawDigest_success_guards {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared}
    {context : Zcash.Transaction.SignatureDigest.V6.Context}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (accepted : rawDigest hash view prepared context = .ok signature) :
    V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
      Zcash.Transaction.SignatureDigest.V6.digest hash view context = .ok signature := by
  unfold rawDigest at accepted
  cases era : v6EraAllowed prepared with
  | false => simp [era] at accepted
  | true =>
      cases branch : v6BranchAgrees view prepared with
      | false => simp [era, branch] at accepted
      | true =>
          refine ⟨(v6EraAllowed_iff prepared).mp era, (v6BranchAgrees_iff view prepared).mp branch, ?_⟩
          cases computed : Zcash.Transaction.SignatureDigest.V6.digest hash view context with
          | error error => simp [era, branch, computed] at accepted
          | ok value => simpa [era, branch, computed] using accepted

/-- Preparation's era comes from the supplied parent/candidate selector, never
from the selected V6 transaction branch. -/
theorem V6Preparation.selected_era {state : State} {block : Zcash.Primitives.Historical.Block}
    {prepared : Prepared} (preparation : V6Preparation state block prepared) :
    prepared.era = (eraAt state.profile.consensus (state.height + 1)).getD .sprout :=
  preparation.1.2.2.1

/-- The exact Script payload suffix is preserved without a claim about Script
validity or an invalid last-byte shortcut. -/
theorem faithful_request_suffix {check : TransparentScriptCheck} {raw : ByteArray}
    {transactionIndex : Nat} {request : TransparentRequest}
    (faithful : FaithfulTransparentRequest check raw transactionIndex request) :
    request.signatureWithHashType = request.signature.push request.hashTypeByte := faithful.2.1

theorem faithful_request_hashType {check : TransparentScriptCheck} {raw : ByteArray}
    {transactionIndex : Nat} {request : TransparentRequest}
    (faithful : FaithfulTransparentRequest check raw transactionIndex request) :
    request.hashType = Int.ofNat request.hashTypeByte.toNat := faithful.1

/-- Request framing is checked before the core is called, and it checks exactly
the supplied suffix relation. -/
theorem requireTransparentRequest_ok_iff (request : TransparentRequest) :
    requireTransparentRequest request = .ok () ↔
      request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
        request.signatureWithHashType = request.signature.push request.hashTypeByte := by
  by_cases tag : request.hashType = (↑request.hashTypeByte.toNat : Int)
  · by_cases suffix : request.signatureWithHashType = request.signature.push request.hashTypeByte <;>
      simp [requireTransparentRequest, tag, suffix, Except.bind]
  · simp [requireTransparentRequest, tag, Except.bind]


/-- Transparent success retains both Script payload framing checks and shows
that the core was only invoked with the exact request target/context. -/
theorem transparentDigest_success_guards {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared} {request : TransparentRequest}
    {resolved : List Output} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (accepted : transparentDigest hash view prepared request resolved = .ok signature) :
    request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
      request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
        rawDigest hash view prepared (transparentContext request resolved) = .ok signature := by
  unfold transparentDigest at accepted
  cases framed : requireTransparentRequest request with
  | error error => simp [framed] at accepted
  | ok unit =>
      refine ⟨(requireTransparentRequest_ok_iff request).mp framed |>.1,
        (requireTransparentRequest_ok_iff request).mp framed |>.2, ?_⟩
      simpa [framed] using accepted
/-- The selected transparent target keeps both Script request identity and input
ordinal external to the hash-message fields. -/
theorem transparentContext_target (request : TransparentRequest) (resolved : List Output) :
    (transparentContext request resolved).target =
      .transparent request.inputIndex request.hashType := rfl

/-- The fixed shielded target always uses the same complete resolved vector. -/
theorem shieldedContext_previousOutputs (resolved : List Output) :
    (shieldedContext resolved).previousOutputs = spentOutputs resolved := rfl

/-- The locator succeeds exactly when the selected source role has its matching
signature field. -/
theorem shieldedUseAuthorization_ok_iff {view : Zcash.Transaction.V6.View} {use : ShieldedUse}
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
  | ironwoodAction index =>
      cases action : view.ironwood.actions[index]? with
      | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action]
      | some actionView =>
          cases tail : view.ironwood.tail with
          | none => simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail]
          | some tailView =>
              cases signature : tailView.actionSigs[index]? <;>
                simp [shieldedUseAuthorization, ShieldedAuthorizationAt, action, tail, signature]
  | ironwoodBinding =>
      cases tail : view.ironwood.tail <;>
        simp [shieldedUseAuthorization, ShieldedAuthorizationAt, tail]

/-- Success for a shielded use establishes both the selected authorization
field and the policy admission before entering the common V6 digest core. -/
private theorem shieldedUseDigest_success_guards
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {view : Zcash.Transaction.V6.View}
    {prepared : Prepared} {use : ShieldedUse} {resolved : List Output}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (accepted : shieldedUseDigest hash view prepared use resolved = .ok signature) :
    ∃ span, ShieldedAuthorizationAt view use span ∧ ShieldedUseAllowed view prepared use ∧
      rawDigest hash view prepared (shieldedContext resolved) = .ok signature := by
  cases located : shieldedUseAuthorization view use with
  | error error => simp [shieldedUseDigest, located] at accepted
  | ok span =>
      have selected : ShieldedAuthorizationAt view use span :=
        (shieldedUseAuthorization_ok_iff).mp located
      cases permitted : requireShieldedUseAllowed view prepared use with
      | error error => simp [shieldedUseDigest, located, permitted] at accepted
      | ok checked =>
          cases checked
          have real : RealShieldedUse view use := by
            cases use with
            | saplingSpend index =>
                rcases selected with ⟨spend, spendAt, signatureAt⟩
                exact ⟨spend, span, spendAt, signatureAt⟩
            | saplingBinding =>
                rcases selected with ⟨active, bindingAt⟩
                exact ⟨active, by simp [bindingAt]⟩
            | orchardAction index =>
                rcases selected with ⟨action, tail, actionAt, tailAt, signatureAt⟩
                exact ⟨action, tail, span, actionAt, tailAt, signatureAt⟩
            | orchardBinding =>
                rcases selected with ⟨tail, tailAt, bindingAt⟩
                exact ⟨tail, tailAt⟩
            | ironwoodAction index =>
                rcases selected with ⟨action, tail, actionAt, tailAt, signatureAt⟩
                exact ⟨action, tail, span, actionAt, tailAt, signatureAt⟩
            | ironwoodBinding =>
                rcases selected with ⟨tail, tailAt, bindingAt⟩
                exact ⟨tail, tailAt⟩
          have policy : Zcash.Transaction.SignatureDigest.V6.isCoinbase view = false ∨
              CoinbaseShieldedUseAllowed prepared use = true := by
            unfold requireShieldedUseAllowed at permitted
            cases coinbase : Zcash.Transaction.SignatureDigest.V6.isCoinbase view with
            | false => exact Or.inl rfl
            | true =>
                cases allowed : CoinbaseShieldedUseAllowed prepared use with
                | false => simp [coinbase, allowed] at permitted
                | true => exact Or.inr rfl
          refine ⟨span, selected, ⟨real, policy⟩, ?_⟩
          simpa [shieldedUseDigest, shieldedDigest, located, permitted] using accepted

/-- V6 keeps the physical Sapling authorization layout from the neutral V5
front. This derives the binding span directly from that front grammar without
assuming that the V6 common front satisfies the V5 version selector. -/
private theorem sapling_binding_signature_source
    {cursor next : Cursor} {view : Zcash.Transaction.V6.View} {signature : Span}
    (source : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (active : view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ [])
    (binding : view.sapling.bindingSig = some signature) :
    ∃ first last,
      BytesSpec Zcash.Pools.Sapling.WireV5.bindingSigBytes first signature last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  obtain ⟨_, _, middle, front, _, _, _⟩ := source
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit⟩ :=
    front.sapling_source
  have sourceAdvance := saplingSource.consumes
  rcases saplingSource with ⟨_, _, _, _, spends, outputs, tails⟩
  cases hSpends : view.sapling.spends with
  | nil =>
    cases hOutputs : view.sapling.outputs with
    | nil => simp [hSpends, hOutputs] at active
    | cons output outputs =>
      change view.common.sapling.spends = [] at hSpends
      change view.common.sapling.outputs = output :: outputs at hOutputs
      simp only [hSpends, hOutputs] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_left hSpends] at body
      rcases body with ⟨anchorNone, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩
  | cons spend spendTail =>
    cases hOutputs : view.sapling.outputs with
    | nil =>
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      change view.common.sapling.spends = spend :: spendTail at hSpends
      change view.common.sapling.outputs = [] at hOutputs
      change view.common.sapling.spends ≠ [] at nonempty
      simp only [hSpends, hOutputs] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩
    | cons output outputs =>
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      change view.common.sapling.spends = spend :: spendTail at hSpends
      change view.common.sapling.outputs = output :: outputs at hOutputs
      change view.common.sapling.spends ≠ [] at nonempty
      simp only [hSpends, hOutputs] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩

/-- Every public shielded use reads exactly one 64-byte authorization field
from the selected restricted V6 occurrence. The six cases keep Sapling,
Orchard, and Ironwood source identities separate. -/
private theorem shieldedAuthorizationAt_source {hash : V6Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {original view : Zcash.Transaction.V6.View}
    {transaction : Transaction} {use : ShieldedUse} {span : Span}
    (occurrence : V6BlockOccurrence hash raw block blockView transactionIndex original view transaction)
    (selected : ShieldedAuthorizationAt view use span) :
    ∃ first last, BytesSpec 64 first span last ∧
      first.bytes = raw ∧ first.limit = view.cursor.limit := by
  have exact := occurrence.v6_source
  have sourceBytes := occurrence.source_bytes
  cases use with
  | saplingSpend index =>
      obtain ⟨spend, spendAt, selectedAt⟩ := selected
      obtain ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart,
        signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire, spendBytes,
        proofBytes, signatureBytes, spendLimit, proofLimit, signatureLimit⟩ :=
        fields_sapling_spend_proof_signature occurrence.computed.exact
          (by change view.sapling.spends[index]? = some spend; exact spendAt)
      have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)
      subst signature
      exact ⟨signatureStart, signatureNext,
        by simpa [Zcash.Pools.Sapling.WireV5.spendAuthSigBytes] using signatureWire,
        signatureBytes.trans sourceBytes, signatureLimit⟩
  | saplingBinding =>
      obtain ⟨active, selectedAt⟩ := selected
      obtain ⟨first, last, source, sourceBytes', sourceLimit'⟩ :=
        sapling_binding_signature_source occurrence.computed.exact active selectedAt
      exact ⟨first, last, by simpa [Zcash.Pools.Sapling.WireV5.bindingSigBytes] using source,
        sourceBytes'.trans sourceBytes, sourceLimit'⟩
  | orchardAction index =>
      obtain ⟨action, tail, actionAt, tailAt, selectedAt⟩ := selected
      obtain ⟨middle, sourceTail, signature, actionFirst, actionLast, afterActions, signatureFirst,
        signatureLast, sourceTailAt, signatureAt, actionWire, tailWire, signatureWire, actionBytes,
        signatureBytes, actionLimit, signatureLimit, actionBeforeSignature, signatureUpper⟩ :=
        fields_orchard_action_signature_association occurrence.computed.exact
          (by change view.orchard.actions[index]? = some action; exact actionAt)
      have tailEq : sourceTail = tail := Option.some.inj (sourceTailAt.symm.trans tailAt)
      subst sourceTail
      have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)
      subst signature
      exact ⟨signatureFirst, signatureLast,
        by simpa [Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes] using signatureWire,
        signatureBytes.trans sourceBytes, signatureLimit⟩
  | orchardBinding =>
      obtain ⟨tail, tailAt, selectedAt⟩ := selected
      obtain ⟨first, last, source, sourceBytes', sourceLimit'⟩ :=
        fields_orchard_binding_signature occurrence.computed.exact
          (by change view.orchard.tail = some tail; exact tailAt)
      have selectedEq : tail.bindingSig = span := selectedAt
      subst span
      exact ⟨first, last,
        by simpa [Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes] using source,
        sourceBytes'.trans sourceBytes, sourceLimit'⟩
  | ironwoodAction index =>
      obtain ⟨action, tail, actionAt, tailAt, selectedAt⟩ := selected
      obtain ⟨sourceTail, signature, actionFirst, actionLast, afterActions, signatureFirst,
        signatureLast, sourceTailAt, signatureAt, actionWire, tailWire, signatureWire, actionBytes,
        signatureBytes, actionLimit, signatureLimit, actionLower, actionBeforeSignature,
        signatureUpper⟩ :=
        fields_ironwood_action_signature_association occurrence.computed.exact
          (by change view.ironwood.actions[index]? = some action; exact actionAt)
      have tailEq : sourceTail = tail := Option.some.inj (sourceTailAt.symm.trans tailAt)
      subst sourceTail
      have selectedEq : signature = span := Option.some.inj (signatureAt.symm.trans selectedAt)
      subst signature
      exact ⟨signatureFirst, signatureLast,
        by simpa [Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes] using signatureWire,
        signatureBytes.trans sourceBytes, signatureLimit⟩
  | ironwoodBinding =>
      obtain ⟨tail, tailAt, selectedAt⟩ := selected
      obtain ⟨first, last, source, sourceBytes', sourceLimit'⟩ :=
        fields_ironwood_binding_signature occurrence.computed.exact
          (by change view.ironwood.tail = some tail; exact tailAt)
      have selectedEq : tail.bindingSig = span := selectedAt
      subst span
      exact ⟨first, last,
        by simpa [Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes] using source,
        sourceBytes'.trans sourceBytes, sourceLimit'⟩


/-- The public transparent endpoint consumes the prepared vector returned for
its exact raw ordinal, not any hypothetical caller vector. -/
theorem preparedTransparentAtRaw_context {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {request : TransparentRequest} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
        transparentDigest hash view prepared request previous = .ok signature := by
  cases observed : preparedContextAtRaw sha hash raw state block receivedAt index with
  | error error => simp [preparedTransparentAtRaw, observed] at accepted
  | ok selected =>
      obtain ⟨view, prepared, previous⟩ := selected
      exact ⟨view, prepared, previous, rfl,
        by simpa [preparedTransparentAtRaw, observed] using accepted⟩

/-- The public shielded endpoint likewise consumes the actual preparation
vector and preserves a distinct selected source use. -/
theorem preparedShieldedUseAtRaw_context {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {use : ShieldedUse} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
        shieldedUseDigest hash view prepared use previous = .ok signature := by
  cases observed : preparedContextAtRaw sha hash raw state block receivedAt index with
  | error error => simp [preparedShieldedUseAtRaw, observed] at accepted
  | ok selected =>
      obtain ⟨view, prepared, previous⟩ := selected
      exact ⟨view, prepared, previous, rfl,
        by simpa [preparedShieldedUseAtRaw, observed] using accepted⟩

/-- Locating a shielded field starts from the same raw prepared occurrence, but
does not itself perform era, branch, or Script admission. -/
theorem preparedShieldedAuthorizationAtRaw_context {sha : LegacyHash} {hash : V6Hash}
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

/-- A successful locator has the exact raw prepared occurrence, its matching
source role, and a bounded 64-byte field readback. -/
theorem preparedShieldedAuthorizationAtRaw_spec {sha : LegacyHash} {hash : V6Hash}
    {raw : ByteArray} {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt index : Nat} {use : ShieldedUse} {span : Span}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span) :
    ∃ view prepared previous blockView transaction original first last,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6BlockOccurrence hash raw block blockView index original view transaction ∧
          ShieldedAuthorizationAt view use span ∧
            BytesSpec 64 first span last ∧ first.bytes = raw ∧ first.limit = view.cursor.limit := by
  obtain ⟨view, prepared, previous, context, located⟩ :=
    preparedShieldedAuthorizationAtRaw_context accepted
  have preparedSource := preparedContextAtRaw_spec invariant context
  obtain ⟨blockView, transaction, original, occurrence, prefixProof, preparation, branch, coinbase, ordinary⟩ :=
    preparedSource
  have useSource := (shieldedUseAuthorization_ok_iff).mp located
  obtain ⟨first, last, fieldSource, sourceBytes, sourceLimit⟩ :=
    shieldedAuthorizationAt_source occurrence useSource
  exact ⟨view, prepared, previous, blockView, transaction, original, first, last,
    preparedContextAtRaw_spec invariant context, occurrence,
    useSource, fieldSource, sourceBytes, sourceLimit⟩

/-- A successful public transparent endpoint yields the independently specified
V6 digest for its actual prepared context. Script provenance remains external:
it is not needed to establish the mathematical digest result. -/
theorem preparedTransparentAtRaw_semantics_with_context {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {request : TransparentRequest} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
            request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
              Zcash.Transaction.SignatureDigest.V6.LegalHashType request.hashType ∧
                Zcash.Transaction.SignatureDigest.V6.ContextValid view
                  (transparentContext request previous) ∧
                  Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                    (transparentContext request previous) signature := by
  obtain ⟨view, prepared, previous, context, signed⟩ := preparedTransparentAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant context
  obtain ⟨blockView, transaction, originalView, occurrence, prefixProof, preparation, branch, coinbase, ordinary⟩ :=
    original
  have framing := transparentDigest_success_guards signed
  have guarded := rawDigest_success_guards framing.2.2
  have semantic :=
    (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash
      (transparentContext request previous) occurrence.v6_source signature).mp guarded.2.2
  have legal : Zcash.Transaction.SignatureDigest.V6.LegalHashType request.hashType := by
    have valid := semantic.2.1
    simp only [Zcash.Transaction.SignatureDigest.V6.ContextValid, transparentContext, signingContext] at valid
    exact valid.2.2.2.1
  exact ⟨view, prepared, previous, context, ⟨blockView, transaction, originalView, occurrence, prefixProof, preparation,
    branch, coinbase, ordinary⟩, guarded.1, guarded.2.1, framing.1, framing.2.1, legal, semantic.2.1,
    semantic⟩

theorem preparedTransparentAtRaw_semantics {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {request : TransparentRequest} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
            request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
              Zcash.Transaction.SignatureDigest.V6.LegalHashType request.hashType ∧
                Zcash.Transaction.SignatureDigest.V6.ContextValid view (transparentContext request previous) ∧
                  Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                    (transparentContext request previous) signature := by
  obtain ⟨view, prepared, previous, _, source⟩ := preparedTransparentAtRaw_semantics_with_context invariant accepted
  exact ⟨view, prepared, previous, source⟩

/-- A successful public shielded endpoint retains the same actual source use
for its authorization locator and the independently specified common digest. -/
theorem preparedShieldedUseAtRaw_semantics_with_context {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {use : ShieldedUse} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous span first last,
      preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous) ∧
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          ShieldedUseAllowed view prepared use ∧
            preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span ∧
              ShieldedAuthorizationAt view use span ∧ BytesSpec 64 first span last ∧
                first.bytes = raw ∧ first.limit = view.cursor.limit ∧
                  Zcash.Transaction.SignatureDigest.V6.ContextValid view (shieldedContext previous) ∧
                    Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                      (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, context, signed⟩ := preparedShieldedUseAtRaw_context accepted
  have original := preparedContextAtRaw_spec invariant context
  obtain ⟨blockView, transaction, originalView, occurrence, prefixProof, preparation, branch, coinbase, ordinary⟩ :=
    original
  obtain ⟨span, selected, allowed, core⟩ := shieldedUseDigest_success_guards signed
  have localLocator : shieldedUseAuthorization view use = .ok span :=
    (shieldedUseAuthorization_ok_iff).mpr selected
  have locator : preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span := by
    simp [preparedShieldedAuthorizationAtRaw, context, localLocator]
  obtain ⟨first, last, fieldSource, sourceBytes, sourceLimit⟩ :=
    shieldedAuthorizationAt_source occurrence selected
  have guarded := rawDigest_success_guards core
  have semantic :=
    (Zcash.Transaction.SignatureDigest.V6.digest_independent_iff hash
      (shieldedContext previous) occurrence.v6_source signature).mp guarded.2.2
  exact ⟨view, prepared, previous, span, first, last, context,
    ⟨blockView, transaction, originalView, occurrence, prefixProof, preparation, branch, coinbase, ordinary⟩,
    guarded.1, guarded.2.1, allowed, locator, selected, fieldSource, sourceBytes, sourceLimit,
    semantic.2.1, semantic⟩

theorem preparedShieldedUseAtRaw_semantics {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {use : ShieldedUse} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous span first last,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
          ShieldedUseAllowed view prepared use ∧
            preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt index use = .ok span ∧
              ShieldedAuthorizationAt view use span ∧ BytesSpec 64 first span last ∧
                first.bytes = raw ∧ first.limit = view.cursor.limit ∧
                  Zcash.Transaction.SignatureDigest.V6.ContextValid view (shieldedContext previous) ∧
                    Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, span, first, last, _, source⟩ :=
    preparedShieldedUseAtRaw_semantics_with_context invariant accepted
  exact ⟨view, prepared, previous, span, first, last, source⟩

/-- A successful transparent endpoint is tied to the source-proved prepared
occurrence and exact request payload. Header, suffix, parent-output fidelity,
and Script correctness remain explicit external premises. -/
theorem preparedTransparentAtRaw_spec {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {check : TransparentScriptCheck} {request : TransparentRequest}
    {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (faithful : FaithfulTransparentRequest check raw index request)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        FaithfulTransparentRequest check raw index request ∧
          transparentDigest hash view prepared request previous = .ok signature := by
  obtain ⟨view, prepared, previous, context, signed⟩ := preparedTransparentAtRaw_context accepted
  exact ⟨view, prepared, previous, preparedContextAtRaw_spec invariant context, faithful, signed⟩

/-- A successful shielded use is attached to the same source-proved prepared
occurrence, exact role/span, policy-selected common context, and actual vector. -/
theorem preparedShieldedUseAtRaw_spec {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {use : ShieldedUse} {signature : Zcash.Transaction.SignatureDigest.V6.Signature}
    (invariant : StateInvariant state)
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index use = .ok signature) :
    ∃ view prepared previous,
      PreparedOriginalContext sha hash raw state block index view prepared previous ∧
        ShieldedUseAllowed view prepared use ∧
          (∃ span, ShieldedAuthorizationAt view use span) ∧
            shieldedUseDigest hash view prepared use previous = .ok signature := by
  obtain ⟨view, prepared, previous, context, signed⟩ := preparedShieldedUseAtRaw_context accepted
  have span : ∃ span, ShieldedAuthorizationAt view use span := by
    cases located : shieldedUseAuthorization view use with
    | error error => simp [shieldedUseDigest, located] at signed
    | ok span => exact ⟨span, (shieldedUseAuthorization_ok_iff).mp located⟩
  obtain ⟨span, actualUse⟩ := span
  have allowed : ShieldedUseAllowed view prepared use := by
    refine ⟨?_, ?_⟩
    · cases use with
      | saplingSpend index =>
          rcases actualUse with ⟨spend, signature⟩
          exact ⟨spend, ⟨span, signature⟩⟩
      | saplingBinding =>
          rcases actualUse with ⟨active, binding⟩
          exact ⟨active, by simp [binding]⟩
      | orchardAction index =>
          rcases actualUse with ⟨action, tail, signature⟩
          exact ⟨action, tail, ⟨span, signature⟩⟩
      | orchardBinding =>
          rcases actualUse with ⟨tail, tailAt, binding⟩
          exact ⟨tail, tailAt⟩
      | ironwoodAction index =>
          rcases actualUse with ⟨action, tail, signature⟩
          exact ⟨action, tail, ⟨span, signature⟩⟩
      | ironwoodBinding =>
          rcases actualUse with ⟨tail, tailAt, binding⟩
          exact ⟨tail, tailAt⟩
    · unfold shieldedUseDigest at signed
      cases located : shieldedUseAuthorization view use <;>
        simp [located] at signed
      cases coinbase : Zcash.Transaction.SignatureDigest.V6.isCoinbase view with
      | false => simp [coinbase]
      | true =>
          cases permitted : CoinbaseShieldedUseAllowed prepared use with
          | false => simp [requireShieldedUseAllowed, coinbase, permitted] at signed
          | true => exact Or.inr rfl
  exact ⟨view, prepared, previous, preparedContextAtRaw_spec invariant context, allowed, ⟨span, actualUse⟩,
    signed⟩

end Zcash.Validation.Historical.V6SignatureDigest
