module

public import Zcash.Transaction.Digest.V6.StagedProofs
public import Zcash.Validation.Historical.V6PreparedSigningStaged
public import Zcash.Validation.Historical.V6PreparedContextProofs
public import Zcash.Validation.Historical.V6SignatureDigestProofs

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest.Staged
open Zcash.Encoding.Fields

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Functor.map Except.map Except.mapError

/-- Even equal computed shielded digests do not collapse source roles. -/
theorem shielded_scope_injective (job occurrence : Nat) {left right : ShieldedUse}
    (same : requestScope job occurrence (.shielded left) = requestScope job occurrence (.shielded right)) :
    left = right := by
  have ids := congrArg Digest.V5.Staged.Scope.signingRequest same
  cases left <;> cases right <;>
    simp [requestScope, shieldedCoordinate, Digest.V6.Staged.scope] at ids ⊢ <;> omega

/-- The selected request identities differ even at the same input ordinal. -/
theorem transparent_scope_injective_id (job occurrence : Nat) {left right : TransparentRequest}
    (same : requestScope job occurrence (.transparent left) = requestScope job occurrence (.transparent right)) :
    left.requestId = right.requestId := by
  have ids := congrArg Digest.V5.Staged.Scope.signingRequest same
  simp [requestScope, Digest.V6.Staged.scope] at ids
  omega

private theorem runPlan_truthful (hash : V6Hash) (exchange : List Request → List Reply)
    (truth : ∀ batch, Batch.Truthful hash batch (exchange batch)) (plan : Plan) (limit : Nat)
    (fits : Digest.V5.Staged.WithinLimit plan.tree limit) :
    runPlanM (m := Id) exchange plan limit = .ok (⟨plan.tree.eval hash⟩, plan.authorization) := by
  unfold runPlanM
  rw [Digest.V5.Staged.run_truthful hash exchange truth _ _ fits]
  rfl

/-- Actual source/preparation and use selection produce a checked finite plan.
Under truthful associated replies and sufficient limits its digest is exactly
pure evaluation of that plan and it retains the same authorization span. -/
theorem prepared_truthful (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence limit : Nat) (use : Use)
    (exchange : List Request → List Reply) (truth : ∀ batch, Batch.Truthful hash batch (exchange batch))
    {plan : Plan} (accepted : planAtRaw sha hash raw state block receivedAt job occurrence use = .ok plan)
    (fits : Digest.V5.Staged.WithinLimit plan.tree limit) :
    preparedAtRawM (m := Id) exchange limit sha hash raw state block receivedAt job occurrence use =
      .ok (⟨plan.tree.eval hash⟩, plan.authorization) := by
  unfold preparedAtRawM
  rw [accepted]
  exact runPlan_truthful hash exchange truth plan limit fits

/-- The successful staged plan uses exactly the pure prepared signing endpoint,
including the separately located span for a shielded authorization use. -/
theorem prepared_truthful_matches_pure (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence limit : Nat) (use : Use)
    (exchange : List Request → List Reply) (truth : ∀ batch, Batch.Truthful hash batch (exchange batch))
    {plan : Plan} (accepted : planAtRaw sha hash raw state block receivedAt job occurrence use = .ok plan)
    (fits : Digest.V5.Staged.WithinLimit plan.tree limit) :
    ∃ digest,
      preparedAtRawM (m := Id) exchange limit sha hash raw state block receivedAt job occurrence use =
        .ok (digest, plan.authorization) ∧
      match use with
      | .transparent request =>
        preparedTransparentAtRaw sha hash raw state block receivedAt occurrence request = .ok digest ∧
          plan.authorization = none
      | .shielded role =>
        preparedShieldedUseAtRaw sha hash raw state block receivedAt occurrence role = .ok digest ∧
          ∃ span, preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt occurrence role =
            .ok span ∧ plan.authorization = some span := by
  refine ⟨⟨plan.tree.eval hash⟩, prepared_truthful sha hash raw state block receivedAt job occurrence limit
    use exchange truth accepted fits, ?_⟩
  cases context : preparedContextAtRaw sha hash raw state block receivedAt occurrence with
  | error reason => simp [planAtRaw, context] at accepted
  | ok triple =>
    obtain ⟨view, prepared, previous⟩ := triple
    obtain ⟨_, _, _, _, _, _, era, branch, _⟩ := preparedContextAtRaw_source context
    have eraOk := (v6EraAllowed_iff prepared).mpr era
    have branchOk := (v6BranchAgrees_iff view prepared).mpr branch
    cases use with
    | transparent request =>
      cases requestOk : requireTransparentRequest request with
      | error reason => simp [planAtRaw, context, requestOk] at accepted
      | ok checked =>
        cases checked
        cases tree : SignatureDigest.V6.tree view (transparentContext request previous) with
        | error reason => simp [planAtRaw, context, requestOk, tree] at accepted
        | ok node =>
          simp [planAtRaw, context, requestOk, tree] at accepted
          subst plan
          simp [preparedTransparentAtRaw, transparentDigest, rawDigest, SignatureDigest.V6.digest,
            context, requestOk, tree, eraOk, branchOk]
    | shielded role =>
      cases located : shieldedUseAuthorization view role with
      | error reason => simp [planAtRaw, context, located] at accepted
      | ok span =>
        cases allowed : requireShieldedUseAllowed view prepared role with
        | error reason => simp [planAtRaw, context, located, allowed] at accepted
        | ok checked =>
          cases checked
          cases tree : SignatureDigest.V6.tree view (shieldedContext previous) with
          | error reason => simp [planAtRaw, context, located, allowed, tree] at accepted
          | ok node =>
            simp [planAtRaw, context, located, allowed, tree] at accepted
            subst plan
            simp [preparedShieldedUseAtRaw, preparedShieldedAuthorizationAtRaw, shieldedUseDigest,
              shieldedDigest, rawDigest, SignatureDigest.V6.digest, context, located, allowed, tree, eraOk, branchOk]

/-- With a parent-state invariant, truthful bounded staged signing composes
the actual pure endpoint result to the independent V6 source-and-tree
semantics. Preparation may already have performed its separate DTO hashes. -/
theorem prepared_truthful_semantics (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence limit : Nat) (use : Use)
    (exchange : List Request → List Reply) (truth : ∀ batch, Batch.Truthful hash batch (exchange batch))
    (invariant : StateInvariant state) {plan : Plan}
    (accepted : planAtRaw sha hash raw state block receivedAt job occurrence use = .ok plan)
    (fits : Digest.V5.Staged.WithinLimit plan.tree limit) :
    ∃ digest,
      preparedAtRawM (m := Id) exchange limit sha hash raw state block receivedAt job occurrence use =
        .ok (digest, plan.authorization) ∧
      match use with
      | .transparent request =>
          ∃ view prepared previous,
            PreparedOriginalContext sha hash raw state block occurrence view prepared previous ∧
              V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
                request.hashType = Int.ofNat request.hashTypeByte.toNat ∧
                  request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
                    Zcash.Transaction.SignatureDigest.V6.LegalHashType request.hashType ∧
                      Zcash.Transaction.SignatureDigest.V6.ContextValid view
                        (transparentContext request previous) ∧
                        Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                          (transparentContext request previous) digest ∧
                          plan.authorization = none
      | .shielded role =>
          ∃ view prepared previous span first last,
            PreparedOriginalContext sha hash raw state block occurrence view prepared previous ∧
              V6EraAllowed prepared ∧ V6BranchAgreement view prepared ∧
                ShieldedUseAllowed view prepared role ∧
                  preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt occurrence role = .ok span ∧
                    ShieldedAuthorizationAt view role span ∧ BytesSpec 64 first span last ∧
                      first.bytes = raw ∧ first.limit = view.cursor.limit ∧
                        Zcash.Transaction.SignatureDigest.V6.ContextValid view (shieldedContext previous) ∧
                          Zcash.Transaction.SignatureDigest.V6.DigestSpec hash view
                            (shieldedContext previous) digest ∧
                            plan.authorization = some span := by
  obtain ⟨digest, staged, pure⟩ :=
    prepared_truthful_matches_pure sha hash raw state block receivedAt job occurrence limit use exchange truth
      accepted fits
  refine ⟨digest, staged, ?_⟩
  cases use with
  | transparent request =>
      obtain ⟨view, prepared, previous, original, era, branch, tag, suffix, legal, valid, semantic⟩ :=
        preparedTransparentAtRaw_semantics invariant pure.1
      exact ⟨view, prepared, previous, original, era, branch, tag, suffix, legal, valid, semantic, pure.2⟩
  | shielded role =>
      obtain ⟨selectedSpan, selectedLocator, planAuthorization⟩ := pure.2
      obtain ⟨view, prepared, previous, span, first, last, original, era, branch, allowed, locator, selected,
        fieldSource, sourceBytes, sourceLimit, valid, semantic⟩ :=
        preparedShieldedUseAtRaw_semantics invariant pure.1
      have sameSpan : span = selectedSpan := Except.ok.inj (locator.symm.trans selectedLocator)
      cases sameSpan
      exact ⟨view, prepared, previous, selectedSpan, first, last, original, era, branch, allowed, locator, selected,
        fieldSource, sourceBytes, sourceLimit, valid, semantic, planAuthorization⟩

/-- Preparatory refusals cannot release the dependent signing schedule. Hashes
needed by the selected and prefix DTOs are outside this exchange. -/
theorem no_signing_after_preparation_refusal [Monad m] (exchange : List Request → m (List Reply))
    (limit : Nat) (sha : LegacyHash) (hash : V6Hash) (raw : ByteArray) (state : State)
    (block : Zcash.Primitives.Historical.Block) (receivedAt job occurrence : Nat) (use : Use)
    {reason : Error} (refused : planAtRaw sha hash raw state block receivedAt job occurrence use = .error reason) :
    preparedAtRawM exchange limit sha hash raw state block receivedAt job occurrence use =
      pure (.error (.context reason)) := by
  unfold preparedAtRawM
  rw [refused]

end Zcash.Validation.Historical.V6SignatureDigest.Staged
