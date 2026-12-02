import Zcash.Validation.Historical.V5ComputedProjectionProofs
import Zcash.Validation.Historical.V5PreparedEndpointProofs
import Zcash.Transaction.SignatureDigest.V5.RefinementProofs

namespace Downstream.Zip244

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V5
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5ComputedProjection
open Zcash.Validation.Historical.V5SignatureDigest

/-- A consumer of exact original V5 bytes obtains both independently computed
transaction digest roles and the source-bearing DTO without supplying either
role as a callback. -/
theorem exact_bytes_compute_roles (hash : Interpretation) (index : Nat) (cursor : Cursor)
    {transaction : Transaction} {view : Zcash.Transaction.V5.View}
    (computed : decodeExact hash index cursor = .ok (transaction, view)) :
    RawComputed hash index cursor transaction ∧
      transaction.hash = digestHash32 (Zcash.Transaction.Identity.V5.digest hash view).raw ∧
        transaction.authDigest = some
          (digestHash32 (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view).raw) := by
  exact ⟨decodeExact_success_rawComputed computed, decodeExact_success_roles computed⟩

/-- Input 1 in an ordinary original V5 occurrence. Neither the view nor
the previous outputs are supplied as assumptions. Only the script interpreter
can establish that the exact request and its suffix came from execution. -/
theorem transparent_from_prepared_bytes {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Signature} (scriptCheck : TransparentScriptCheck)
    (invariant : StateInvariant state) (ordinary : 0 < index) (atOne : request.inputIndex = 1)
    (accepted : preparedTransparentAtRaw hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous blockView transaction before after spent total spentCoinbase,
      V5BlockOccurrence hash raw block blockView index view transaction ∧
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent
        previous total spentCoinbase ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      (transparentContext request previous).target = .transparent 1 request.hashType ∧
      (∃ wireInput dtoInput output, view.inputs[1]? = some wireInput ∧
        transaction.inputs[1]? = some dtoInput ∧ previous[1]? = some output ∧
        dtoInput.point = wireInput.previousOutput) ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view (transparentContext request previous) signature ∧
      (FaithfulTransparentRequest scriptCheck view request →
        request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
        Zcash.Transaction.SignatureDigest.V5.LegalHashType (Int.ofNat request.hashTypeByte.toNat)) := by
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedTransparentAtRaw_context accepted
  obtain ⟨blockView, transaction, before, after, spent, total, spentCoinbase, occurrence, context, whole⟩ :=
    preparedContextAtRaw_ordinary invariant ordinary selected
  have policy := rawDigest_success_guards (by simpa [transparentDigest] using digest)
  have source := (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash
    (transparentContext request previous) occurrence.v5_source signature).mp policy.2.2
  have fits := source.2.1
  simp only [Zcash.Transaction.SignatureDigest.V5.ContextValid, transparentContext, signingContext, atOne] at fits
  have wireIn : 1 < view.inputs.length := fits.2.2.1
  have lengthAgreement := fits.2.2.2.2.1
  simp only [spentOutputs, List.length_map] at lengthAgreement
  have prevIn : 1 < previous.length := lengthAgreement.symm ▸ wireIn
  let wireInput := view.inputs[1]
  let output := previous[1]
  have wireAt : view.inputs[1]? = some wireInput := List.getElem?_eq_some_iff.mpr ⟨wireIn, rfl⟩
  have outputAt : previous[1]? = some output := List.getElem?_eq_some_iff.mpr ⟨prevIn, rfl⟩
  obtain ⟨dtoInput, _, dtoAt, _⟩ := occurrence.input_at wireAt
  have selectedAt := resolvedInputAt_of_whole whole dtoAt wireAt outputAt
  refine ⟨view, prepared, previous, blockView, transaction, before, after, spent, total, spentCoinbase,
    occurrence, context, whole, policy.1, policy.2.1, by simp [transparentContext, signingContext, atOne],
    ⟨wireInput, dtoInput, output, wireAt, dtoAt, outputAt, selectedAt.wire_binding.1⟩, source, ?_⟩
  intro faithful
  exact ⟨faithful_request_suffix faithful, faithful_request_hashType faithful ▸ fits.2.2.2.1⟩

/-- Sapling's indexed authorization use has one real source signature and
the same whole prepared vector as transparent signing. Any transparent inputs
stay in this vector; the spend ordinal never becomes a transparent input index.
The supplied predecessor DTOs and parent state are not authenticated here. -/
theorem shielded_from_prepared_bytes {hash : Interpretation} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index spendIndex : Nat}
    {signature : Signature} (invariant : StateInvariant state) (ordinary : 0 < index)
    (nonempty : ∀ transaction, block.transactions[index]? = some transaction → transaction.inputs ≠ [])
    (accepted : preparedShieldedUseAtRaw hash raw state block receivedAt index (.saplingSpend spendIndex) = .ok signature) :
    ∃ view prepared previous blockView transaction before after spent total spentCoinbase,
      V5BlockOccurrence hash raw block blockView index view transaction ∧
      PreparedContextAt state block prepared index transaction before after previous ∧
      WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent
        previous total spentCoinbase ∧
      RealShieldedUse view (.saplingSpend spendIndex) ∧ previous ≠ [] ∧
      Zcash.Transaction.SignatureDigest.V5.DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, selected, digest⟩ := preparedShieldedUseAtRaw_context accepted
  obtain ⟨blockView, transaction, before, after, spent, total, spentCoinbase, occurrence, context, whole⟩ :=
    preparedContextAtRaw_ordinary invariant ordinary selected
  cases hasSpend : view.sapling.spends[spendIndex]? with
  | none => simp [shieldedUseDigest, hasSpend] at digest
  | some spend =>
    obtain ⟨_, spendSignature, _, _, _, _, _, _, _, signatureAt, _, _, _⟩ :=
      occurrence.sapling_spend_signature_source hasSpend
    have policy := rawDigest_success_guards (by
      simpa [shieldedUseDigest, hasSpend, signatureAt, shieldedDigest] using digest)
    have source := (Zcash.Transaction.SignatureDigest.V5.digest_independent_iff hash
      (shieldedContext previous) occurrence.v5_source signature).mp policy.2.2
    refine ⟨view, prepared, previous, blockView, transaction, before, after, spent, total, spentCoinbase,
      occurrence, context, whole, ⟨spend, spendSignature, hasSpend, signatureAt⟩, ?_, source⟩
    intro empty
    have resolved := whole.resolution
    rw [empty] at resolved
    generalize inputList : transaction.inputs = inputs at resolved
    cases resolved
    exact nonempty transaction occurrence.projected inputList

end Downstream.Zip244
