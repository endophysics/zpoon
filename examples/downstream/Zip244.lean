module

public import Zcash.Validation.Historical.V5ComputedProjectionProofs
public import Zcash.Validation.Historical.V5PreparedEndpointProofs

public section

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

/-- The selected nonzero transparent input has a checked ordered output. If
the outpoint is absent from the supplied parent, the output's amount and
outer script come from its exact earlier occurrence in the original block.
Only the Script interpreter establishes provenance of the signature request. -/
theorem transparent_from_prepared_bytes {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat} {request : TransparentRequest}
    {signature : Signature} (scriptCheck : TransparentScriptCheck)
    (invariant : StateInvariant state) (ordinary : 0 < index) (atOne : request.inputIndex = 1)
    (accepted : preparedTransparentAtRaw sha hash raw state block receivedAt index request = .ok signature) :
    ∃ view prepared previous blockView transaction, ∃ (input : TxInput) (output : Output),
      V5BlockOccurrence hash raw block blockView index view transaction ∧
      V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      transaction.inputs[1]? = some input ∧ previous[1]? = some output ∧
      DigestSpec hash view (transparentContext request previous) signature ∧
      (FaithfulTransparentRequest scriptCheck view request →
        request.signatureWithHashType = request.signature.push request.hashTypeByte ∧
        LegalHashType (Int.ofNat request.hashTypeByte.toNat)) ∧
      (state.utxos[input.point]? = none →
        ∃ j < index, OriginalOutputAt sha hash raw blockView block j input.point output) := by
  obtain ⟨view, prepared, previous, context, era, branch, source, faithful⟩ :=
    preparedTransparentAtRaw_spec invariant accepted
  obtain ⟨blockView, transaction, occurrence, _, _, _, resolved⟩ := context
  obtain ⟨_, _, _, _, _, _, _, originals⟩ := resolved ordinary
  have fits := source.2.1
  simp only [ContextValid, transparentContext, signingContext, atOne] at fits
  have wireIn : 1 < view.inputs.length := fits.2.2.1
  have lengthAgreement := fits.2.2.2.2.1
  simp only [spentOutputs, List.length_map] at lengthAgreement
  have prevIn : 1 < previous.length := lengthAgreement.symm ▸ wireIn
  let output := previous[1]
  have outputAt : previous[1]? = some output := List.getElem?_eq_some_iff.mpr ⟨prevIn, rfl⟩
  obtain ⟨input, inputAt, attributed⟩ := originals 1 output outputAt
  refine ⟨view, prepared, previous, blockView, transaction, input, output,
    occurrence, era, branch, inputAt, outputAt, source, faithful scriptCheck, ?_⟩
  intro absent
  rcases attributed with ⟨coin, lookup, _⟩ | predecessor
  · rw [absent] at lookup
    contradiction
  · exact predecessor

/-- Sapling binding (including output-only bundles) uses the ordinary
transaction's entire ordered vector, or the empty coinbase context. These
conclusions are conditional on success and the supplied state invariant,
not on accepted ancestry or cryptographic authorization. -/
theorem shielded_from_prepared_bytes {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray} {state : State}
    {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {signature : Signature} (invariant : StateInvariant state) (ordinary : 0 < index)
    (nonempty : ∀ transaction, block.transactions[index]? = some transaction → transaction.inputs ≠ [])
    (accepted : preparedShieldedUseAtRaw sha hash raw state block receivedAt index .saplingBinding = .ok signature) :
    ∃ view prepared previous, PreparedOriginalContext sha hash raw state block index view prepared previous ∧
      RealShieldedUse view .saplingBinding ∧ previous ≠ [] ∧
      DigestSpec hash view (shieldedContext previous) signature := by
  obtain ⟨view, prepared, previous, original, _, _, use, source⟩ :=
    preparedShieldedUseAtRaw_spec invariant accepted
  have context := original
  obtain ⟨_, transaction, occurrence, _, _, _, resolved⟩ := context
  obtain ⟨_, _, _, _, _, _, whole, _⟩ := resolved ordinary
  refine ⟨view, prepared, previous, original, use, ?_, source⟩
  intro empty
  have actual := whole.resolution
  rw [empty] at actual
  generalize inputList : transaction.inputs = inputs at actual
  cases actual
  exact nonempty transaction occurrence.projected inputList

/-- The source-bound adapter locates the requested Orchard authorization
field. Reading its original bytes does not verify the signature or put an
action index into the common ZIP 244 digest. -/
def orchardActionAuthorizationBytes (sha : LegacyHash) (hash : V5Hash) (raw : ByteArray)
    (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt transactionIndex actionIndex : Nat) :
    Except Zcash.Validation.Historical.V5SignatureDigest.Error ByteArray :=
  (preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt transactionIndex
    (.orchardAction actionIndex)).map (·.extract raw)

/-- A successful Orchard authorization-byte request for any action ordinal
comes from that ordinal's exact 64-byte field in the selected original
transaction. No action lookup or field equality is supplied by the caller. -/
theorem orchard_action_authorization_from_prepared_bytes {sha : LegacyHash} {hash : V5Hash}
    {raw : ByteArray} {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt transactionIndex actionIndex : Nat} {bytes : ByteArray}
    (accepted : orchardActionAuthorizationBytes sha hash raw state block receivedAt transactionIndex
      actionIndex = .ok bytes) :
    ∃ view prepared previous blockView transaction first last span,
      preparedContextAtRaw sha hash raw state block receivedAt transactionIndex =
        .ok (view, prepared, previous) ∧
        V5BlockOccurrence hash raw block blockView transactionIndex view transaction ∧
          OriginalPrefix sha hash raw blockView block transactionIndex ∧
            ShieldedAuthorizationAt view (.orchardAction actionIndex) span ∧
              Zcash.Encoding.Fields.BytesSpec 64 first span last ∧
                first.bytes = raw ∧ first.limit = raw.size ∧
                  span.Within view.span ∧ span.ValidFor raw ∧ span.length = 64 ∧
                    bytes = raw.extract first.position last.position := by
  cases located : preparedShieldedAuthorizationAtRaw sha hash raw state block receivedAt
      transactionIndex (.orchardAction actionIndex) with
  | error error =>
    simp only [orchardActionAuthorizationBytes, located, Except.map] at accepted
    cases accepted
  | ok span =>
    simp only [orchardActionAuthorizationBytes, located, Except.map, Except.ok.injEq] at accepted
    obtain ⟨view, prepared, previous, blockView, transaction, first, last, context, occurrence,
      original, selected, source, sourceBytes, sourceLimit, within, valid, length, readback⟩ :=
      preparedShieldedAuthorizationAtRaw_spec located
    exact ⟨view, prepared, previous, blockView, transaction, first, last, span, context, occurrence,
      original, selected, source, sourceBytes, sourceLimit, within, valid, length,
      accepted.symm.trans readback⟩

end Downstream.Zip244
