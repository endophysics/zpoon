import Zcash.Validation.Historical.MixedBlockValidationProofs

namespace Downstream.MixedBlockCommitments

open Zcash.Encoding.Fields (Cursor)
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation

/-- A downstream caller supplies primitive interpretations and the existing
unrelated receipt provider, not transaction-identity or authorization-leaf
callbacks. Success of the exact original-byte endpoint retains the complete
mixed source construction and the actual selected header check. -/
theorem exact_bytes_source_and_header
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake state cursor receivedAt receipts = .ok result) :
    Source sha blake state cursor receivedAt result ∧
      result.checked.scope.commitments.transactionTree.root =
        result.checked.scope.commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected result.checked.scope.selected ∧
          HeaderSource blake result.checked := by
  have source := validateExact_success_source sha blake state cursor receivedAt receipts result accepted
  exact ⟨source, source.1.2.1, source.1.2.2.1, source.2.1⟩

end Downstream.MixedBlockCommitments
