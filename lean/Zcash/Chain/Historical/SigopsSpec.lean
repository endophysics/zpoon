module

public import Zcash.Validation.Historical.SigopsSpec
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.PoolEffectsSpec
public import Zcash.Validation.Historical.UtxoOriginalSpec

@[expose] public section

namespace Zcash.Validation.Historical.Sigops

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Types
open MixedBlockValidation (Accepted)

/-- The count certificate does not interpret any native result. Even the
previous-output operand is tied to the same successful preparation fold. -/
structure BlockSource (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (state : State) (raw : ByteArray) (receivedAt : Nat) (accepted : Accepted) (plan : Plan) : Prop where
  mixed : MixedBlockValidation.Source sha hash state ⟨raw, 0, raw.size⟩ receivedAt accepted
  exact : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ accepted.commitments.projection.view
    ⟨raw, raw.size, raw.size⟩
  ordered : PoolEffects.SourcePreparedComposition state accepted.commitments.projection.block accepted.prepared
  original : ∀ i tx, accepted.commitments.projection.block.transactions[i]? = some tx →
    ∃ view, UtxoProvenance.OriginalTransaction sha hash raw accepted.commitments.projection.view i view tx
  inventory : Inventory raw accepted.commitments.projection.view.transactions accepted.prepared.scriptContexts plan
  replies : Replies plan accepted.receipts
  consumed : accepted.completion.sigops = plan.total
  limit : plan.total ≤ maxBlockSigops

end Zcash.Validation.Historical.Sigops
