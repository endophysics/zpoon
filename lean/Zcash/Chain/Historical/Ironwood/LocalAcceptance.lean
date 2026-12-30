import Zcash.Chain.Historical.Ironwood.LocalRetained
import Zcash.Chain.Historical.Ironwood.LocalInstalled
import Zcash.Validation.Historical.Ironwood.LocalDecision

/-! Concrete original-byte historical and retained acceptance. The ordinary
module-system worker orchestration takes the checker as an explicit parameter;
this opt-in entry fixes the very same checker as the linked executable roots. -/

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Encoding.Fields Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger

/-- The selected receipt schedule suffices for accounting the actual installed
balances and fee total, with no premise on the retired native proof call. -/
theorem Finished.Source.ledgerDelta {check mode keys sha hash before cursor receivedAt} {out : Finished check}
    (source : out.Source mode keys sha hash before cursor receivedAt) (prior : StateInvariant before) :
    SourceLedgerDelta before out.result.commitments.projection.block out.result.prepared.feeTotal out.result.after := by
  have prepared := source.preparation
  have transactions := prepareBlock_success_transactions _ _ _ _ source.prepareBlock
  have folded := source.fold prior
  exact ledgerDelta_of_balances prepared.admission folded
    (installedBalances_of_completion prepared.binding prepared.admission
      (fun tx member => transactions tx (prepared.binding.2.1.symm ▸ member)) folded source.transition)

/-- The runtime boundary is granular: provider meanings for the selected
receipt vector, and the signature-call representation for exactly this site.
There is no aggregate/native-proof premise in `SignedByResidual`. -/
def LocalAuthorization.Site.SignedByResidual {check scope} (site : LocalAuthorization.Site check scope)
    (primitives : HistoricalPrimitives) (context : NativeBlockContext) (algorithms : ActionAuthorization.Algorithms) : Prop :=
  ∀ receipt, let job := MixedBlockValidation.residualActionJob scope.prepared.era site.source.job
    SourceNativeJob primitives context job receipt → site.Signatures algorithms

/-- Bind native SpendAuth and Binding semantics to the exact original checked
proof occurrence. The residual receipt cannot authorize another transaction
or substitute a proof. Provider truth is not inferred from attachment. -/
theorem Finished.Source.actionSignatures {check keys sha hash before raw receivedAt}
    {out : Finished check} (source : out.Source .localOnly keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (site : LocalAuthorization.Site check out.result.checked.scope)
    (primitives : HistoricalPrimitives) (algorithms : ActionAuthorization.Algorithms)
    (meaning : ExactNativeMeanings primitives
      (nextNativeContext raw before out.result.commitments.projection.block out.result.prepared.era)
      out.result.prepared ((MixedBlockValidation.ReceiptMode.actionLocal keys.isSome).jobs out.result.checked.scope)
      out.result.receipts)
    (adapter : site.SignedByResidual primitives
      (nextNativeContext raw before out.result.commitments.projection.block out.result.prepared.era) algorithms) :
    site.Signatures algorithms := by
  obtain ⟨receipt, owning, _⟩ := site.residualReceipt keys.isSome source.residual
  exact adapter receipt (ActionAuthorization.exact_native_meaning_at meaning owning)

end Zcash.Validation.Historical.Ironwood

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood

/-- This is the concrete specialization used by the linked historical
branch actor in `--local-ironwood` (with optional local Sapling keys). -/
def validateWithLocalIronwoodM [Monad m] (keys : Option SaplingGroth16.Keys) (backend : Backend m)
    (script : ScriptLocal.Profile := {}) (localSprout : Bool := false) : Checker m :=
  validateLocalProofsM LocalDecision.check .localOnly keys backend script localSprout

/-- A successful staged branch check returns a proof inventory on the exact
candidate it can install. Staged primitive semantics and the resource domain
are explicit; no native Action proof interpretation occurs in the result. -/
theorem validateWithLocalIronwoodM_source {p backend keys script localSprout c x}
    {ok : Checked c x} (contracts : LocalProofExchanges p backend)
    (success : validateWithLocalIronwoodM keys backend script localSprout c x = .ok ok) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      (ok.localAction = same ▸ (out.action.map (⟨LocalDecision.check, ·⟩))) ∧
      out.Source .localOnly keys p.sha p.blake c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt :=
  validateLocalProofsM_source contracts success

end Zcash.Chain.Historical.Branch

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood

/-- The actual retained publication returns the exact selected replacement,
its checked local proof evidence and the greatest-work result within the
policy's eligible retained comparison set. -/
theorem publishLocalIronwood {p keys backend script localSprout s ticketKey}
    (contracts : LocalProofExchanges p backend)
    (before : RetainedProofs p LocalDecision.check .localOnly keys s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .localOnly keys tip.path)
    (done : (publish (validateWithLocalIronwoodM keys backend script localSprout) s ticketKey).status = .published) :
    let next := (publish (validateWithLocalIronwoodM keys backend script localSprout) s ticketKey).book.current.active
    RetainedProofs p LocalDecision.check .localOnly keys next ∧
      ∃ tip base fresh, ticketKey = ticket s tip ∧ Greatest s.tips s.limits s.current.active tip ∧ Matches next tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh next ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .localOnly keys edge :=
  publishLocalProofs contracts before contenders done

end Zcash.Chain.Historical.Selection
