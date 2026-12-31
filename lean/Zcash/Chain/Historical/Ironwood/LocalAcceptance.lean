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
    (site : LocalAuthorization.Site check out.result.checked.scope) (modern : site.source.revision = .postNu63)
    (primitives : HistoricalPrimitives) (algorithms : ActionAuthorization.Algorithms)
    (meaning : ExactNativeMeanings primitives
      (nextNativeContext raw before out.result.commitments.projection.block out.result.prepared.era)
      out.result.prepared ((MixedBlockValidation.ReceiptMode.actionLocal keys.isSome).jobs out.result.checked.scope)
      out.result.receipts)
    (adapter : site.SignedByResidual primitives
      (nextNativeContext raw before out.result.commitments.projection.block out.result.prepared.era) algorithms) :
    site.Signatures algorithms := by
  obtain ⟨receipt, owning, _⟩ := site.residualReceipt keys.isSome modern source.residual
  exact adapter receipt (ActionAuthorization.exact_native_meaning_at meaning owning)

/-- Full checked authorization of every covered site in this exact
completion, together with the absence of both corresponding native roles. -/
def Finished.FullActions (out : Finished LocalDecision.check) (raw : ByteArray)
    (keys : Option SaplingGroth16.Keys) : Prop :=
  let scope := out.result.checked.scope
  let jobs := (MixedBlockValidation.ReceiptMode.actionFull keys.isSome).jobs scope
  ∃ inventory, out.action = some inventory ∧ inventory.fullCoverage = true ∧ ∀ site ∈ inventory.val,
    site.source.Original out.result.prepared out.result.commitments.projection raw ∧
    ActionAuthorization.SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan ∧
    Zcash.Primitives.Ironwood.Selected.Accepted (input site.source site.plan) ∧
    ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan ∧
    site.source.job ∉ jobs ∧ MixedBlockValidation.actionSignatureJob site.source.job ∉ jobs

theorem Finished.Source.authorizedActions {keys sha hash before raw receivedAt}
    {out : Finished LocalDecision.check}
    (source : out.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) : out.FullActions raw keys := by
  obtain ⟨inventory, found, ran⟩ := source.action
  obtain ⟨coverage, full⟩ := LocalAuthorization.runFor_policy (full := true) ran
  have fold := source.fold parent
  exact ⟨inventory, found, coverage, fun site member =>
    ⟨site.original source.preparation source.prepareBlock fold, site.inputs source.preparation, site.formal,
      site.localVerification (full rfl site member),
      site.noNativeAuthorization keys.isSome source.preparation.binding.2.2.2⟩⟩

/-- At the original covered-job ordinal in the installed result, the proof
reader accepts the original span at its selected revision and the same plan
passes all physical SpendAuth checks and Binding. No extraction is asserted. -/
theorem Finished.Source.selectedAuthorizationAt {keys sha hash before raw receivedAt}
    {out : Finished LocalDecision.check}
    (source : out.Source .fullLocal keys sha hash before ⟨raw, 0, raw.size⟩ receivedAt)
    (parent : StateInvariant before) {i : Nat} {job : Job}
    (atJob : (LocalAuthorization.jobs out.result.checked.scope)[i]? = some job) :
    let dispatched := (MixedBlockValidation.ReceiptMode.actionFull keys.isSome).jobs out.result.checked.scope
    ∃ inventory site, out.action = some inventory ∧ inventory.val[i]? = some site ∧ site.source.job = job ∧
      site.source.Original out.result.prepared out.result.commitments.projection raw ∧
      ActionAuthorization.SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash site.source site.plan ∧
      Zcash.Primitives.Ironwood.Selected.Supported (input site.source site.plan) ∧
      Zcash.Primitives.Ironwood.Selected.Accepted (input site.source site.plan) ∧
      ActionAuthorization.Verification (RedPallas.algorithms LocalDecision.aggregate) site.source site.plan ∧
      job ∉ dispatched ∧ MixedBlockValidation.actionSignatureJob job ∉ dispatched := by
  obtain ⟨inventory, site, returned, indexed, owner, full, original, plan, noProof, noSignatures⟩ :=
    source.fullActionAt parent atJob
  exact ⟨inventory, site, returned, indexed, owner, original, plan, site.supported, site.formal,
    site.localVerification full, noProof, noSignatures⟩

/-- The selected staged historical finisher retains its complete result,
including residual checks and the fixed tree interpretations. -/
theorem historicalLocalIronwood_completed {mode keys sha hash sinsemilla pedersen before cursor time scope receipts sprout
    blake notes sapling job noteJob}
    {history : Zcash.Commitments.History.HashCall → Blake2b256.Batch.Request →
      Except HistoryStaged.Error (List Blake2b256.Batch.Reply)}
    {out : Finished LocalDecision.check}
    (original : MixedBlockValidation.PreparedSource sha hash before cursor time scope)
    (prepared : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (bt : ∀ requests, Blake2b256.Batch.Truthful hash requests (blake requests))
    (ht : ∀ call request replies, history call request = .ok replies →
      Blake2b256.Batch.Truthful hash [request] replies)
    (nt : NoteTreeStaged.Truthful sinsemilla notes) (st : SaplingTreeStaged.Truthful pedersen sapling)
    (done : finishLocalProofsM (m := Id) LocalDecision.check mode keys blake history notes sapling
      job noteJob scope receipts sprout = .ok out) :
    out.Completed mode keys sha hash sinsemilla pedersen before cursor time :=
  finishLocalProofs_completed original prepared (finishLocalProofsM_success_truthful blake bt history ht notes nt sapling st done)

theorem historicalLocalIronwood_source {keys sha hash sinsemilla pedersen before cursor time scope receipts sprout
    blake notes sapling job noteJob}
    {history : Zcash.Commitments.History.HashCall → Blake2b256.Batch.Request →
      Except HistoryStaged.Error (List Blake2b256.Batch.Reply)}
    {out : Finished LocalDecision.check}
    (original : MixedBlockValidation.PreparedSource sha hash before cursor time scope)
    (prepared : prepareBlock before scope.commitments.projection.block time = .ok scope.prepared)
    (bt : ∀ requests, Blake2b256.Batch.Truthful hash requests (blake requests))
    (ht : ∀ call request replies, history call request = .ok replies →
      Blake2b256.Batch.Truthful hash [request] replies)
    (nt : NoteTreeStaged.Truthful sinsemilla notes) (st : SaplingTreeStaged.Truthful pedersen sapling)
    (done : finishLocalProofsM (m := Id) LocalDecision.check .localOnly keys blake history notes sapling
      job noteJob scope receipts sprout = .ok out) :
    out.Source .localOnly keys sha hash before cursor time ∧
      ∃ inventory, out.action = some inventory ∧
        ∀ site ∈ inventory.val, (input site.source site.plan).Accepted Zcash.Primitives.Ironwood.postNu63 := by
  have source := (historicalLocalIronwood_completed original prepared bt ht nt st done).source
  obtain ⟨inventory, found, ran⟩ := source.actionPresent (by decide)
  have proofOnly := (LocalAuthorization.runFor_policy (full := false) ran).1
  exact ⟨source, inventory, found, fun site member => site.formalPostNu63 (inventory.modern proofOnly member)⟩

end Zcash.Validation.Historical.Ironwood

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood

/-- This is the concrete specialization used by the linked historical
branch actor in `--local-ironwood` (with optional local Sapling keys). -/
def validateWithLocalIronwoodM [Monad m] (keys : Option SaplingGroth16.Keys) (backend : Backend m)
    (script : ScriptLocal.Profile := {}) (localSprout : Bool := false) : Checker m :=
  validateLocalProofsM LocalDecision.check .localOnly keys backend script localSprout

/-- Use the same concrete checker and local RedPallas validation, with no
native proof or signature authorization jobs for covered occurrences. -/
def validateWithLocalAuthorizationM [Monad m] (keys : Option SaplingGroth16.Keys) (backend : Backend m)
    (script : ScriptLocal.Profile := {}) (localSprout : Bool := false) : Checker m :=
  validateLocalProofsM LocalDecision.check .fullLocal keys backend script localSprout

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

/-- Both local inventories and the receipt-free authorization of the exact
staged candidate, before installing its returned child. -/
theorem validateWithLocalAuthorizationM_completed {p backend keys script localSprout c x}
    {ok : Checked c x} (contracts : LocalProofExchanges p backend)
    (success : validateWithLocalAuthorizationM keys backend script localSprout c x = .ok ok) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      (ok.localAuthorization = same ▸ out.sapling) ∧
      (ok.localAction = same ▸ (out.action.map (⟨LocalDecision.check, ·⟩))) ∧
      out.Completed .fullLocal keys p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      (Zcash.Validation.Historical.StateInvariant c.active.state → out.FullActions x.source.raw keys) := by
  obtain ⟨out, same, sapling, action, done⟩ := validateLocalProofsM_completed contracts success
  exact ⟨out, same, sapling, action, done, done.source.authorizedActions⟩

/-- Each fresh edge's authorization is read against its actual rechecked
parent; the theorem does not relabel any part of the common prefix. -/
theorem Suffix.fullActions {p keys base fresh tip} (suffix : Suffix base fresh tip)
    (common : RetainedProofs p LocalDecision.check .fullLocal keys base)
    (checked : ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .fullLocal keys edge) :
    ∀ edge ∈ fresh, ∃ out : Finished LocalDecision.check, out.result = edge.result ∧
      out.Completed .fullLocal keys p.sha p.blake p.sinsemilla p.pedersen
        edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt ∧
      out.FullActions edge.source.raw keys := by
  induction suffix with
  | here => simp
  | @next earlier parent issued input result suffix ih =>
    have checkedEarlier : ∀ edge ∈ earlier, LocalProofObserved p LocalDecision.check .fullLocal keys edge :=
      fun edge mem => checked edge (List.mem_append_left _ mem)
    intro edge member
    rcases List.mem_append.mp member with prior | last
    · exact ih checkedEarlier edge prior
    · have sameEdge := List.mem_singleton.mp last
      subst edge
      obtain ⟨out, same, done⟩ := checked _ member
      exact ⟨out, same, done, done.source.authorizedActions (suffix.localProofs common checkedEarlier).invariant⟩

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

/-- The full-local retained checker revalidates the selected suffix from its
own common cut. The common prefix retains its original provenance. -/
theorem publishLocalAuthorization {p keys backend script localSprout s ticketKey}
    (contracts : LocalProofExchanges p backend)
    (before : RetainedProofs p LocalDecision.check .fullLocal keys s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .fullLocal keys tip.path)
    (done : (publish (validateWithLocalAuthorizationM keys backend script localSprout) s ticketKey).status = .published) :
    let next := (publish (validateWithLocalAuthorizationM keys backend script localSprout) s ticketKey).book.current.active
    RetainedProofs p LocalDecision.check .fullLocal keys next ∧
      ∃ tip base fresh, ticketKey = ticket s tip ∧ Greatest s.tips s.limits s.current.active tip ∧ Matches next tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh next ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .fullLocal keys edge :=
  publishLocalProofs contracts before contenders done

end Zcash.Chain.Historical.Selection
