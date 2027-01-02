import Zcash.Validator.Historical.DecisionDomainReadback

namespace Zcash.Examples.HistoricalRejection

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open WorkerReplay

/-- Negative control for the reached late gate, not a malformed-input or
zero-budget exit. With no source successor on this decision domain the
actual public check rejects for excess sigops, keeps both incumbent and side
registry, and retires the submitted generation. The next command can use
the actual returned live world. -/
theorem preparedRejectionPreservesParent {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prepared : LocalSource.Preparation path.state x.source scope)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : LateRefusalHost memory s h i x path (.finish (.completion .sigops)))
    (finalize : Finalize memory s h i (checkCommand x))
    (noSuccessor : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.finish (.completion .sigops))) ∧
      Zcash.Types.maxBlockSigops < (LocalSource.sigopsPlan scope).total ∧
      LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
      j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) := by
  refine (validate_prepared_no_allowed current received domain prepared tail host finalize noSuccessor).weaken ?_
  rintro _ _ ⟨j,result,count,stillLive,refused⟩
  exact ⟨j,result,count,stillLive,congrArg Path.state refused.retained.active,
    refused.retained.tips,refused.generation,refused.revision⟩

/-- A framed original whose transaction root disagrees is rejected before
authorization, with no late capture or tree-exchange premise. -/
theorem wrongTransactionRoot {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (wrong : commitments.transactionTree.root ≠ commitments.projection.block.merkleRoot)
    (host : PreparationRefusalHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.prepare .transactionRoot)) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.prepare .transactionRoot)) := by
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  obtain ⟨rootFailure,noPreparation⟩ := domain.toDecisionFrame.badTransactionRoot invariant wrong
  refine (validate_unprepared current received domain noPreparation host finalize).weaken ?_
  rintro _ _ ⟨j,reason,result,_,stopped,_,stillLive,refused⟩
  cases Except.error.inj (rootFailure.symm.trans stopped)
  exact ⟨j,result,stillLive,refused⟩

/-- A distinct control: original bytes can pass representation and deployment
checks yet defer at the local receipt clock. This is not the decision-domain
rejection theorem with a different spelling of its cause. -/
theorem deferredReceipt {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deployment : LocalSource.SupportedDeployment sdk path.state era)
    (header : LocalSource.HeaderPrefix path.state x.source era commitments)
    (clock : LocalSource.DeferredClock path.state x.source commitments.projection.block)
    (host : RefusalHost memory s h i x path LocalSource.headerClockCause)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.deferred .time) ∧ LiveAt memory sdk root h j t ∧ j.state = i.state) := by
  refine (validate_reached_header current received
    ⟨era,commitments,deployment,header,.deferred clock⟩ host finalize).weaken ?_
  rintro _ _ ⟨j,result,stillLive,refused⟩
  exact ⟨j,result,stillLive,congrArg Path.state refused.retained.active⟩

/-- On the supported finalization domain, a prepared candidate within the
original sigops limit is semantically rejected without naming the failing
rule or assuming the other finalization rules passed. The returned live
world still owns the original registry and has retired this invocation. -/
theorem preparedOrdinaryNoSuccessor {memory sdk root h i s x path scope phgr groth keys}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (earlier : LocalSource.LatePrefix sdk i.provider path.state x.source scope phgr groth)
    (keysAt : i.provider.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (ordinary : (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops)
    (support : OrdinaryFinalizationSupply i.provider scope)
    (parentRead : ParentRead path.state x.source)
    (host : OrdinaryFinalizationHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x))
    (noSuccessor : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j r,
      out = .error (.rejected (.finish (.completion r))) ∧ OrdinaryFinalizationFailure i.provider scope r ∧
      (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops ∧
      LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
      j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) :=
  (validate_prepared_ordinary_no_allowed current received earlier keysAt sapling ordinary support parentRead
    host finalize noSuccessor).weaken (by
      rintro _ _ ⟨j,r,out,source,count,live,refused⟩
      exact ⟨j,r,out,source,count,live,congrArg Path.state refused.retained.active,
        refused.retained.tips,refused.generation,refused.revision⟩)

/-- An ordinary-sigops candidate reaches the original old-history
commitment rule. On the returned live handle the same retained parent
accepts a fresh, healthy original; validation checks that extension but
does not install it. All sequel services start in the actual returned
worlds, not the pre-refusal snapshot. -/
theorem lateCommitmentThenHealthy {memory sdk root h i s x path scope phgr groth keys expected parent healthy child}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (retained : RetainedAt h i parent path) (sameParent : parent.rank = x.parent)
    (earlier : LocalSource.LatePrefix sdk i.provider path.state x.source scope phgr groth)
    (selected : i.provider.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (schedule : LocalSource.BeforeCommitmentSchedule i.provider scope)
    (ordinary : (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops)
    (target : LocalSource.RetainedCommitmentTarget scope.prepared expected)
    (wrong : scope.prepared.block.commitment ≠ expected)
    (host : LateRefusalHost memory s h i x path (.finish (.completion .commitment)))
    (finalize : Finalize memory s h i (checkCommand x))
    (source : Valid sdk path.state healthy child) (clock : healthy.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank healthy)
    (receiveStorage : ∀ j t, LiveAt memory sdk root h j t →
      DecisionStorage memory t h j (.receive ⟨parent.rank,healthy⟩ wireRefusal)
        (receiveDecision j parent.rank healthy))
    (receiveFinalize : ∀ j t, LiveAt memory sdk root h j t →
      Finalize memory t h j (.receive ⟨parent.rank,healthy⟩ wireRefusal))
    (checkService : ∀ j t y, LiveAt memory sdk root h j t → ReceivedAt h j y path → y.source = healthy →
      ∀ allowed : Valid sdk path.state y.source child,
        CheckHost memory t sdk h j y path child allowed ∧ Finalize memory t h j (checkCommand y)) :
    At (do
      let failure ← validate h x
      match ← receive h parent healthy with
      | .error e => return (failure, .error e)
      | .ok y => return (failure, ← validate h y)) s (fun out t => ∃ j k y r,
        out = (.error (.rejected (.finish (.completion .commitment))), .ok r) ∧
        (LocalSource.sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops ∧
        (¬ ∃ successor, LocalSource.Allowed sdk path.state x.source successor) ∧
        y.parent = x.parent ∧ y.source = healthy ∧ j.state = i.state ∧
        ValidatedAt memory sdk root h j k y path child r t) := by
  apply (validate_retained_commitment_mismatch current received earlier selected sapling schedule target wrong
    host finalize).bind
  rintro _ t ⟨j,rfl,no,live,stopped⟩
  have kept := stopped.parent_retained retained
  have nextFresh : j.fresh parent.rank healthy := by simpa only [Index.fresh,stopped.retained.notices] using fresh
  apply (receive_complete live kept source clock nextFresh (receiveStorage j t live) (receiveFinalize j t live)).bind
  rintro _ u ⟨y,k,rfl,original,parentAt,state,next,ready⟩
  have allowed : Valid sdk path.state y.source child := original.symm ▸ source
  obtain ⟨service,done⟩ := checkService k u y next ready original allowed
  apply (validate_complete next ready allowed service done).bind
  rintro out v ⟨r,l,rfl,checked⟩
  exact At.pure ⟨k,l,y,r,rfl,ordinary,no,parentAt.trans sameParent,original,
    state.trans (congrArg Path.state stopped.retained.active),checked⟩

/-- Start with the actual rejection, not an invalidity certificate or a
selected rule. The issued check names the retained parent controller.
Its Sprout stop identifies the reported original JoinSplit and rules out
both its retained root and every earlier output in the same transaction. -/
theorem observedRejectionReadsOriginal {memory sdk root h i s t x path era commitments failure}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (fields : ActionReadbackDomain path.state x.source)
    (parent : ParentRead path.state x.source) (host : DecisionDispatchHost memory s h i x path)
    (healthy : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected failure)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      ∃ j entry stop, LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
        j.generation = i.generation + 1 ∧ j.revision = i.revision + 1 ∧
        DecisionAttemptPrefix memory s h i x path entry stop failure ∧
        ((∃ reason, failure = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadbackAt sdk i.provider (parentController i path) x.source scope entry stop stage failure ∧
          (stage = .sprout → ∃ tx js, failure = .finish (.sproutConstruction (.unknownAnchor tx js)) ∧
            OriginalSproutAnchor path.state scope tx js ∧
            (∀ otherTx otherJs, LocalSource.UnknownSproutAnchor scope otherTx otherJs →
              tx = otherTx ∧ js = otherJs)) ∧
          (∀ reason, failure = .finish (.completion reason) →
            LocalSource.FinalRefusal i.provider scope reason ∨
              ¬ LocalSource.LateInvalid sdk i.provider path.state x.source failure) ∧
          (stage = .action → ∃ error site, failure = .localAction error ∧
            site.Original scope.prepared scope.commitments.projection x.source.raw ∧
            ((∃ cause, error = .plan site.job cause ∧ LocalOriginalFailuresAction.FieldFailure site cause) ∨
              ∃ plan, LocalOriginalFailuresAction.AtPlan site plan error)) ∧
          (stage = .authorize → ∃ phase, LocalSource.AuthorizerStop i.provider scope [] phase failure ∧
            (phase = .state → ∀ tx input cause, failure = .finish (.scriptExecution (.script tx input cause)) →
              LocalSource.StateScriptFailure ⟨i.provider.state,i.provider.receiptMode,scope⟩ tx input cause) ∧
            (phase = .signature → ∀ tx label bytes,
              failure = .finish (.joinSplitInputs (.localSignatureInvalid tx label bytes)) →
              OriginalJoinSplitSignature sdk scope x.source.raw (.localSignatureInvalid tx label bytes)) ∧
            (phase = .proof → ∀ reason, failure = .finish (.joinSplitInputs reason) →
              LocalSource.joinSplitProofFault reason = true →
              OriginalJoinSplitProof i.provider scope x.source.raw reason))) := by
  obtain ⟨no,j,entry,stop,live,refused,execution,reached,meaning⟩ :=
    validate_rejection_original_source_at current received domain fields parent host healthy finalize actual
  refine ⟨no,j,entry,stop,live,congrArg Path.state refused.retained.active,refused.retained.tips,
    refused.generation,refused.revision,execution,?_⟩
  rcases meaning with preparation | ⟨scope,stage,prepared,source⟩
  · exact .inl preparation
  · refine .inr ⟨scope,stage,prepared,source,?_,?_,?_,?_⟩
    · rintro rfl
      obtain ⟨tx,js,diag,missing⟩ := source.readback.sprout
      exact ⟨tx,js,diag,missing,fun _ _ alternate => missing.missing.unique alternate⟩
    · intro reason diag
      subst failure
      exact reached.finalization prepared
    · rintro rfl
      obtain ⟨error,same,_,site,_,original,failed⟩ := source.readback.action
      refine ⟨error,site,same,original,?_⟩
      exact failed.imp_right fun ⟨plan,_,bad⟩ => ⟨plan,bad⟩
    · rintro rfl
      obtain ⟨phase,authorizer,original⟩ := source.readback.authorizer
      exact ⟨phase,authorizer,fun same _ _ _ diag => by subst phase; subst failure; exact original,
        fun same _ _ _ diag => by subst phase; subst failure; exact original,
        fun same _ diag failed => by subst phase; subst failure; exact original failed⟩

/-- Healthy physical services and pure component support suffice for a
public rejection, including when authorization itself rejects. The caller
does not select a diagnostic or supply any failed original equation. -/
theorem preparedNoSuccessorRejects {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prepared : LocalSource.Preparation path.state x.source scope)
    (fields : ActionReadbackDomain path.state x.source) (parent : ParentRead path.state x.source)
    (rules : PreparedSemanticDomain i.provider scope) (host : HealthyPreparedHost memory s h i x path scope)
    (finalize : Finalize memory s h i (checkCommand x))
    (noSuccessor : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j f stage,
      out = .error (.rejected f) ∧ LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
        j.generation = i.generation + 1 ∧ j.revision = i.revision + 1 ∧ PreparedSourceDiagnostic f ∧
        PreparedRejectionReadback sdk i.provider path.state x.source scope stage f) := by
  refine (validate_prepared_no_allowed_semantic current received domain prepared fields parent rules host finalize
    noSuccessor).weaken ?_
  rintro _ _ ⟨j,f,stage,out,live,refused,reached⟩
  exact ⟨j,f,stage,out,live,congrArg Path.state refused.retained.active,refused.retained.tips,
    refused.generation,refused.revision,reached⟩

open Zcash.Primitives

/-- A bad equation at a represented original V4 occurrence rules out every
successor. The first reached proof failure is read from the actual rejection,
not chosen by the caller. In particular it cannot be a key or inventory
fault, and the original parent and side branches remain registered. -/
theorem preparedV4ProofFaultRejects {memory sdk root h i s x path scope sprout completion child keys plan}
    {site : SaplingV4.Occurrence}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedV4SaplingDomain sdk path.state x.source scope sprout completion child)
    (original : site.Original scope.prepared scope.commitments.projection x.source.raw)
    (fields : SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan)
    (bad : ¬ SaplingGroth16.V4ProofEquations keys site plan)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j selected job circuit index error,
      out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
      i.provider.localSapling = some selected ∧
      SaplingGroth16.V4ProofRefusal selected scope x.source.raw job circuit index error ∧
      ((∃ decode, error = .proof decode) ∨ error = .equation) ∧
      (¬ ∃ successor, LocalSource.Allowed sdk path.state x.source successor) ∧
      LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
      j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) := by
  have no := v4_bad_proof_excludes_allowed (sdk := sdk) domain.preparation original fields bad
  refine (validate_prepared_v4_sapling current received domain host finalize).weaken ?_
  rintro _ _ (accepted | ⟨selected,job,circuit,index,error,j,keysAt,source,_,out,live,refused⟩)
  · obtain ⟨r,j,_,valid,_⟩ := accepted
    obtain ⟨edge,nextPath,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,allowed,_⟩ := valid
    exact (no ⟨child,allowed⟩).elim
  · exact ⟨j,selected,job,circuit,index,error,out,keysAt,source,source.proofError,no,live,
      congrArg Path.state refused.retained.active,refused.retained.tips,refused.generation,refused.revision⟩

/-- On the very same domain, good original proof equations retain the
specified source successor without installing it. A public rejection of
this invocation is impossible under the same reached-host contract. -/
theorem preparedV4ProofsRetain {memory sdk root h i s x path scope sprout completion child keys}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedV4SaplingDomain sdk path.state x.source scope sprout completion child)
    (proofs : ∀ (site : SaplingV4.Occurrence) raw, site.Original scope.prepared scope.commitments.projection raw →
      ∀ plan, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash site plan →
        SaplingGroth16.V4ProofEquations keys site plan)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (¬ ∃ f t, validate h x 1 s = .ok (.error (.rejected f)) t) ∧
    At (validate h x) s (fun out t => ∃ retained j, out = .ok retained ∧
      ValidatedAt memory sdk root h i j x path child retained t ∧ j.rank = i.rank) := by
  have allowed := domain.allowed_of_proofs proofs
  constructor
  · intro rejected
    exact ((validate_prepared_v4_sapling_rejected_iff_no_allowed current received domain host finalize).mp rejected)
      ⟨child,allowed⟩
  · refine (validate_prepared_v4_sapling current received domain host finalize).weaken ?_
    rintro _ _ (passed | ⟨_,_,_,_,_,_,_,_,no,_⟩)
    · exact passed
    · exact (no ⟨child,allowed⟩).elim

/-- On the mixed proof domain, a bad original V5/V6 equation excludes any
successor. Valid V4 equations rule out the legacy refusal branch, but no
modern proof verdict is supplied. The actual return identifies the first
modern refusal after its verified mixed prefix and preserves the registry. -/
theorem preparedModernSaplingProofFaultRejects {memory sdk root h i s x path scope sprout completion child keys plan}
    {site : SaplingAuthorization.Occurrence}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : PreparedSaplingProofDomain sdk path.state x.source scope sprout completion child)
    (original : site.Original scope.prepared scope.commitments.projection x.source.raw)
    (fields : SaplingAuthorization.SourcePlan RedJubjub.group Blake2b256.hash site plan)
    (bad : ¬ SaplingGroth16.ModernProofEquations keys site plan)
    (legacy : ∀ (selected : SaplingGroth16.Keys) (v4 : SaplingV4.Occurrence) raw,
      v4.Original scope.prepared scope.commitments.projection raw →
      ∀ p, SaplingV4.SourcePlan RedJubjub.group Blake2b256.hash v4 p →
        SaplingGroth16.V4ProofEquations selected v4 p)
    (host : PreparedSaplingProofHost memory s sdk h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j selected job circuit index error,
      out = .error (.rejected (.localSapling job (.proof circuit index error))) ∧
      i.provider.localSapling = some selected ∧
      SaplingGroth16.ModernProofRefusal selected scope x.source.raw job circuit index error ∧
      ((∃ decode, error = .proof decode) ∨ error = .equation) ∧
      (¬ ∃ successor, LocalSource.Allowed sdk path.state x.source successor) ∧
      LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
      j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) := by
  have no := modern_bad_proof_excludes_allowed (sdk := sdk) domain.preparation original fields bad
  refine (validate_prepared_sapling_proofs current received domain host finalize).weaken ?_
  rintro _ _ (accepted | ⟨selected,job,circuit,index,error,j,keysAt,source,_,out,live,refused⟩)
  · obtain ⟨r,j,_,valid,_⟩ := accepted
    obtain ⟨edge,nextPath,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,allowed,_⟩ := valid
    exact (no ⟨child,allowed⟩).elim
  · rcases source with v4 | modern
    · exact (v4.excluded_by_equations domain.saplingProofs (legacy selected)).elim
    · exact ⟨j,selected,job,circuit,index,error,out,keysAt,modern,modern.proofError,no,live,
        congrArg Path.state refused.retained.active,refused.retained.tips,refused.generation,refused.revision⟩

end Zcash.Examples.HistoricalRejection
