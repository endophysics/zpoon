-- Legacy header: the concrete Ironwood verifier imports the upstream proof port.
import Zcash.Chain.Historical.Ironwood.LocalAcceptance
import Zcash.Runtime.Historical.BranchStagedIO
import Zcash.Runtime.Historical.BranchSelectionIO

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Primitives Zcash.Primitives.Historical
open BranchStagedIO

/-- The standalone branch probe explicitly supplies this capability.
NU8 prefix and mixed acceptance do not select local Action verification. -/
def standaloneAction : Option ActionPolicy := some ⟨.localOnly, LocalDecision.check⟩

/-- Laws of the two per-call exchange bundles actually obtained by the
configured branch worker. `realize` is the same backend extension supplied
by the actor (for example local Pedersen or Equihash); it is not a checker
or a source of successful steps. Providers may refuse a request. -/
structure LocalIOExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) : Prop where
  resources : ∀ (input : Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨input.raw, 0, input.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan
  preparation : ∀ b, Returned (backend providers .localOnly) b →
    ShaReplies p.sha (realize b).sha ∧ BlakeReplies p.blake (realize b).blake
  completion : ∀ b, Returned (backend providers .localOnly) b → ∀ scope receipts e,
    Returns ((realize b).authorize scope receipts) e →
      BlakeReplies p.blake e.blake ∧ HistoryReplies p.blake e.history ∧
      NoteReplies p.sinsemilla e.note ∧ SaplingReplies p.pedersen e.sapling

/-- Native semantic claims still require meanings for the exact residual
successful jobs of the actual authorizer. In local mode there is no native
premise for the covered Action proof or the covered local Sapling proofs. -/
def LocalIOResidual (primitives : HistoricalPrimitives) (p : Providers)
    (realize : Backend Transport → Backend Transport) : Prop :=
  ∀ c (x : Candidate) b, Returned (backend p .localOnly) b → ∀ scope e,
    Returns (prepareM (realize b) c x.source) (.ok scope) →
    Returns ((realize b).authorize scope x.receipts) e →
    ∀ job receipt, job ∈ (ProofMode.localOnly.receiptMode p.localSapling.isSome).jobs scope →
      receipt ∈ e.receipts → SuccessfulNativeReceipt job receipt →
      SourceNativeJob primitives
        (nextNativeContext x.source.raw c.active.state scope.commitments.projection.block scope.prepared.era) job receipt

private theorem preparation_resources {sha blake j before cursor time scope}
    (bound : ∀ plan, MixedBlockCommitments.Staged.preflight cursor = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan)
    (ready : MixedBlockValidation.prepareExactM (m := Id) sha blake j before cursor time = .ok scope) :
    ∃ plan, MixedBlockProjection.planExact cursor = .ok plan ∧
      MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () ∧
      MixedBlockCommitments.Staged.ResourceBound plan := by
  open MixedBlockCommitments.Staged in
  cases checked : preflight cursor with
  | error e =>
    unfold MixedBlockValidation.prepareExactM at ready
    split at ready
    · cases ready
    · simp [decodeExactM, checked] at ready
  | ok plan =>
    have within := bound plan checked
    unfold preflight at checked
    cases planned : MixedBlockProjection.planExact cursor with
    | error => simp [planned, Except.mapError, bind, Except.bind] at checked
    | ok plan' =>
      cases count : MixedBlockCommitments.checkCount plan'.view.transactions.length with
      | error => simp [planned, count, Except.mapError, bind, Except.bind] at checked
      | ok u =>
        cases u
        cases bounded : checkResources plan' with
        | error => simp [planned, count, bounded, Except.mapError, bind, Except.bind] at checked
        | ok u =>
          cases u
          have eq : plan' = plan := by
            simpa [planned, count, bounded, Except.mapError, bind, Except.bind, pure, Except.pure] using checked
          subst plan
          exact ⟨plan', rfl, count, within⟩

private theorem noteIdealTruth (tree) : NoteTreeStaged.Truthful tree (NoteTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

private theorem saplingIdealTruth (tree) : SaplingTreeStaged.Truthful tree (SaplingTreeStaged.idealExchange tree) := by
  intro q replies ran r mem _
  cases Except.ok.inj ran
  have same := List.mem_singleton.mp mem
  cases same
  rfl

private theorem exactMeanings {primitives context prepared jobs receipts}
    (shapes : ExactNativeReceiptShapes prepared jobs receipts)
    (provider : ∀ job receipt, job ∈ jobs → receipt ∈ receipts → SuccessfulNativeReceipt job receipt →
      SourceNativeJob primitives context job receipt) :
    ExactNativeMeanings primitives context prepared jobs receipts := by
  induction jobs generalizing receipts with
  | nil => cases receipts <;> simp_all [ExactNativeReceiptShapes, ExactNativeMeanings]
  | cons j js ih =>
    cases receipts with
    | nil => cases shapes
    | cons r rs =>
      exact ⟨shapes.1, provider j r (by simp) (by simp) shapes.1.1,
        ih shapes.2 fun j r jm rm good => provider j r (List.mem_cons_of_mem _ jm) (List.mem_cons_of_mem _ rm) good⟩

/-- The selected real IO worker returns this exact result with these two
inventories and the same original cursor, receipts, and installed state.
The optional residual semantics consume only the live author's returned jobs;
no provider is assumed to deliver a successful local check. -/
theorem attemptWithLocalIronwood_completed {p providers realize sprout limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize sprout standaloneAction c x) (.ok ok)) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      ok.localAuthorization = same ▸ out.sapling ∧
      ok.localAction = same ▸ out.action.map (⟨LocalDecision.check, ·⟩) ∧
      out.Completed .localOnly providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      ∀ primitives, LocalIOResidual primitives providers realize →
        ExactNativeMeanings primitives
          (nextNativeContext x.source.raw c.active.state out.result.commitments.projection.block out.result.prepared.era)
          out.result.prepared ((MixedBlockValidation.ReceiptMode.actionLocal providers.localSapling.isSome).jobs
            out.result.checked.scope) out.result.receipts := by
  obtain ⟨b,issued,checked⟩ := attemptWith_local_returned (check := LocalDecision.check) ran
  obtain ⟨scope,e,sprout,out,ready,authorized,_,finished,_,same,sapling,action⟩ :=
    validateLocalProofsM_returned checked
  obtain ⟨sha,blake⟩ := laws.preparation b issued
  obtain ⟨hash,history,note,tree⟩ := laws.completion b issued scope x.receipts e authorized
  have prepared := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prepared
  have staged := finishLocalProofs hash history note tree LocalDecision.check .localOnly providers.localSapling
    (realize b).job e.noteJob scope e.receipts sprout out finished
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  have pureDone := finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal p.blake)
    (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth _ (noteIdealTruth p.sinsemilla)
    _ (saplingIdealTruth p.pedersen) staged
  have completed := finishLocalProofs_completed
    (MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _ (Sha256.Batch.ideal_truthful _)
      (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state planned count bound x.source.receivedAt scope prepared)
    (MixedBlockValidation.prepareExactM_success_preparation prepared) pureDone
  refine ⟨out,same,sapling,action,completed,?_⟩
  intro primitives residual
  obtain ⟨_,_,scopeEq,receiptEq,_,_,_,_⟩ := MixedBlockValidation.finishFor_success_steps _ _ _ _ _
    (finishLocalProofs_success pureDone).1
  apply exactMeanings completed.source.residual
  simpa only [MixedBlockValidation.Accepted.prepared, MixedBlockValidation.Accepted.commitments,
    scopeEq, receiptEq] using (residual c x b issued scope e ready authorized)

theorem attemptWithLocalIronwood_observed {p providers realize sprout limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize sprout standaloneAction c x) (.ok ok)) :
    LocalProofObserved p LocalDecision.check .localOnly providers.localSapling (recorded ok) := by
  obtain ⟨out,same,_,_,completed,_⟩ := attemptWithLocalIronwood_completed laws ran
  exact ⟨out,same,completed⟩

end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe
  (LocalIOExchanges LocalIOResidual Returned attemptWith standaloneAction attemptWithLocalIronwood_completed
    attemptWithLocalIronwood_observed returned_then)

/-- The comparison set can be certified from real contender checks too. -/
theorem completeLocalIronwoodM {p providers realize sprout limit s rank x result}
    (laws : LocalIOExchanges p providers realize)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (ran : Returned (completeM (attemptWith providers limit realize sprout standaloneAction) s rank x) result) (status : result.2 = .checked) :
    ∀ tip ∈ result.1.tips, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path := by
  obtain ⟨parent,candidate,ok,ready,checked,new⟩ := completeM_returned ran status
  obtain ⟨_,_,_,original,prior,_,same,_,_⟩ := checkedAt_info ready
  intro tip member
  rw [new] at member
  rcases List.mem_cons.mp member with rfl | earlier
  · have retained : RetainedProofs p LocalDecision.check .localOnly providers.localSapling parent.active := by
      cases same
      exact contenders original prior
    exact .step retained (attemptWithLocalIronwood_observed laws checked)
  · exact contenders tip earlier

/-- Greatest work and exact replacement follow from what the actual IO
selector published. Every fresh edge has local evidence for the same
returned child, even in joint Sapling/Action mode. -/
theorem publishLocalIronwoodM {p providers realize sprout limit s key result}
    (laws : LocalIOExchanges p providers realize)
    (before : RetainedProofs p LocalDecision.check .localOnly providers.localSapling s.current.active)
    (contenders : ∀ tip ∈ eligible s, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (ran : Returned (publishM (attemptWith providers limit realize sprout standaloneAction) s key) result) (success : result.status = .published) :
    RetainedProofs p LocalDecision.check .localOnly providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, key = ticket s tip ∧ Greatest s.tips s.limits s.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind s.current.generation s.current.active (handles s tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement s tip).map Candidate.source ∧
        (∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check .localOnly providers.localSapling edge) ∧
        result.progress = (replacement s tip).length ∧
        ∀ primitives, LocalIOResidual primitives providers realize → ∀ edge ∈ fresh,
          ExactNativeMeanings primitives
            (nextNativeContext edge.source.raw edge.before edge.result.commitments.projection.block edge.result.prepared.era)
            edge.result.prepared ((MixedBlockValidation.ReceiptMode.actionLocal providers.localSapling.isSome).jobs
              edge.result.checked.scope) edge.result.receipts := by
  let observed (edge : Edge) :=
    LocalProofObserved p LocalDecision.check .localOnly providers.localSapling edge ∧
      ∀ primitives, LocalIOResidual primitives providers realize →
        ExactNativeMeanings primitives
          (nextNativeContext edge.source.raw edge.before edge.result.commitments.projection.block edge.result.prepared.era)
          edge.result.prepared ((MixedBlockValidation.ReceiptMode.actionLocal providers.localSapling.isSome).jobs
            edge.result.checked.scope) edge.result.receipts
  have observedReturn c x (ok : Checked c x) (done : Returned (attemptWith providers limit realize sprout standaloneAction c x) (.ok ok)) :
      observed (recorded ok) := by
    obtain ⟨out,same,_,_,completed,residual⟩ := attemptWithLocalIronwood_completed laws done
    refine ⟨⟨out,same,completed⟩,?_⟩
    intro primitives meanings
    simpa only [recorded, ← same] using residual primitives meanings
  obtain ⟨tip,base,fresh,picked,owned,agrees,cut,suffix,sources,seen,progress⟩ :=
    publishM_returned observedReturn ran success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible s) (nomination picked).1
  obtain ⟨member,allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest s.tips s.limits s.current.active tip := by
    refine ⟨member,allowed,score tip,(contenders tip best.1).work,?_⟩
    intro u known policy w total
    have allowed := eligible_iff.mpr ⟨known,policy⟩
    rw [total_unique total (contenders u allowed).work]
    exact best.2 u allowed
  have checked := fun edge mem => (seen edge mem).1
  exact ⟨suffix.localProofs (before.rewind cut) checked,tip,base,fresh,owned,greatest,agrees,cut,suffix,sources,checked,
    progress,fun primitives law edge mem => (seen edge mem).2 primitives law⟩

/-- A stopped or vetoed publication preserves the exact incumbent and
comparison set. A fresh successful `publishM` can continue from that book
with its own ticket and budget; no partial failed suffix becomes its parent. -/
theorem publishLocalIronwoodM_healthyAfterFailure {p providers realize sprout limit retryLimit s key retryKey stopped next}
    (laws : LocalIOExchanges p providers realize)
    (before : RetainedProofs p LocalDecision.check .localOnly providers.localSapling s.current.active)
    (contenders : ∀ tip ∈ s.tips, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path)
    (ran : Returned (do
      let failed ← publishM (attemptWith providers limit realize sprout standaloneAction) s key
      let later ← publishM (attemptWith providers retryLimit realize sprout standaloneAction) failed.book retryKey
      pure (failed,later)) (stopped,next))
    (refused : stopped.status ≠ .published) (published : next.status = .published) :
    stopped.book.current.active = s.current.active ∧
      RetainedProofs p LocalDecision.check .localOnly providers.localSapling next.book.current.active := by
  obtain ⟨failed,later⟩ := returned_then ran
  obtain ⟨unchanged,tips⟩ := publishM_refused failed refused
  have current := unchanged.symm ▸ before
  have prior : ∀ tip ∈ eligible stopped.book, RetainedProofs p LocalDecision.check .localOnly providers.localSapling tip.path :=
    fun t mem => contenders t (tips ▸ (eligible_iff.mp mem).1)
  exact ⟨unchanged,(publishLocalIronwoodM laws current prior later published).1⟩

end Zcash.Chain.Historical.Selection
