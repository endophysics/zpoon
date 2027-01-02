module

public import Zcash.Runtime.Historical.LocalOriginalDecision
public import Zcash.Runtime.Historical.LocalCompletionSigops
import all Zcash.Runtime.Historical.LocalCompletionSigops
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.CompletionProofs
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Validation.Historical.HistoryStaged
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Runtime.Historical.WorkerCompletionHistorySource

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Commitments.History
open MixedBlockValidation

abbrev IndexedInterpretations : Interpreters := ⟨Sha256.hash, Blake2b256.hash, Sinsemilla.tree, Pedersen.Protocol.tree⟩

attribute [local simp] bind Except.bind pure Except.pure Functor.map Except.map Except.mapError

/-- The selected failed installer obligation. Consensus balance and funding
are tested on the particular prepared block and reconstructed recovery
outputs. No receipt refusal counts as an installer rule. -/
inductive OriginalInstallerObligation (p : Zcash.Validation.Historical.Prepared) (c : Completion) : RejectReason → Prop where
  | sigops : Zcash.Types.maxBlockSigops < c.sigops → OriginalInstallerObligation p c .sigops
  | sprout : ¬ SourceSproutTrace p.before (allJoinSplits p.block.transactions) c.trace →
      OriginalInstallerObligation p c .unknownAnchor
  | missingCoinbase : p.block.transactions.head? = none → OriginalInstallerObligation p c .coinbase
  | recovery {version outputs} :
      (outputs = c.recovered ∧ version = p.effective.sapling.plaintextVersion ∨
        outputs = c.orchardRecovered ∧ version = 2 ∨ outputs = c.ironwoodRecovered ∧ version = 3) →
      (∃ (index : Nat) (out : RecoveredOutput), outputs[index]? = some out ∧
        ¬ (SourceMoney p.before.profile.consensus out.value ∧ out.plaintextVersion = version)) →
      OriginalInstallerObligation p c .coinbase
  | economic {reason} : EconomicRefusal p c reason → OriginalInstallerObligation p c reason

private theorem badRecovery {consensus version outputs}
    (bad : recoveredOutputsWellFormed consensus version outputs = false) :
    ∃ (i : Nat) (out : RecoveredOutput), outputs[i]? = some out ∧
      ¬ (SourceMoney consensus out.value ∧ out.plaintextVersion = version) := by
  by_contra! no
  have good : recoveredOutputsWellFormed consensus version outputs = true := by
    apply List.all_eq_true.mpr
    intro out mem
    obtain ⟨i,atOut⟩ := List.getElem?_of_mem mem
    have h := no i out atOut
    simpa [SourceMoney, moneyRange] using h
  rw [good] at bad
  cases bad

private theorem goodRecovery {consensus version outputs}
    (good : recoveredOutputsWellFormed consensus version outputs = true) :
    ∀ out ∈ outputs, SourceMoney consensus out.value ∧ out.plaintextVersion = version := by
  intro out mem
  have h := List.all_eq_true.mp good out mem
  simpa [SourceMoney, moneyRange] using h

private theorem traceFailureKind {s tx saved slots rows r}
    (bad : checkTrace.go s tx saved slots rows = .error r) : r = .receipt ∨ r = .unknownAnchor := by
  induction slots generalizing tx saved rows with
  | nil => cases rows <;> simp [checkTrace.go] at bad; exact .inl bad.symm
  | cons slot slots ih =>
    obtain ⟨txIndex,ordinal,joinSplit⟩ := slot
    cases rows <;> simp only [checkTrace.go] at bad
    all_goals repeat' first | (exact .inl (Except.error.inj bad).symm) |
      (exact .inr (Except.error.inj bad).symm) | (exact ih bad) | split at bad

private theorem sproutChecked {p c} (good : sproutCompletionChecks p c = .ok ()) : SourceSproutCompletion p c := by
  by_cases empty : p.sproutCommitments = 0
  · simpa [SourceSproutCompletion, SourceSproutUnchanged, sproutCompletionChecks, require, empty] using good
  · refine ⟨fun h => (empty h).elim, fun _ => ?_⟩
    rw [← all_join_splits_match]
    exact checkTrace_success_source_sprout_trace _ _ _ (by simpa [sproutCompletionChecks, empty] using good)

set_option maxHeartbeats 1300000 in
private theorem installerObligation {p c r}
    (history : ∃ h, completedHistory p c = .ok h)
    (commitment : expectedCommitment p c.sapling.root c.blockCommitment = true)
    (failed : acceptPrepared p c = .error r) : r = .receipt ∨ OriginalInstallerObligation p c r := by
  obtain ⟨h,history⟩ := history
  by_cases size : c.sigops ≤ Zcash.Types.maxBlockSigops
  · cases sprout : sproutCompletionChecks p c with
    | error reason =>
      have same : reason = r := by simpa [acceptPrepared, require, size, sprout] using failed
      subst reason
      by_cases empty : p.sproutCommitments = 0
      · left
        unfold sproutCompletionChecks at sprout
        simp only [empty, ite_true, require] at sprout
        split at sprout <;> cases sprout
        rfl
      · have traced : checkTrace p.before (allJoinSplits p.block.transactions) c.trace = .error r := by
          simpa [sproutCompletionChecks, empty] using sprout
        rcases traceFailureKind traced with same | rfl
        · exact .inl same
        · exact .inr (.sprout (fun good => by cases traced.symm.trans (trace_checked _ _ _ good)))
    | ok u =>
      cases u
      have sproutSource := sproutChecked sprout
      have committed := expected_commitment_source p c.sapling.root c.blockCommitment commitment
      by_cases sapling : p.saplingCommitments ≠ 0 ∨
          c.sapling.root = p.before.sapling.current.root ∧ c.sapling.frontier = p.before.sapling.current.frontier
      · by_cases orchard : p.orchardCommitments ≠ 0 ∨ c.orchard = p.before.orchard.current
        · by_cases oc : c.orchard.leafCount = p.before.orchard.current.leafCount + p.orchardCommitments
          · by_cases ironwood : p.ironwoodCommitments ≠ 0 ∨ c.ironwood = p.before.ironwood.current
            · by_cases ic : c.ironwood.leafCount = p.before.ironwood.current.leafCount + p.ironwoodCommitments
              · cases head : p.block.transactions.head? with
                | none =>
                  have same : .coinbase = r := by
                    simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood, ic, commitment,
                      history, completionCoinbase, head] using failed
                  exact .inr (same ▸ .missingCoinbase head)
                | some cb =>
                  cases sr : recoveredOutputsWellFormed p.before.profile.consensus p.effective.sapling.plaintextVersion c.recovered with
                  | false =>
                    have same : .coinbase = r := by
                      simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood, ic, commitment,
                        history, completionCoinbase, head, sr] using failed
                    exact .inr (same ▸ .recovery (.inl ⟨rfl,rfl⟩) (badRecovery sr))
                  | true =>
                    cases or : recoveredOutputsWellFormed p.before.profile.consensus 2 c.orchardRecovered with
                    | false =>
                      have same : .coinbase = r := by
                        simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood, ic, commitment,
                          history, completionCoinbase, head, sr, or] using failed
                      exact .inr (same ▸ .recovery (.inr (.inl ⟨rfl,rfl⟩)) (badRecovery or))
                    | true =>
                      cases ir : recoveredOutputsWellFormed p.before.profile.consensus 3 c.ironwoodRecovered with
                      | false =>
                        have same : .coinbase = r := by
                          simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood, ic, commitment,
                            history, completionCoinbase, head, sr, or, ir] using failed
                        exact .inr (same ▸ .recovery (.inr (.inr ⟨rfl,rfl⟩)) (badRecovery ir))
                      | true =>
                        have atHistory : h = c.history := by
                          unfold completedHistory at history
                          split at history
                          · split at history
                            · cases history
                            · split at history <;> cases history
                              exact (by assumption : c.history = some _).symm
                          · cases kept : c.history <;> simp [kept, require] at history
                            exact history.symm
                        have before : BeforeFunding p c cb := ⟨size,sproutSource,
                          (fun h => by simpa [h] using sapling),⟨fun h => by simpa [h] using orchard,oc⟩,
                          ⟨fun h => by simpa [h] using ironwood,ic⟩,committed,atHistory ▸ history,head,
                          goodRecovery sr,goodRecovery or,goodRecovery ir⟩
                        exact .inr (.economic (.of_error before failed))
              · exact .inl (by simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood, ic] using failed.symm)
            · exact .inl (by simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc, ironwood] using failed.symm)
          · exact .inl (by simpa [acceptPrepared, require, size, sprout, sapling, orchard, oc] using failed.symm)
        · exact .inl (by simpa [acceptPrepared, require, size, sprout, sapling, orchard] using failed.symm)
      · exact .inl (by simpa [acceptPrepared, require, size, sprout, sapling] using failed.symm)
  · have same := Except.error.inj ((acceptPrepared_sigops_refusal (Nat.lt_of_not_ge size)).symm.trans failed)
    exact .inr (same ▸ .sigops (Nat.lt_of_not_ge size))

private theorem historyRunSound (hash : Blake2b256.Interpretation) (job : Nat) (phase : HistoryStaged.Phase)
    (fuel : Nat) {plan : Plan α} {value : α}
    (ran : HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) job phase fuel plan = .ok value) :
    Plan.eval hash plan = .ok value := by
  induction fuel generalizing plan with
  | zero =>
    cases plan with
    | done found =>
      have same : found = value := Except.ok.inj (show (Except.ok found : Except HistoryStaged.Error α) = .ok value from ran)
      rw [Plan.eval, same]
    | fail => cases ran
    | hash => cases ran
  | succ fuel ih =>
    cases plan with
    | done found =>
      have same : found = value := Except.ok.inj (show (Except.ok found : Except HistoryStaged.Error α) = .ok value from ran)
      rw [Plan.eval, same]
    | fail => cases ran
    | hash call resume =>
      unfold HistoryStaged.runLoop at ran
      cases h : HistoryStaged.checkedRequest job phase call with
      | error error => simp [h] at ran
      | ok request =>
        have digest := HistoryStaged.checkReply_truthful (Blake2b256.Batch.ideal_truthful hash [request])
        have exactRequest : request.personalization = call.epoch.personalization ∧ request.input = call.message := by
          unfold HistoryStaged.checkedRequest at h
          split at h
          · cases Except.ok.inj h
            exact ⟨rfl,rfl⟩
          · cases h
        have good : HistoryStaged.runLoop (m := Id) (BranchStagedIO.historyExchange hash) job phase fuel
            (resume (hash call.epoch.personalization call.message)) = .ok value := by
          simpa [h, BranchStagedIO.historyExchange, digest, exactRequest.1, exactRequest.2] using ran
        simpa only [Plan.eval] using ih (plan := resume (hash call.epoch.personalization call.message)) good

private theorem completionError {c : CheckedHistory.Error} {reason}
    (same : historyFailure c = .completion reason) : c = .rejected reason := by
  cases c <;> cases same
  rfl

private theorem receiptFoldError {p jobs receipts count reason}
    (bad : completeReceipts p jobs receipts count = .error reason) : reason = .receipt := by
  induction jobs generalizing receipts count reason with
  | nil =>
    cases receipts <;> cases bad
    rfl
  | cons job jobs ih =>
    cases receipts with
    | nil => exact (Except.error.inj bad).symm
    | cons receipt receipts =>
      cases success : successfulReceiptFor p job receipt with
      | false => simpa [completeReceipts,success] using bad.symm
      | true =>
        cases h : completeReceipts p jobs receipts (count + receipt.sigops) with
        | error e =>
          have cause := ih h
          subst e
          cases kind : job.kind <;> simp [completeReceipts, success, kind, h] at bad <;>
            (repeat' first | exact (Except.error.inj bad).symm | exact bad.symm | split at bad)
        | ok value =>
          cases kind : job.kind <;> simp [completeReceipts, success, kind, h] at bad <;>
            (repeat' first | exact (Except.error.inj bad).symm | contradiction | split at bad)

private theorem mapError_error {x : Except ε α} {f : ε → δ} {e : δ}
    (h : x.mapError f = .error e) : ∃ cause, x = .error cause ∧ f cause = e := by
  cases x <;> simp_all

private theorem planNotes_not_semantic {mode scope rows reason}
    (failed : planNotesFor mode scope rows = .error (.completion reason)) :
    reason = .receipt ∨ reason = .nativeInvalid := by
  unfold planNotesFor at failed
  simp only [bind, Except.bind, pure, Except.pure] at failed
  cases windows : CheckedHistory.selectWindows scope.prepared with
  | error e =>
    have wrong : historyFailure e = .completion reason := by simpa [windows] using failed
    rw [completionError wrong] at windows
    simp only [CheckedHistory.selectWindows, require, bind, Except.bind] at windows
    split at windows
    · rename_i _ bad
      split at bad <;> simp_all only [Except.error.injEq, reduceCtorEq]
    · split at windows
      · rename_i _ bad
        split at bad <;> simp_all only [Except.error.injEq, reduceCtorEq]
      · cases windows
  | ok selected =>
    cases trees : NoteTreeValidation.prepare scope.prepared scope.commitments.projection with
    | error e => simp [windows, trees] at failed
    | ok inputs =>
      cases note : NoteTreeValidation.failedAppendFor scope.prepared (mode.jobs scope) rows with
      | some pool => simp [windows, trees, note, throw, throwThe, MonadExceptOf.throw] at failed
      | none =>
        cases sprout : saplingRefusedFor scope.prepared (mode.jobs scope) rows with
        | true => simp [windows, trees, note, sprout, throw, throwThe, MonadExceptOf.throw] at failed
        | false =>
          cases folded : CheckedHistory.readCompletionFor scope.prepared (mode.jobs scope) rows with
          | error e =>
            have wrong : historyFailure e = .completion reason := by
              simpa [windows, trees, note, sprout, folded, throw, throwThe, MonadExceptOf.throw] using failed
            rw [completionError wrong] at folded
            unfold CheckedHistory.readCompletionFor at folded
            split at folded
            · split at folded <;> cases folded
              exact .inr rfl
            · obtain ⟨e,fold,same⟩ := mapError_error folded
              exact .inl ((CheckedHistory.Error.rejected.inj same).symm.trans (receiptFoldError fold))
          | ok completed =>
            cases count : Sigops.agrees scope.commitments.projection scope.prepared rows with
            | false => simp [windows, trees, note, sprout, folded, count, throw, throwThe, MonadExceptOf.throw] at failed
            | true =>
              cases iron : IronwoodRecovery.check scope.commitments.projection scope.prepared rows completed.ironwoodRecovered with
              | error e => simp [windows, trees, note, sprout, folded, count, iron] at failed
              | ok i =>
                cases sap : SaplingRecovery.check scope.commitments.projection scope.prepared rows completed.recovered <;>
                  simp [windows, trees, note, sprout, folded, count, iron, sap] at failed

/-- All the staged tree/authorization inputs to finalization come from the
exact original woven receipt vector. The failed rule is independent of the
worker error, and history/receipt contract exits are not included. -/
inductive OriginalCompletionObligation {p : Providers} {scope : MixedBlockValidation.Prepared}
    {calls : Exchanges Transport} {job : Nat} {ready : SproutReady scope}
    {completed : Completion} (prior : BeforeHistory IndexedInterpretations p.receiptMode job calls.noteJob scope
      calls.receipts ready completed) : RejectReason → Prop where
  | commitment : (prior.header.combined.all fun value => completed.blockCommitment == some value) = true →
      ¬ SourceHeaderCommitment scope.prepared completed.sapling.root completed.blockCommitment →
      OriginalCompletionObligation prior .commitment
  | install {reason} : OriginalInstallerObligation scope.prepared completed reason →
      OriginalCompletionObligation prior reason

private theorem planHistory_rejects {header notes completed reason}
    (failed : planHistory header notes completed = .error (.completion reason)) :
    reason = .commitment ∧
    (header.combined.all fun value => completed.blockCommitment == some value) = true ∧
    ¬ SourceHeaderCommitment header.scope.prepared completed.sapling.root completed.blockCommitment ∨
    reason = .receipt := by
  unfold planHistory at failed
  have wrong : CheckedHistory.planCompleted header.scope.prepared notes.selected completed header.combined =
      .error (.rejected reason) := by
    unfold Except.mapError at failed
    split at failed
    · rename_i e h
      exact completionError (Except.error.inj failed) ▸ h
    · cases failed
  unfold CheckedHistory.planCompleted at wrong
  cases receipt : header.combined.all (fun value => completed.blockCommitment == some value) with
  | false => simp [require, receipt] at wrong
  | true =>
    cases committed : expectedCommitment header.scope.prepared completed.sapling.root completed.blockCommitment with
    | false =>
      simp only [require, receipt, ite_true, committed, Bool.false_eq_true, ite_false, bind, Except.bind] at wrong
      have cause : reason = .commitment := by
        split at wrong <;> cases wrong
        rfl
      exact .inl ⟨cause,rfl,fun good => by cases committed.symm.trans good.checked⟩
    | true =>
      simp only [require, receipt, ite_true, committed, bind, Except.bind, Except.mapError] at wrong
      cases actual : completedHistory header.scope.prepared completed with
      | error cause =>
        simp only [actual] at wrong
        cases required : header.scope.prepared.effective.history.required with
        | false =>
          cases kept : completed.history <;>
            simp only [completedHistory, required, Bool.false_eq_true, ite_false, kept, Option.isNone_none,
              Option.isNone_some, require, ite_true, bind, Except.bind, pure, Except.pure, Except.error.injEq,
              reduceCtorEq] at actual
          subst cause
          exact .inr (CheckedHistory.Error.rejected.inj (Except.error.inj wrong)).symm
        | true =>
          cases kept : completed.history with
          | none =>
            simp only [completedHistory, required, ite_true, kept, Except.error.injEq] at actual
            subst cause
            cases wrong
          | some stored =>
            cases ok : expectedHistory header.scope.prepared stored <;>
              simp only [completedHistory, required, ite_true, kept, ok, Bool.false_eq_true, ite_false,
                Except.error.injEq, reduceCtorEq] at actual
            subst cause
            cases wrong
      | ok stored =>
        simp only [actual] at wrong
        cases retained : CheckedHistory.retainedPlan header.scope.prepared.before notes.selected.retained with
        | error e =>
          have bad : CheckedHistory.retainedPlan header.scope.prepared.before notes.selected.retained =
              .error (.rejected reason) := (by simpa only [retained, Except.error.injEq] using wrong : e = _) ▸ retained
          unfold CheckedHistory.retainedPlan at bad
          split at bad <;> cases bad
        | ok oldPlan =>
          cases leaf : CheckedHistory.candidateLeaf header.scope.prepared completed notes.selected.next with
          | error e =>
            have bad : CheckedHistory.candidateLeaf header.scope.prepared completed notes.selected.next =
                .error (.rejected reason) :=
              (by simpa only [retained, leaf, Except.error.injEq] using wrong : e = _) ▸ leaf
            simp only [CheckedHistory.candidateLeaf, CheckedHistory.candidateLeafForRoots,
              require, bind, Except.bind, pure, Except.pure, Except.mapError] at bad
            split at bad
            · rename_i candidate _
              split at bad
              · rename_i _ denied
                split at denied <;> simp_all only [Except.error.injEq, reduceCtorEq]
              · split at bad
                · rename_i _ denied
                  split at denied <;> simp_all only [Except.error.injEq, reduceCtorEq]
                · cases bad
            · cases bad
          | ok candidate => simp [retained, leaf] at wrong

private theorem installedObligation {header notes completed parent next reason job}
    (planned : planHistory header notes completed = .ok parent)
    (old : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange Blake2b256.hash) job .parent parent = .ok next)
    (new : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange Blake2b256.hash) job .next next =
      .ok (.error (.rejected reason))) :
    reason = .receipt ∨ OriginalInstallerObligation header.scope.prepared completed reason := by
  let p := header.scope.prepared
  have evaluated := historyRunSound Blake2b256.hash job .parent _ old
  have finished := historyRunSound Blake2b256.hash job .next _ new
  have parentPlan : CheckedHistory.planCompleted p notes.selected completed header.combined = .ok parent := by
    unfold planHistory Except.mapError at planned
    split at planned
    · cases planned
    · rename_i result chosen
      cases Except.ok.inj planned
      exact chosen
  unfold CheckedHistory.planCompleted at parentPlan
  cases receipt : header.combined.all (fun value => completed.blockCommitment == some value) with
  | false => simp [require,receipt] at parentPlan
  | true =>
    cases checked : expectedCommitment p completed.sapling.root completed.blockCommitment with
    | false => simp [p, require,receipt,show expectedCommitment header.scope.prepared completed.sapling.root
        completed.blockCommitment = false from checked] at parentPlan
    | true =>
      change expectedCommitment header.scope.prepared completed.sapling.root completed.blockCommitment = true at checked
      have ⟨oldPlan,candidate,same⟩ : ∃ (oldPlan : Plan Frontier) (candidate : Option (CheckedHistory.Window × Node)), parent =
          oldPlan.bind (fun retained => .done ((CheckedHistory.nextPlan (p.before.height+1) retained candidate).bind
            (fun history => .done (CheckedHistory.install p completed history)))) := by
        cases shape : completedHistory p completed with
        | error e => simp [p, require, receipt, checked, shape] at parentPlan
        | ok h =>
          cases plan : CheckedHistory.retainedPlan p.before notes.selected.retained with
          | error e => simp [p, require, receipt, checked, shape, plan] at parentPlan
          | ok oldPlan =>
            cases leaf : CheckedHistory.candidateLeaf p completed notes.selected.next with
            | error e => simp [p, require, receipt, checked, shape, plan, leaf] at parentPlan
            | ok candidate =>
              refine ⟨oldPlan,candidate,?_⟩
              simpa [p, CheckedHistory.planCompleted, require, receipt, checked, shape, plan, leaf] using parentPlan.symm
      rw [same] at evaluated
      have evaluated := (Plan.eval_bind Blake2b256.hash oldPlan _).symm.trans evaluated
      cases retainedAt : Plan.eval Blake2b256.hash oldPlan with
      | error e => simp [retainedAt] at evaluated
      | ok retained =>
        have same : next = (CheckedHistory.nextPlan (p.before.height+1) retained candidate).bind
            (fun history => .done (CheckedHistory.install p completed history)) := by
          simpa [retainedAt,Plan.eval] using evaluated.symm
        rw [same] at finished
        have finished := (Plan.eval_bind Blake2b256.hash _ _).symm.trans finished
        cases historyAt : Plan.eval Blake2b256.hash (CheckedHistory.nextPlan (p.before.height+1) retained candidate) with
        | error e => simp [historyAt] at finished
        | ok history =>
          have ran : CheckedHistory.install p completed history = .error (.rejected reason) := by
            simpa [historyAt,Plan.eval] using finished
          unfold CheckedHistory.install at ran
          cases shaped : completedHistory p { completed with history := history } with
          | error e => simp [shaped] at ran
          | ok h =>
            by_cases same : completed.history = history
            · subst history
              have u : {completed with history := completed.history} = completed := by cases completed; rfl
              rw [u] at ran shaped
              cases installer : acceptPrepared p completed with
              | ok child => simp [shaped,installer] at ran
              | error e =>
                have same : e = reason := by simpa [shaped,installer] using ran
                exact installerObligation ⟨_,shaped⟩ checked (same ▸ installer)
            · simp [shaped,same] at ran

private theorem headerChecked_scope {job scope header}
    (checked : checkHeaderM (m := Id) (Blake2b256.Batch.ideal IndexedInterpretations.blake) job scope = .ok header) :
    header.scope = scope := by
  unfold checkHeaderM at checked
  split at checked
  · split at checked
    · cases checked
    · rename_i history present
      change (match Zcash.Commitments.HistoryAuthorization.combineM (m := Id)
          (Blake2b256.Batch.ideal IndexedInterpretations.blake) job history.root scope.commitments.authorizationRoot with
        | .error e => .error (.historyAuthorization e)
        | .ok combined => if scope.prepared.block.commitment = combined then .ok ⟨scope,some combined⟩
          else .error .headerCommitment : Except MixedBlockValidation.Error HeaderChecked) = .ok header at checked
      split at checked
      · cases checked
      · split at checked <;> cases checked
        rfl
  · cases checked
    rfl

set_option maxHeartbeats 1500000 in
private theorem originalCompletion_of_model {p : Providers} {scope : MixedBlockValidation.Prepared}
    {calls : Exchanges Transport} {job : Nat} {ready : SproutReady scope} {reason : RejectReason}
    (mode : p.receiptMode.localSapling = true)
    (failed : boundModel IndexedInterpretations p.receiptMode job calls.noteJob scope calls.receipts (some ready) =
      .error (.completion reason)) (receipt : reason ≠ .receipt) (native : reason ≠ .nativeInvalid) :
    ∃ (completed : Completion) (prior : BeforeHistory IndexedInterpretations p.receiptMode job calls.noteJob scope
      calls.receipts ready completed), OriginalCompletionObligation prior reason := by
  unfold boundModel MixedBlockValidation.finishBoundM MixedBlockValidation.withHistoryPlanM at failed
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure] at failed
  let exchange := Blake2b256.Batch.ideal Blake2b256.hash
  cases headerAt : checkHeaderM (m := Id) exchange job scope with
  | error e =>
    have h : e = .completion reason := by simpa [exchange, headerAt] using failed
    rw [h] at headerAt
    unfold checkHeaderM at headerAt
    split at headerAt
    · split at headerAt
      · cases headerAt
      · rename_i history _
        change ((match Zcash.Commitments.HistoryAuthorization.combineM (m := Id)
            exchange job history.root scope.commitments.authorizationRoot with
          | .error e => .error (.historyAuthorization e)
          | .ok digest => if scope.prepared.block.commitment = digest then .ok ⟨scope,some digest⟩
              else .error .headerCommitment) : Except MixedBlockValidation.Error HeaderChecked) =
                .error (.completion reason) at headerAt
        split at headerAt
        · cases headerAt
        · split at headerAt <;> cases headerAt
    · cases headerAt
  | ok header =>
    simp only [exchange, headerAt] at failed
    cases saplingAt : SaplingTreeStaged.run (m := Id) (SaplingTreeStaged.idealExchange Pedersen.Protocol.tree)
        (saplingContext calls.noteJob scope) (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) with
    | error e => simp [saplingAt] at failed
    | ok tree =>
      cases tree with
      | error e => simp [saplingAt] at failed
      | ok sapling =>
        simp only [saplingAt, Except.mapError] at failed
        cases notesAt : planNotesFor p.receiptMode scope calls.receipts with
        | error e =>
          have same : e = .completion reason := by simpa [notesAt] using failed
          exact ((planNotes_not_semantic (same ▸ notesAt)).elim receipt native).elim
        | ok notes =>
          cases modernAt : checkModernForM (m := Id) p.receiptMode exchange job scope calls.receipts with
          | error e => simp [notesAt, exchange, modernAt] at failed
          | ok mw =>
            cases scriptAt : ScriptExecution.checkM (m := Id) exchange job scope.commitments.projection
                scope.prepared calls.receipts with
            | error e => simp [notesAt, exchange, modernAt, scriptAt] at failed
            | ok u =>
              cases u
              cases legacyAt : checkV4ForM (m := Id) p.receiptMode exchange job scope calls.receipts with
              | error e => simp [notesAt, exchange, modernAt, scriptAt, legacyAt] at failed
              | ok lw =>
                cases lw
                cases mw
                cases joinsAt : JoinSplitPlan.checkM (m := Id) MixedBlockValidation.joinSplitSha exchange job
                    scope.prepared scope.commitments.projection calls.receipts with
                | error e => simp [notesAt, exchange, modernAt, scriptAt, legacyAt, joinsAt] at failed
                | ok joins =>
                  simp only [notesAt, exchange, modernAt, scriptAt, legacyAt, joinsAt] at failed
                  cases noteAt : NoteTreeStaged.run (m := Id) (NoteTreeStaged.idealExchange Sinsemilla.tree)
                      (noteContext calls.noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) with
                  | error e => simp [noteAt] at failed
                  | ok tree =>
                    cases tree with
                    | error e => simp [noteAt] at failed
                    | ok modern =>
                      cases compareAt : compareSapling modern sapling with
                      | error e =>
                        have same : e = .completion reason := by simpa [noteAt, compareAt] using failed
                        rw [same] at compareAt
                        unfold compareSapling at compareAt
                        split at compareAt <;> cases compareAt
                      | ok compared =>
                        cases sproutAt : selectSprout (some ready) compared with
                        | error e =>
                          have same : e = .completion reason := by simpa [noteAt, compareAt, sproutAt] using failed
                          rw [same] at sproutAt
                          simp only [selectSprout, compareSprout] at sproutAt
                          split at sproutAt <;> (try split at sproutAt) <;> cases sproutAt
                        | ok completed =>
                          have sameScope := headerChecked_scope headerAt
                          let pr : BeforeHistory IndexedInterpretations p.receiptMode job calls.noteJob scope
                              calls.receipts ready completed := {
                            header := header
                            notes := notes
                            sapling := sapling
                            inventory := joins
                            modernTrees := modern
                            compared := compared
                            headerChecked := headerAt
                            saplingRun := saplingAt
                            notesPlan := by unfold NotesBeforeInstall; exact notesAt
                            modernAbsent := mode
                            modernRows := by
                              simp only [checkModernForM,mode,ite_true,checkNoAttachment] at modernAt
                              split at modernAt <;> cases modernAt
                              assumption
                            legacyRows := by
                              simp only [checkV4ForM,mode,ite_true,checkNoAttachment] at legacyAt
                              split at legacyAt <;> cases legacyAt
                              assumption
                            script := scriptAt
                            joins := joinsAt
                            noteRun := noteAt
                            compare := compareAt
                            sproutSelected := sproutAt
                            scopeBound := sameScope
                          }
                          refine ⟨completed,pr,?_⟩
                          cases parentAt : planHistory header notes completed with
                          | error e =>
                            have same : e = .completion reason := by
                              simpa [noteAt, compareAt, sproutAt, parentAt] using failed
                            rcases planHistory_rejects (same ▸ parentAt) with ⟨rfl,agreement,bad⟩ | impossible
                            · exact .commitment (by simpa [pr] using agreement) (sameScope ▸ bad)
                            · exact (receipt impossible).elim
                          | ok parent =>
                            let hs := HistoryStaged.idealExchange Blake2b256.hash
                            cases nextAt : HistoryStaged.run (m := Id) hs job .parent parent with
                            | error e => simp [noteAt, compareAt, sproutAt, parentAt, hs, nextAt] at failed
                            | ok next =>
                              cases installedAt : HistoryStaged.run (m := Id) hs job .next next with
                              | error e => simp [noteAt, compareAt, sproutAt, parentAt, hs, nextAt, installedAt] at failed
                              | ok installed =>
                                cases installed with
                                | ok child => simp [noteAt, compareAt, sproutAt, parentAt, hs, nextAt, installedAt] at failed
                                | error e =>
                                  have same : historyFailure e = .completion reason := by
                                    simpa [noteAt, compareAt, sproutAt, parentAt, hs, nextAt, installedAt] using failed
                                  have eq := completionError same
                                  rcases installedObligation parentAt nextAt (eq ▸ installedAt) with impossible | found
                                  · exact (receipt impossible).elim
                                  · exact .install (sameScope ▸ found)

/-- Recover a commitment or installer rule on the original finalization.
Successful Script, Sapling and history are not assumptions: only the
strictly earlier selected checks are read out of the reached prefix. -/
theorem originalCompletion_of_finish {p scope calls job ready token reason}
    (full : p.actionMode = .fullLocal)
    (mode : p.receiptMode = .actionFull true)
    (choice : p.actionMode.receiptMode p.localSapling.isSome = p.receiptMode)
    (failed : LocalSource.originalDecisionFinish p scope token calls job ready = .error (.validation (.completion reason)))
    (receipt : reason ≠ .receipt) (native : reason ≠ .nativeInvalid) :
    ∃ (completed : Completion) (prior : BeforeHistory IndexedInterpretations p.receiptMode job calls.noteJob scope
      calls.receipts ready completed), OriginalCompletionObligation prior reason := by
  have actionOk {m : Ironwood.ProofMode} (tk : Ironwood.Preauthorized p.checkAction m scope)
      (isFull : m = .fullLocal) : ∃ a, tk.action = .ok a := by
    subst m
    cases tk with
    | full => exact ⟨_,rfl⟩
    | deferred impossible => exact (impossible rfl).elim
  obtain ⟨action, actionAt⟩ := actionOk token full
  unfold LocalSource.originalDecisionFinish Ironwood.finishPreauthorizedM Ironwood.finishWithActionM at failed
  simp only [actionAt, choice] at failed
  cases saplingAt : Ironwood.checkSapling p.localSapling scope with
  | error e =>
    have same : e = .validation (.completion reason) := by
      simp only [saplingAt] at failed
      exact Except.error.inj failed
    rw [same] at saplingAt
    unfold Ironwood.checkSapling at saplingAt
    split at saplingAt
    · cases saplingAt
    · rename_i selected _
      cases checked : SaplingGroth16.checkLocal selected scope <;> simp [checked] at saplingAt
  | ok sapling =>
    cases guardAt : Ironwood.sproutGuard p.receiptMode scope calls.receipts (some ready) with
    | error e =>
      simp only [saplingAt, guardAt] at failed
      have same : e = .validation (.completion reason) := Except.error.inj failed
      rw [same] at guardAt
      unfold Ironwood.sproutGuard at guardAt
      simp only [Option.isSome_some, ite_true] at guardAt
      obtain ⟨_,bad,h⟩ := mapError_error guardAt
      cases h
      unfold checkSproutRefusalFor at bad
      split at bad <;> (try split at bad) <;> cases bad
    | ok u =>
      cases u
      simp only [saplingAt, guardAt] at failed
      change Ironwood.complete p.actionMode sapling action
        (boundModel IndexedInterpretations p.receiptMode job calls.noteJob scope calls.receipts (some ready)) =
          .error (.validation (.completion reason)) at failed
      cases decided : boundModel IndexedInterpretations p.receiptMode job calls.noteJob scope calls.receipts (some ready) with
      | error error =>
        have same : error = .completion reason := by simpa [Ironwood.complete, decided] using failed
        exact originalCompletion_of_model (by rw [mode]; rfl) (same ▸ decided) receipt native
      | ok a => simp [Ironwood.complete, full, decided] at failed

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
