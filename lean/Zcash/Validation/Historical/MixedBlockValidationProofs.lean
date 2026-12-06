import Zcash.Validation.Historical.AdmissionProofs
import Zcash.Validation.Historical.CompletionProofs
import Zcash.Validation.Historical.HistoryChainProofs
import Zcash.Validation.Historical.MixedBlockCommitmentsProofs
import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import Zcash.Validation.Historical.MixedBlockValidationExec
import Zcash.Commitments.HistoryAuthorization.Proofs

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request Truthful)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

/-- A successful pure component check relates the selected header rule to the
retained parent and the exact computed authorization root. -/
theorem checkHeader_success_source (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (checked : HeaderChecked)
    (accepted : checkHeader blake scope = .ok checked) : HeaderSource blake checked := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeader, selected, parent] at accepted
      | some history =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake history.root
            scope.commitments.authorizationRoot
          by_cases agrees : scope.prepared.block.commitment = combined
          · have same : ⟨scope, some combined⟩ = checked := by
              simpa [checkHeader, selected, parent, combined, agrees] using accepted
            subst checked
            simp only [HeaderSource, selected]
            exact ⟨history, combined, parent, rfl, rfl, agrees⟩
          · simp [checkHeader, selected, parent, combined, agrees] at accepted
  | unchecked =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | sapling =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | activationZero =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
  | parentHistory =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      subst checked
      simp [HeaderSource, selected]
private theorem checkHeader_success_scope (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (checked : HeaderChecked)
    (accepted : checkHeader blake scope = .ok checked) : checked.scope = scope := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeader, selected, parent] at accepted
      | some history =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake history.root
            scope.commitments.authorizationRoot
          by_cases agrees : scope.prepared.block.commitment = combined
          · have same : ⟨scope, some combined⟩ = checked := by
              simpa [checkHeader, selected, parent, combined, agrees] using accepted
            exact (congrArg HeaderChecked.scope same).symm
          · simp [checkHeader, selected, parent, combined, agrees] at accepted
  | unchecked =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | sapling =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | activationZero =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm
  | parentHistory =>
      have same : ⟨scope, none⟩ = checked := by
        simpa [checkHeader, selected] using accepted
      exact (congrArg HeaderChecked.scope same).symm

/-- Exact execution equations include the checked history finalizer and the
receipt value that agreed with the independently computed combined digest. -/
theorem finish_success_steps (blake : Zcash.Primitives.Blake2b256.Interpretation) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted) (accepted : finish blake scope receipts = .ok result) :
    checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧
      completeReceipts scope.prepared scope.prepared.jobs receipts 0 = .ok result.completion ∧
      result.checked.combined.all (fun value => result.completion.blockCommitment == some value) = true ∧
      CheckedHistory.finalize blake scope.prepared receipts = .ok result.after := by
  cases header : checkHeader blake scope with
  | error error => simp [finish, header] at accepted
  | ok checked =>
    cases planEq : CheckedHistory.planFinalization scope.prepared receipts checked.combined with
    | error error => simp [finish, header, planEq] at accepted
    | ok planned =>
      obtain ⟨completion, parent⟩ := planned
      cases parentEval : Plan.eval blake parent with
      | error error => simp [finish, header, planEq, parentEval] at accepted
      | ok next =>
        cases nextEval : Plan.eval blake next with
        | error error => simp [finish, header, planEq, parentEval, nextEval] at accepted
        | ok installed =>
          cases installedEq : installed with
          | error error => simp [finish, header, planEq, parentEval, nextEval, installedEq] at accepted
          | ok after =>
            have same : (⟨checked, receipts, completion, after⟩ : Accepted) = result := by
              simpa [finish, header, planEq, parentEval, nextEval, installedEq] using accepted
            subst result
            obtain ⟨folded, combined, ordinary⟩ := CheckedHistory.planFinalization_success planEq
            exact ⟨rfl, checkHeader_success_scope blake scope checked header, rfl, folded, combined, by
              simp [CheckedHistory.finalize, ordinary, parentEval, nextEval, installedEq]⟩

/-- Pure completion composes the checked original header with receipt
association and the existing accepted-state rules. -/
theorem finish_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted)
    (preparedSource : PreparedSource sha blake state cursor receivedAt scope)
    (accepted : finish blake scope receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  obtain ⟨header, sameScope, sameReceipts, completed, combined, finalized⟩ :=
    finish_success_steps blake scope receipts result accepted
  obtain ⟨completion, sameFold, installed⟩ := CheckedHistory.finalize_success_completion finalized
  have sameCompletion : completion = result.completion := Except.ok.inj (sameFold.symm.trans completed)
  subst completion
  refine ⟨?_, checkHeader_success_source blake scope result.checked header, ?_, combined, ?_⟩
  · simpa only [sameScope] using preparedSource
  · simpa only [sameScope, sameReceipts] using completeReceipts_success_source_completion _ _ _ _ _ completed
  · simpa only [sameScope] using acceptPrepared_success_completion_rules _ _ _ installed

/-- The state installed by exact mixed completion extends the interpreted
history over this same block and its installed pool roots. It needs the
parent's ancestry; no native history-append interpretation is required. -/
theorem finish_success_history
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted) (blocks : List CheckedHistory.AcceptedOccurrence)
    (prepared : PreparedSource sha blake state cursor receivedAt scope)
    (ancestry : CheckedHistory.HistoryOf blake blocks state)
    (accepted : finish blake scope receipts = .ok result) :
    CheckedHistory.HistoryOf blake (blocks ++ [
      ⟨cursor.bytes.extract cursor.position cursor.limit, result.commitments.projection.block,
        state.height + 1, CheckedHistory.PoolRoots.ofState result.after⟩]) result.after := by
  obtain ⟨_, sameScope, _, _, _, finalized⟩ := finish_success_steps blake scope receipts result accepted
  have binding := prepared.binding
  have prior : CheckedHistory.HistoryOf blake blocks scope.prepared.before := binding.1.symm ▸ ancestry
  have interpreted := CheckedHistory.finalize_epoch_step
    (cursor.bytes.extract cursor.position cursor.limit) prior finalized
  simpa only [Accepted.commitments, sameScope, binding.1, binding.2.1] using interpreted

/-- The shared execution decomposition used by both source construction and
the public operational bridge. -/
private theorem prepareFromResult_success_steps (state : State)
    (commitments : MixedBlockCommitments.Result) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    scope.commitments = commitments ∧
      commitments.transactionTree.root = commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected scope.selected ∧
          PreparationBinding state commitments.projection.block scope.prepared ∧
            scope.prepared.effective = scope.selected ∧
              prepareBlock state commitments.projection.block receivedAt = .ok scope.prepared := by
  by_cases roots : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  · cases selection : selectPolicy state.profile (candidate state) with
    | selected selected =>
        cases preparation : prepareBlock state commitments.projection.block receivedAt with
        | ok prepared =>
            by_cases era : prepared.era = selected.era
            · by_cases policy : prepared.effective = selected
              · have same : ⟨commitments, selected, prepared⟩ = scope := by
                  simpa [prepareFromResult, selectNextPolicy, roots, selection, preparation, era, policy]
                    using accepted
                cases same
                refine ⟨rfl, roots, ?_, ?_, policy, rfl⟩
                · simp
                · exact prepareBlock_success_binding state commitments.projection.block receivedAt prepared preparation
              · simp [prepareFromResult, selectNextPolicy, roots, selection, preparation, era, policy] at accepted
            · simp [prepareFromResult, selectNextPolicy, roots, selection, preparation, era] at accepted
        | error error => simp [prepareFromResult, selectNextPolicy, roots, selection, preparation] at accepted
    | invalidDeployment => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
    | unresolvedCandidate => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
    | unsupportedNu7 => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
  · simp [prepareFromResult, roots] at accepted

/-- Successful component preparation establishes all executable guards, but
requires a separate exact-source premise before it can be treated as an
original-byte construction. -/
theorem prepareFromResult_success (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    scope.commitments = commitments ∧
      commitments.transactionTree.root = commitments.projection.block.merkleRoot ∧
        selectPolicy state.profile (candidate state) = .selected scope.selected ∧
          PreparationBinding state commitments.projection.block scope.prepared ∧
            scope.prepared.effective = scope.selected := by
  obtain ⟨sameCommitments, roots, selection, binding, policy, _⟩ :=
    prepareFromResult_success_steps state commitments receivedAt scope accepted
  exact ⟨sameCommitments, roots, selection, binding, policy⟩

/-- Mixed preparation success retains the exact ordinary preparation call on
the same source-derived candidate and the actual receipt time. -/
theorem prepareFromResult_success_preparation (state : State)
    (commitments : MixedBlockCommitments.Result) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  obtain ⟨sameCommitments, _, _, _, _, preparation⟩ :=
    prepareFromResult_success_steps state commitments receivedAt scope accepted
  simpa [sameCommitments] using preparation

/-- Pairing the component result with the central exact-source relation is the
point at which the contextual preparation becomes source-bound. -/
theorem prepareFromResult_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (commitments : MixedBlockCommitments.Result) (scope : Prepared)
    (source : MixedBlockCommitments.Source sha blake cursor commitments)
    (accepted : prepareFromResult state commitments receivedAt = .ok scope) :
    PreparedSource sha blake state cursor receivedAt scope := by
  obtain ⟨sameCommitments, roots, selection, binding, policy⟩ :=
    prepareFromResult_success state commitments receivedAt scope accepted
  have preparation := prepareFromResult_success_preparation state commitments receivedAt scope accepted
  refine {
    commitments := by simpa [sameCommitments] using source
    transactionRoot := by simpa [sameCommitments] using roots
    selectedPolicy := selection
    binding := by simpa [sameCommitments] using binding
    effectivePolicy := policy
    admission := ?_
  }
  exact prepareBlock_success_admission state scope.commitments.projection.block
    receivedAt scope.prepared preparation

/-- Exact construction followed by preparation is source-bound; this is the
only preparation theorem that turns a mixed commitment result into an
original-byte claim. -/
theorem prepare_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    PreparedSource sha blake state cursor receivedAt scope := by
  cases decoded : MixedBlockCommitments.decodeExact sha blake cursor with
  | error error => simp [prepare, decoded] at accepted
  | ok commitments =>
      have prepared : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepare, decoded] using accepted
      exact prepareFromResult_success_source sha blake state cursor receivedAt commitments scope
        (MixedBlockCommitments.decodeExact_sound sha blake decoded) prepared

/-- Pure raw preparation retains the exact ordinary preparation equation for
the source-derived block and received time. -/
theorem prepare_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    prepareBlock state scope.commitments.projection.block receivedAt = .ok scope.prepared := by
  cases decoded : MixedBlockCommitments.decodeExact sha blake cursor with
  | error error => simp [prepare, decoded] at accepted
  | ok commitments =>
      have scopedPreparation : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepare, decoded] using accepted
      exact prepareFromResult_success_preparation state commitments receivedAt scope scopedPreparation

/-- Pure raw preparation carries independent ordinary admission for the same
source-derived candidate and prepared aggregates. -/
theorem prepare_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) (scope : Prepared)
    (accepted : prepare sha blake state cursor receivedAt = .ok scope) :
    SourceBlockAdmission state scope.commitments.projection.block receivedAt scope.prepared.era
      scope.prepared.feeTotal scope.prepared.deferredNetChange scope.prepared.totalSubsidy
      scope.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state scope.commitments.projection.block receivedAt scope.prepared
    (prepare_success_preparation sha blake state cursor receivedAt scope accepted)

/-- Success of the public raw endpoint derives the exact block construction,
transaction-root/header equality, next-height policy, parent authorization
component, receipt association, and accepted completion rules for one result. -/
theorem validateExact_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake state cursor receivedAt receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  cases prepared : prepare sha blake state cursor receivedAt with
  | error error => simp [validateExact, prepared] at accepted
  | ok scope =>
      have finished : finish blake scope (receipts scope.prepared) = .ok result := by
        simpa [validateExact, prepared] using accepted
      exact finish_success_source sha blake state cursor receivedAt scope (receipts scope.prepared) result
        (prepare_success_source sha blake state cursor receivedAt scope prepared) finished

/-- Full raw validation preserves the ordinary preparation equation for the
scope actually installed by the accepted result. -/
theorem validateExact_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake state cursor receivedAt receipts = .ok result) :
    prepareBlock state result.commitments.projection.block receivedAt = .ok result.prepared := by
  cases prepared : prepare sha blake state cursor receivedAt with
  | error error => simp [validateExact, prepared] at accepted
  | ok scope =>
      have finished : finish blake scope (receipts scope.prepared) = .ok result := by
        simpa [validateExact, prepared] using accepted
      obtain ⟨_, sameScope, _, _, _, _⟩ := finish_success_steps blake scope
        (receipts scope.prepared) result finished
      have ordinary := prepare_success_preparation sha blake state cursor receivedAt scope prepared
      simpa only [Accepted.commitments, Accepted.prepared, sameScope] using ordinary

/-- Full raw validation exposes independent admission for the actual
source-derived candidate and its installed preparation aggregates. -/
theorem validateExact_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) (result : Accepted)
    (accepted : validateExact sha blake state cursor receivedAt receipts = .ok result) :
    SourceBlockAdmission state result.commitments.projection.block receivedAt result.prepared.era
      result.prepared.feeTotal result.prepared.deferredNetChange result.prepared.totalSubsidy
      result.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state result.commitments.projection.block receivedAt result.prepared
    (validateExact_success_preparation sha blake state cursor receivedAt receipts result accepted)

/-- With a truthful associated BLAKE2b reply, staged header checking is exactly
the pure header check; the result still carries no externally supplied combined
value. -/
theorem checkHeaderM_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (exchange requests))
    (job : Nat) (scope : Prepared) :
    checkHeaderM (m := Id) exchange job scope = checkHeader blake scope := by
  cases selected : scope.selected.headerRoot with
  | historyAndAuthorization =>
      cases parent : scope.prepared.before.history with
      | none => simp [checkHeaderM, checkHeader, selected, parent]
      | some history =>
          have combined := Zcash.Commitments.HistoryAuthorization.combineM_truthful blake exchange truth
            job history.root scope.commitments.authorizationRoot
          simp [checkHeaderM, checkHeader, selected, parent, combined]
  | unchecked => simp [checkHeaderM, checkHeader, selected]
  | sapling => simp [checkHeaderM, checkHeader, selected]
  | activationZero => simp [checkHeaderM, checkHeader, selected]
  | parentHistory => simp [checkHeaderM, checkHeader, selected]

/-- Successful staging refines pure completion when both independent primitive
channels are truthful. A width- and echo-checked digest is not that premise. -/
theorem finishM_success_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Request → List Reply) (truth : ∀ requests, Truthful blake requests (exchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies) (job : Nat) (scope : Prepared) (receipts : List Receipt)
    (result : Accepted)
    (accepted : finishM (m := Id) exchange historyExchange job scope receipts = .ok result) :
    finish blake scope receipts = .ok result := by
  have truthfulHeader := checkHeaderM_truthful blake exchange truth job scope
  cases header : checkHeader blake scope with
  | error error => simp [finishM, truthfulHeader, header] at accepted
  | ok checked =>
    cases plans : CheckedHistory.planFinalization scope.prepared receipts checked.combined with
    | error error => simp [finishM, truthfulHeader, header, plans] at accepted
    | ok planned =>
      obtain ⟨completion, parent⟩ := planned
      cases parentRun : HistoryStaged.run (m := Id) historyExchange job .parent parent with
      | error error => simp [finishM, truthfulHeader, header, plans, parentRun] at accepted
      | ok next =>
        cases nextRun : HistoryStaged.run (m := Id) historyExchange job .next next with
        | error error => simp [finishM, truthfulHeader, header, plans, parentRun, nextRun] at accepted
        | ok installed =>
          have parentEval := HistoryStaged.run_success_eval historyExchange historyTruth job .parent parentRun
          have nextEval := HistoryStaged.run_success_eval historyExchange historyTruth job .next nextRun
          cases installed with
          | error error => simp [finishM, truthfulHeader, header, plans, parentRun, nextRun] at accepted
          | ok after =>
            let value : Accepted := ⟨checked, receipts, completion, after⟩
            have staged : finishM (m := Id) exchange historyExchange job scope receipts = .ok value := by
              simp [finishM, truthfulHeader, header, plans, parentRun, nextRun, value]
            have direct : finish blake scope receipts = .ok value := by
              simp [finish, header, plans, parentEval, nextEval, value]
            exact direct.trans (staged.symm.trans accepted)

/-- The two checked stages used by the compiled probe establish the
whole-source and actual-parent validation relation, with the same residual
native receipt premises as the pure adapter. -/
theorem staged_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    (job : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange job scope receipts = .ok result) :
    Source sha blake state cursor receivedAt result := by
  cases decoded : MixedBlockCommitments.Staged.decodeExactM (m := Id) shaExchange blakeExchange job cursor with
  | error error => simp [prepareExactM, decoded] at prepared
  | ok commitments =>
      have raw := MixedBlockCommitments.Staged.decodeExactM_source
        sha blake shaExchange blakeExchange job planned count bound shaTruth blakeTruth decoded
      have scopedPreparation : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepareExactM, decoded] using prepared
      exact finish_success_source sha blake state cursor receivedAt scope receipts result
        (prepareFromResult_success_source sha blake state cursor receivedAt commitments scope raw scopedPreparation)
        (finishM_success_truthful blake blakeExchange blakeTruth historyExchange historyTruth job scope receipts result
          accepted)

/-- Truthful staged construction and completion retain the ordinary
preparation equation for the scope actually installed by the result. -/
theorem staged_success_preparation
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    (job : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange job scope receipts = .ok result) :
    prepareBlock state result.commitments.projection.block receivedAt = .ok result.prepared := by
  cases decoded : MixedBlockCommitments.Staged.decodeExactM (m := Id)
      shaExchange blakeExchange job cursor with
  | error error => simp [prepareExactM, decoded] at prepared
  | ok commitments =>
      have scopedPreparation : prepareFromResult state commitments receivedAt = .ok scope := by
        simpa [prepareExactM, decoded] using prepared
      have finished := finishM_success_truthful blake blakeExchange blakeTruth historyExchange historyTruth
        job scope receipts result accepted
      obtain ⟨_, sameScope, _, _, _, _⟩ := finish_success_steps blake scope receipts result finished
      have ordinary := prepareFromResult_success_preparation state commitments receivedAt scope scopedPreparation
      simpa only [Accepted.commitments, Accepted.prepared, sameScope] using ordinary

/-- Truthful staged construction and completion expose independent admission
for the exact source-derived candidate and the aggregates actually installed. -/
theorem staged_success_admission
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (historyExchange : HashCall → Request → Except HistoryStaged.Error (List Reply))
    (historyTruth : ∀ call request replies, historyExchange call request = .ok replies →
      Truthful blake [request] replies)
    (job : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange historyExchange job scope receipts = .ok result) :
    SourceBlockAdmission state result.commitments.projection.block receivedAt result.prepared.era
      result.prepared.feeTotal result.prepared.deferredNetChange result.prepared.totalSubsidy
      result.prepared.nextNsmValueBalance :=
  prepareBlock_success_admission state result.commitments.projection.block receivedAt result.prepared
    (staged_success_preparation sha blake shaExchange blakeExchange shaTruth blakeTruth historyExchange
      historyTruth job state planned count bound receivedAt scope receipts result prepared accepted)

end Zcash.Validation.Historical.MixedBlockValidation
