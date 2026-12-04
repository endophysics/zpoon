import Zcash.Validation.Historical.CompletionProofs
import Zcash.Validation.Historical.MixedBlockCommitmentsProofs
import Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import Zcash.Validation.Historical.MixedBlockValidationExec
import Zcash.Commitments.HistoryAuthorization.Proofs

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical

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
  obtain ⟨header, sameScope, sameReceipts, completed, installed⟩ :=
    finish_success_steps blake scope receipts result accepted
  refine ⟨?_, checkHeader_success_source blake scope result.checked header, ?_, ?_⟩
  · simpa only [sameScope] using preparedSource
  · rw [sameReceipts]
    exact completeReceipts_success_source_completion _ _ _ _ _ completed
  · exact acceptPrepared_success_completion_rules _ _ _ installed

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
                refine ⟨rfl, roots, ?_, ?_, ?_⟩
                · simpa using selection
                · exact prepareBlock_success_binding state commitments.projection.block receivedAt prepared preparation
                · exact policy
              · simp [prepareFromResult, selectNextPolicy, roots, selection, preparation, era, policy] at accepted
            · simp [prepareFromResult, selectNextPolicy, roots, selection, preparation, era] at accepted
        | error error => simp [prepareFromResult, selectNextPolicy, roots, selection, preparation] at accepted
    | invalidDeployment => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
    | unresolvedCandidate => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
    | unsupportedNu7 => simp [prepareFromResult, selectNextPolicy, roots, selection] at accepted
  · simp [prepareFromResult, roots] at accepted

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
  obtain ⟨sameCommitments, roots, selection, prepared, policy⟩ :=
    prepareFromResult_success state commitments receivedAt scope accepted
  exact ⟨by simpa [sameCommitments] using source, by simpa [sameCommitments] using roots,
    selection, by simpa [sameCommitments] using prepared, policy⟩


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

/-- Staging the final combination preserves all subsequent receipt and
installation checks when the BLAKE2b exchange is truthful. -/
theorem finishM_truthful (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (exchange requests))
    (job : Nat) (scope : Prepared) (receipts : List Receipt) :
    finishM (m := Id) exchange job scope receipts = finish blake scope receipts := by
  have bindId {α β : Type} (value : α) (next : α → Id β) : value >>= next = next value := rfl
  unfold finishM finish
  rw [bindId, checkHeaderM_truthful blake exchange truth job scope]
  cases checkHeader blake scope <;> rfl

/-- The two checked stages used by the compiled probe establish the
whole-source and actual-parent validation relation, with the same residual
native receipt premises as the pure adapter. -/
theorem staged_success_source
    (sha : Zcash.Primitives.Sha256.Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (job : Nat) (state : State) {cursor : Zcash.Encoding.Fields.Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : MixedBlockCommitments.Staged.ResourceBound plan) (receivedAt : Nat)
    (scope : Prepared) (receipts : List Receipt) (result : Accepted)
    (prepared : prepareExactM (m := Id) shaExchange blakeExchange job state cursor receivedAt = .ok scope)
    (accepted : finishM (m := Id) blakeExchange job scope receipts = .ok result) :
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
        ((finishM_truthful blake blakeExchange blakeTruth job scope receipts) ▸ accepted)

end Zcash.Validation.Historical.MixedBlockValidation
