import Zcash.Validation.Historical.Exec
import Zcash.Validation.Historical.MixedBlockCommitmentsExec
import Zcash.Validation.Historical.MixedBlockCommitmentsStaged
import Zcash.Validation.Historical.MixedBlockValidationSpec
import Zcash.Commitments.HistoryAuthorization.Exec

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical

/-- Failures introduced by the source-bound mixed-block adapter. Existing
preparation and completion failures retain their original error values, while
the staged constructor keeps its own checked-transport error distinct. -/
inductive Error where
  | commitments (error : MixedBlockCommitments.Error)
  | staged (error : MixedBlockCommitments.Staged.Error)
  | transactionRoot
  | policy (selection : PolicySelection)
  | policyMismatch
  | prepare (error : RuleError)
  | missingParentHistory
  | historyAuthorization (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | headerCommitment
  | combinedReceipt
  | completion (error : RejectReason)
  deriving DecidableEq

open Zcash.Primitives.Blake2b256.Batch (Reply Request)
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError


/-- Resolve the next-height policy from the checked profile rather than from a
transaction format or a caller-provided era. -/
def selectNextPolicy (state : State) : Except Error Policy :=
  match selectPolicy state.profile (candidate state) with
  | .selected selected => .ok selected
  | selection => .error (.policy selection)

/-- Prepare the existing historical validator on the block assembled by the
mixed commitment constructor. This is a component entry point for a staged
constructor; it validates root and policy bindings but makes no source claim
about a caller-supplied `Result`. -/
def prepareFromResult (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) : Except Error Prepared := do
  if commitments.transactionTree.root != commitments.projection.block.merkleRoot then
    .error .transactionRoot
  let selected ← selectNextPolicy state
  let prepared ← (prepareBlock state commitments.projection.block receivedAt).mapError .prepare
  if prepared.era ≠ selected.era ∨ prepared.effective ≠ selected then
    .error .policyMismatch
  pure ⟨commitments, selected, prepared⟩

/-- Check the source-derived history-and-authorization header component with a
pure BLAKE2b interpretation. The retained parent is read before any completion
or epoch installation. -/
def checkHeader (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) : Except Error HeaderChecked :=
  match scope.selected.headerRoot with
  | .historyAndAuthorization =>
      match scope.prepared.before.history with
      | none => .error .missingParentHistory
      | some parent =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake parent.root
            scope.commitments.authorizationRoot
          if scope.prepared.block.commitment = combined then
            .ok ⟨scope, some combined⟩
          else .error .headerCommitment
  | _ => .ok ⟨scope, none⟩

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


private def checkCombinedReceipt (computed received : Option Hash32) : Except Error Unit :=
  match computed with
  | none => .ok ()
  | some combined =>
      if received = some combined then .ok () else .error .combinedReceipt

/-- Complete the unchanged native receipt plan only after the caller has a
header component checked by `checkHeader` or `checkHeaderM`. -/
private def finishChecked (checked : HeaderChecked) (receipts : List Receipt) : Except Error Accepted := do
  let completion ← (completeReceipts checked.scope.prepared checked.scope.prepared.jobs receipts 0)
    |>.mapError .completion
  checkCombinedReceipt checked.combined completion.blockCommitment
  let after ← (acceptPrepared checked.scope.prepared completion).mapError .completion
  pure ⟨checked, receipts, completion, after⟩

private theorem finishChecked_success_steps (checked : HeaderChecked) (receipts : List Receipt)
    (result : Accepted) (accepted : finishChecked checked receipts = .ok result) :
    result.checked = checked ∧ result.receipts = receipts ∧
      completeReceipts checked.scope.prepared checked.scope.prepared.jobs receipts 0 = .ok result.completion ∧
      acceptPrepared checked.scope.prepared result.completion = .ok result.after := by
  cases completed : completeReceipts checked.scope.prepared checked.scope.prepared.jobs receipts 0 with
  | error error => simp [finishChecked, completed] at accepted
  | ok completion =>
      cases agreement : checkCombinedReceipt checked.combined completion.blockCommitment with
      | error error => simp [finishChecked, completed, agreement] at accepted
      | ok _ =>
          cases installed : acceptPrepared checked.scope.prepared completion with
          | error error => simp [finishChecked, completed, agreement, installed] at accepted
          | ok after =>
              have same : ⟨checked, receipts, completion, after⟩ = result := by
                simpa [finishChecked, completed, agreement, installed] using accepted
              subst result
              exact ⟨rfl, rfl, rfl, by simpa [installed]⟩


/-- Pure completion route. It leaves the existing pre-NU5 commitment cases to
`acceptPrepared`, while requiring the source-derived combined value in the
history-and-authorization case. -/
def finish (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (receipts : List Receipt) : Except Error Accepted := do
  let checked ← checkHeader blake scope
  finishChecked checked receipts

/-- The private completion entry point is reached only after header checking.
Expose execution equations for refinement without exposing a bypass API. -/
theorem finish_success_steps
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (scope : Prepared)
    (receipts : List Receipt) (result : Accepted)
    (accepted : finish blake scope receipts = .ok result) :
    checkHeader blake scope = .ok result.checked ∧ result.checked.scope = scope ∧
      result.receipts = receipts ∧
      completeReceipts result.checked.scope.prepared result.checked.scope.prepared.jobs receipts 0 =
        .ok result.completion ∧
      acceptPrepared result.checked.scope.prepared result.completion = .ok result.after := by
  cases header : checkHeader blake scope with
  | error error => simp [finish, header] at accepted
  | ok checked =>
      have finished : finishChecked checked receipts = .ok result := by
        simpa [finish, header] using accepted
      obtain ⟨sameChecked, sameReceipts, completed, installed⟩ :=
        finishChecked_success_steps checked receipts result finished
      refine ⟨by rw [sameChecked], ?_, sameReceipts, ?_, ?_⟩
      · rw [sameChecked]
        exact checkHeader_success_scope blake scope checked header
      · simpa only [sameChecked] using completed
      · simpa only [sameChecked] using installed

/-- Execute the component header check through the associated BLAKE2b batch
interface. Transport checking remains inside `combineM`; truthfulness is a
separate premise of its refinement theorem. -/
def checkHeaderM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (scope : Prepared) : m (Except Error HeaderChecked) :=
  match scope.selected.headerRoot with
  | .historyAndAuthorization =>
      match scope.prepared.before.history with
      | none => pure (.error .missingParentHistory)
      | some parent => do
          match ← Zcash.Commitments.HistoryAuthorization.combineM exchange job parent.root
              scope.commitments.authorizationRoot with
          | .error error => pure (.error (.historyAuthorization error))
          | .ok combined =>
              if scope.prepared.block.commitment = combined then
                pure (.ok ⟨scope, some combined⟩)
              else pure (.error .headerCommitment)
  | _ => pure (.ok ⟨scope, none⟩)

/-- Staged completion uses the same checked-plan consumer as the pure route;
it never accepts a combined value supplied outside the associated batch call. -/
def finishM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (scope : Prepared) (receipts : List Receipt) : m (Except Error Accepted) := do
  match ← checkHeaderM exchange job scope with
  | .error error => pure (.error error)
  | .ok checked => pure (finishChecked checked receipts)

/-- Staged exact construction followed immediately by the same root, policy,
and preparation guards as `prepareFromResult`. No caller-supplied projection
or commitment result enters this route. -/
def prepareExactM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blakeExchange : List Request → m (List Reply)) (job : Nat) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) : m (Except Error Prepared) := do
  match ← MixedBlockCommitments.Staged.decodeExactM shaExchange blakeExchange job cursor with
  | .error error => pure (.error (.staged error))
  | .ok commitments => pure (prepareFromResult state commitments receivedAt)

/-- Decode original bytes once, construct both commitment trees, check their
transaction root against the original header, and only then enter preparation. -/
def prepare (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) : Except Error Prepared := do
  let commitments ← MixedBlockCommitments.decodeExact sha blake cursor |>.mapError .commitments
  prepareFromResult state commitments receivedAt

/-- Full pure source-bound validation. Receipt jobs not related to the new
commitment are still checked by the existing completion path; their
cryptographic validity is deliberately not claimed by this endpoint. -/
def validateExact (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) : Except Error Accepted := do
  let scope ← prepare sha blake state cursor receivedAt
  finish blake scope (receipts scope.prepared)

end Zcash.Validation.Historical.MixedBlockValidation
