module

public import Zcash.Chain.Historical
public import Zcash.Chain.Historical.Spec
public import Zcash.Validation.Historical.AdmissionProofs
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Validation.Historical.Contracts

@[expose] public section

namespace Zcash.Chain.Historical

open Zcash.Types Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical


theorem acceptedStep_prepared_sound (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    SourcePreparedStep before block receivedAt prepared receipts after ∧ StateInvariant after := by
  have invariant := acceptedHistory_stateInvariant before reachable
  have binding := prepareBlock_success_binding before block receivedAt prepared preparation
  obtain ⟨folded, _, _, fees⟩ := prepareBlock_success_foldInvariant before block receivedAt prepared invariant preparation
  have admission := prepareBlock_success_admission before block receivedAt prepared preparation
  have vacancy := prepareBlock_success_vacant before block receivedAt prepared preparation
  refine ⟨⟨binding, admission, vacancy,
    sourcePreparedFold_no_output_overwrite before block prepared folded vacancy admission.shape.2.2.2,
    ?_, folded, fees,
    finalizePrepared_success_exact_shapes prepared receipts after finalization,
    finalizePrepared_success_completion prepared receipts after finalization⟩,
    acceptedStep_preserves_stateInvariant before block receivedAt prepared receipts after invariant preparation finalization⟩
  simpa only [binding.2.1] using prepareBlock_success_transactions before block receivedAt prepared preparation

/-- Every successfully prepared transaction carries the independently
height-selected Orchard proof-length property; it is recovered from admission,
not supplied as an additional native or history premise. -/
theorem acceptedStep_transaction_context (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    ∀ transaction ∈ block.transactions,
      SourceTransactionContext before.profile.consensus (before.height + 1) transaction := by
  have source :=
    (acceptedStep_prepared_sound before block receivedAt prepared receipts after reachable preparation finalization).1
  exact source.admission.transactionContexts

/-- The complete checked coinbase claim is retained by successful admission
alongside the per-transaction Orchard context. -/
theorem acceptedStep_checked_coinbase_claim (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    ∃ coinbase ordinary, block.transactions = coinbase :: ordinary ∧
      ∃ claimed, sourceCoinbaseOutputValue before.profile.consensus coinbase = some claimed ∧
        SourceCheckedCoinbaseClaim before.profile.consensus (before.height + 1) claimed prepared.feeTotal
          before.nsmValueBalance := by
  have source :=
    (acceptedStep_prepared_sound before block receivedAt prepared receipts after reachable preparation finalization).1
  obtain ⟨coinbase, ordinary, transactions, _, _, _, _, claimed, value, claim⟩ := source.admission.coinbase
  exact ⟨coinbase, ordinary, transactions, claimed, value, claim⟩

/-- One-way pure soundness for the supported projected header, transaction,
reward, pool, and state rules. Reachability discharges the local state and fee
invariants. Parser/primitive truth is deliberately absent from this layer. -/
theorem acceptedStep_sound (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    SourceBlockTransition before block receivedAt receipts after ∧ StateInvariant after :=
  let result := acceptedStep_prepared_sound before block receivedAt prepared receipts after reachable preparation finalization
  ⟨⟨prepared, result.1⟩, result.2⟩

/-- Accepted deferred state is the exact prepared signed-delta recurrence, not
an independently supplied post-finalization value. -/
theorem acceptedStep_deferred_recurrence (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    after.deferredValueBalance =
      before.deferredValueBalance + prepared.deferredNetChange := by
  obtain ⟨completion, _, accepted⟩ :=
    finalizePrepared_success_receipt_completion prepared receipts after finalization
  have installed := acceptPrepared_success_deferred_recurrence prepared completion after accepted
  simpa [(prepareBlock_success_binding before block receivedAt prepared preparation).1] using installed

/-- Accepted finalization installs exactly the checked prepared reserve. -/
theorem acceptedStep_nsm_recurrence (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after) :
    after.nsmValueBalance = prepared.nextNsmValueBalance := by
  obtain ⟨completion, _, accepted⟩ :=
    finalizePrepared_success_receipt_completion prepared receipts after finalization
  exact (acceptPrepared_success_nsm prepared completion after accepted).1

/-- Deferred changes are absent before NU6 even if older funding streams are
active, so the accepted state cannot accumulate them early. -/
theorem prepareBlock_success_deferred_zero_before_nu6 (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (preparation : prepareBlock before block receivedAt = .ok prepared)
    (beforeNu6 : activeAt before.profile.consensus.activations.nu6 (before.height + 1) = false) :
    prepared.deferredNetChange = 0 := by
  rw [(prepareBlock_success_admission before block receivedAt prepared preparation).deferredNetChange_eq,
    ← source_deferred_net_change_matches before.profile.consensus (before.height + 1) prepared.totalSubsidy]
  exact deferredNetChange_zero_before_nu6 before.profile.consensus (before.height + 1)
    prepared.totalSubsidy beforeNu6

/-- A zero signed deferred change is stable across an accepted step. -/
theorem acceptedStep_deferred_stable (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after)
    (zero : prepared.deferredNetChange = 0) :
    after.deferredValueBalance = before.deferredValueBalance := by
  rw [acceptedStep_deferred_recurrence before block receivedAt prepared receipts after preparation finalization, zero,
    Int.add_zero]

/-- A full accepted pre-NU6 step leaves deferred state unchanged. -/
theorem acceptedStep_deferred_stable_before_nu6 (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after)
    (beforeNu6 : activeAt before.profile.consensus.activations.nu6 (before.height + 1) = false) :
    after.deferredValueBalance = before.deferredValueBalance :=
  acceptedStep_deferred_stable before block receivedAt prepared receipts after preparation finalization
    (prepareBlock_success_deferred_zero_before_nu6 before block receivedAt prepared preparation beforeNu6)

/-- Deferred balance is nondecreasing during a NU6 interval only when the
activation disbursement is inactive. The premise deliberately does not hold at
the configured NU6.1 payout height. -/
theorem acceptedStep_deferred_monotone_without_disbursement (before : State) (block : Block)
    (receivedAt : Nat) (prepared : Prepared) (receipts : List Receipt) (after : State)
    (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after)
    (contributionNonnegative : 0 ≤
      sourceDeferredContribution before.profile.consensus (before.height + 1) prepared.totalSubsidy)
    (disbursementInactive : sourceDeferredDisbursement before.profile.consensus
      (before.height + 1) = 0) :
    before.deferredValueBalance ≤ after.deferredValueBalance := by
  have admitted := (acceptedStep_prepared_sound before block receivedAt prepared receipts after reachable
    preparation finalization).1.admission
  have netChange := admitted.deferredNetChange_eq
  rw [acceptedStep_deferred_recurrence before block receivedAt prepared receipts after preparation finalization,
    netChange, sourceDeferredNetChange, disbursementInactive]
  omega

/-- Scoped acceptance soundness relative to faithful original-byte projection
and the named per-kind native operations. It makes no completeness, networking,
fork-choice, or unqualified full-consensus claim. -/
theorem acceptedStep_native_sound (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (receivedAt : Nat) (prepared : Prepared)
    (receipts : List Receipt) (after : State) (reachable : AcceptedHistory before)
    (preparation : prepareBlock before block receivedAt = .ok prepared)
    (finalization : finalizePrepared prepared receipts = .ok after)
    (projection : FaithfulBlockProjection primitives raw block)
    (provider : HistoricalProviderContract primitives raw before block prepared receipts) :
    SourceRawBlockTransition primitives raw before block receivedAt receipts after ∧ StateInvariant after := by
  obtain ⟨step, invariant⟩ := acceptedStep_prepared_sound before block receivedAt prepared receipts after
    reachable preparation finalization
  exact ⟨⟨projection, prepared, step,
    native_meanings_from_exact_shapes primitives raw before block prepared receipts step.exactReceiptShapes provider⟩,
    invariant⟩

/-- Execution with the explicit boundary obligations carried at genesis and at
every accepted step. Its constructors contain only actual observations and
boundary premises, never the semantic conclusion. -/
inductive InterpretedExecutionHistory (primitives : HistoricalPrimitives) : State → Prop where
  | genesis (raw : ByteArray) (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      initializeGenesis profile block receipt = .ok state → FaithfulBlockProjection primitives raw block →
      SourceHeaderPrimitive primitives (genesisNativeContext raw profile block) receipt →
      InterpretedExecutionHistory primitives state
  | step (raw : ByteArray) (before : State) (block : Block) (receivedAt : Nat) (prepared : Prepared)
      (receipts : List Receipt) (after : State) :
      InterpretedExecutionHistory primitives before → prepareBlock before block receivedAt = .ok prepared →
      finalizePrepared prepared receipts = .ok after → FaithfulBlockProjection primitives raw block →
      HistoricalProviderContract primitives raw before block prepared receipts →
      InterpretedExecutionHistory primitives after


/-- The actual accepted-history corollary. A provider promise for just the
last block cannot establish this result. -/
theorem interpretedExecutionHistory_sound (primitives : HistoricalPrimitives) (state : State)
    (observed : InterpretedExecutionHistory primitives state) :
    AcceptedHistory state ∧ SourceAcceptedHistory primitives state ∧ StateInvariant state := by
  induction observed with
  | genesis raw profile block receipt state initialized projection provider =>
      exact ⟨.genesis profile block receipt state initialized,
        .genesis raw profile block receipt state (initializeGenesis_success_origin profile block receipt state initialized)
          projection provider, initializeGenesis_stateInvariant profile block receipt state initialized⟩
  | step raw before block receivedAt prepared receipts after ancestor preparation finalization projection provider ih =>
      obtain ⟨interpreted, invariant⟩ := acceptedStep_native_sound primitives raw before block receivedAt prepared
        receipts after ih.1 preparation finalization projection provider
      exact ⟨.step before block receivedAt prepared receipts after ih.1 preparation finalization,
        .step raw before block receivedAt receipts after ih.2.1 interpreted, invariant⟩

/-- An actual accepted worker response recovers the preparation witness instead
of accepting caller-provided tables, fees, or context. The returned height and
hash belong to exactly the new state installed by this response. -/
theorem workerFinalize_accepted_sound (before : State) (prepared : Prepared) (receipts : List Receipt)
    (next : Worker) (height : Nat) (tip : Hash32)
    (reachable : WorkerReachable (.ready before (some prepared)))
    (accepted : workerFinalize (.ready before (some prepared)) receipts = (next, .accepted height tip)) :
    ∃ block receivedAt after, prepareBlock before block receivedAt = .ok prepared ∧
      finalizePrepared prepared receipts = .ok after ∧ next = .ready after none ∧
      height = after.height ∧ tip = after.tip ∧ SourceBlockTransition before block receivedAt receipts after ∧
      StateInvariant after := by
  obtain ⟨_, block, receivedAt, preparation⟩ := workerReachable_pending_witness before prepared reachable
  obtain ⟨after, finalization, installed, returnedHeight, returnedTip, _⟩ :=
    workerFinalize_accepted_witness before prepared receipts next height tip reachable accepted
  obtain ⟨step, invariant⟩ := acceptedStep_sound before block receivedAt prepared receipts after
    (workerReachable_ready_history before (some prepared) reachable) preparation finalization
  exact ⟨block, receivedAt, after, preparation, finalization, installed, returnedHeight, returnedTip, step, invariant⟩

/-- The worker's accepted response preserves the same deferred signed-delta
recurrence as direct finalization; the response cannot choose a second monetary
outcome. -/
theorem workerFinalize_accepted_deferred_recurrence (before : State) (prepared : Prepared)
    (receipts : List Receipt) (next : Worker) (height : Nat) (tip : Hash32)
    (reachable : WorkerReachable (.ready before (some prepared)))
    (accepted : workerFinalize (.ready before (some prepared)) receipts = (next, .accepted height tip)) :
    ∃ after, next = .ready after none ∧
      after.deferredValueBalance =
        before.deferredValueBalance + prepared.deferredNetChange := by
  obtain ⟨block, receivedAt, after, preparation, finalization, installed, returnedHeight, returnedTip,
    transition, invariant⟩ :=
    workerFinalize_accepted_sound before prepared receipts next height tip reachable accepted
  exact ⟨after, installed,
    acceptedStep_deferred_recurrence before block receivedAt prepared receipts after preparation finalization⟩

/-- The accepted worker response exposes the same single installed reserve as
direct finalization; rejection paths never return this success projection. -/
theorem workerFinalize_accepted_nsm_recurrence (before : State) (prepared : Prepared)
    (receipts : List Receipt) (next : Worker) (height : Nat) (tip : Hash32)
    (reachable : WorkerReachable (.ready before (some prepared)))
    (accepted : workerFinalize (.ready before (some prepared)) receipts = (next, .accepted height tip)) :
    ∃ after, next = .ready after none ∧ after.nsmValueBalance = prepared.nextNsmValueBalance := by
  obtain ⟨block, receivedAt, after, preparation, finalization, installed, returnedHeight, returnedTip,
    transition, invariant⟩ :=
    workerFinalize_accepted_sound before prepared receipts next height tip reachable accepted
  exact ⟨after, installed,
    acceptedStep_nsm_recurrence before block receivedAt prepared receipts after preparation finalization⟩

/-- A receipt-protocol rejection leaves the stored reserve in the same worker
state. This is the reserve projection of the existing whole-state
nonmutation theorem. -/
theorem workerFinalize_protocol_nsm_nonmutation (state : State) (prepared : Prepared)
    (receipts : List Receipt) (failed : finalizePrepared prepared receipts = .error .receipt) :
    match (workerFinalize (.ready state (some prepared)) receipts).1 with
    | .ready after _ => after.nsmValueBalance = state.nsmValueBalance
    | _ => False := by
  rw [finalize_protocol_nonmutation state prepared receipts failed]

/-- Every finalization error preserves the committed reserve. Receipt-protocol
errors keep the pending certificate; other rejections clear it. Neither branch
uses the contents of the certificate to choose the returned committed state. -/
theorem workerFinalize_rejection_nsm_nonmutation (state : State) (prepared : Prepared)
    (receipts : List Receipt) (reason : RejectReason)
    (failed : finalizePrepared prepared receipts = .error reason) :
    match (workerFinalize (.ready state (some prepared)) receipts).1 with
    | .ready after _ => after.nsmValueBalance = state.nsmValueBalance
    | _ => False := by
  by_cases receipt : reason = .receipt
  · subst reason
    exact workerFinalize_protocol_nsm_nonmutation state prepared receipts failed
  · rw [finalize_rejection_nonmutation state prepared receipts reason receipt failed]

/-- Preparation rejection also retains the complete reserve-bearing state. -/
theorem workerPrepare_rejection_nsm_nonmutation (state : State) (block : Block) (receivedAt : Nat)
    (stage : Stage) (reason : RejectReason)
    (failed : prepareBlock state block receivedAt = .error (.rejected stage reason)) :
    match (workerPrepare (.ready state none) block receivedAt).1 with
    | .ready after _ => after.nsmValueBalance = state.nsmValueBalance
    | _ => False := by
  rw [prepare_rejection_nonmutation state block receivedAt stage reason failed]

end Zcash.Chain.Historical
