module

public import Zcash.Validation.Historical.CompletionSpec
public import Zcash.Validation.Historical.Proofs
public import Zcash.Validation.Historical.StateInvariant
public import Zcash.Validation.Historical.OrchardEffects
public import Zcash.Accounting.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Header.Historical (retainHeaders historicalHeaderCapacity)
open Zcash.Primitives.Historical

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError



private instance : LawfulBEq ByteArray where
  eq_of_beq := by
    intro left right equal
    exact ByteArray.ext_iff.mpr (eq_of_beq (show (left.data == right.data) = true from equal))
  rfl := by
    intro bytes
    change (bytes.data == bytes.data) = true
    simp

private theorem checkTrace_go_source (state : State) (currentTx : Option Nat)
    (intermediates : Std.TreeMap Hash32 TreeState compare)
    (triples : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)) (traces : List AnchorTrace)
    (accepted : checkTrace.go state currentTx intermediates triples traces = .ok ()) :
    SourceSproutTraceGo state currentTx intermediates triples traces := by
  induction triples generalizing currentTx intermediates traces with
  | nil => cases traces <;> simp [checkTrace.go, SourceSproutTraceGo] at accepted ⊢
  | cons triple rest tail =>
      rcases triple with ⟨txIndex, jsIndex, joinSplit⟩
      cases traces with
      | nil =>
          simp only [checkTrace.go] at accepted
          split at accepted
          · contradiction
          · split at accepted <;> contradiction
      | cons trace traces =>
          simp only [checkTrace.go] at accepted
          split at accepted
          · contradiction
          · rename_i correct
            have coordinates :
                trace.txIndex = txIndex ∧ trace.joinSplitIndex = jsIndex ∧ trace.inputRoot = joinSplit.anchor := by
              simpa [Bool.or_eq_true, not_or, bne_eq_false_iff_eq, and_assoc] using correct
            let active : Std.TreeMap Hash32 TreeState compare :=
              if currentTx = some txIndex then intermediates else ∅
            let known := match active[trace.inputRoot]? with
              | some tree => some tree
              | none => state.sprout.anchors[trace.inputRoot]?
            change (match known with
              | none => Except.error RejectReason.unknownAnchor
              | some tree => if tree.frontier != trace.inputFrontier then Except.error RejectReason.receipt
                else checkTrace.go state (some txIndex)
                  (active.insert trace.outputRoot {
                    root := trace.outputRoot, frontier := trace.outputFrontier, leafCount := tree.leafCount + 2
                  }) rest traces) = .ok () at accepted
            cases found : known with
            | none => simp [found] at accepted
            | some tree =>
                simp only [found] at accepted
                split at accepted
                · contradiction
                · rename_i frontier
                  have origin : (match active[trace.inputRoot]? with
                      | some chosen => chosen = tree
                      | none => state.sprout.anchors[trace.inputRoot]? = some tree) := by
                    cases lookup : active[trace.inputRoot]? <;> simpa [known, lookup] using found
                  exact ⟨coordinates.1, coordinates.2.1, coordinates.2.2, tree, origin, by simpa using frontier,
                    tail (some txIndex) _ traces accepted⟩

private theorem checkTrace_success_source_sprout_trace (state : State)
    (joinSplits : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)) (traces : List AnchorTrace)
    (accepted : checkTrace state joinSplits traces = .ok ()) :
    SourceSproutTrace state joinSplits traces :=
  checkTrace_go_source state none ∅ joinSplits traces accepted

/-- Completion provenance is a pure receipt-fold fact. It is deliberately
disjoint from any `CryptoProvider` premise: provider meanings are established
at the native boundary, while this theorem only preserves their exact
receipt-selected tree and recovery results. -/
theorem completeReceipts_success_source_completion (prepared : Prepared) :
    ∀ (jobs : List Job) (receipts : List Receipt) (sigops : Nat) (completion : Completion),
      completeReceipts prepared jobs receipts sigops = .ok completion →
        SourceReceiptCompletion prepared jobs receipts sigops completion := by
  intro jobs
  induction jobs with
  | nil =>
      intro receipts sigops completion accepted
      cases receipts <;> simp [completeReceipts, SourceReceiptCompletion] at accepted ⊢
      exact accepted.symm
  | cons job jobs induction =>
      intro receipts sigops completion accepted
      cases receipts with
      | nil => simp [completeReceipts] at accepted
      | cons receipt receipts =>
          cases successful : successfulReceiptFor prepared job receipt with
          | false => simp [completeReceipts, successful] at accepted
          | true =>
              have shaped := successful_receipt_shape prepared job receipt successful
              cases kind : job.kind with
              | sproutAppend =>
                  cases rootPresent : receipt.sproutRoot with
                  | none => simp [completeReceipts, successful, kind, rootPresent] at accepted
                  | some root =>
                      cases frontierPresent : receipt.sproutFrontier with
                      | none => simp [completeReceipts, successful, kind, rootPresent, frontierPresent] at accepted
                      | some frontier =>
                          cases remainder : completeReceipts prepared jobs receipts
                              (sigops + receipt.sigops) with
                          | error reason =>
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                          | ok tail =>
                              have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                              subst completion
                              simp only [SourceReceiptCompletion, kind]
                              exact ⟨shaped, tail, tailSource, root, frontier,
                                rootPresent, frontierPresent, rfl⟩
              | saplingAppend =>
                  cases rootPresent : receipt.saplingRoot with
                  | none => simp [completeReceipts, successful, kind, rootPresent] at accepted
                  | some root =>
                      cases frontierPresent : receipt.saplingFrontier with
                      | none => simp [completeReceipts, successful, kind, rootPresent, frontierPresent] at accepted
                      | some frontier =>
                          cases remainder : completeReceipts prepared jobs receipts
                              (sigops + receipt.sigops) with
                          | error reason =>
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                          | ok tail =>
                              have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                              subst completion
                              simp only [SourceReceiptCompletion, kind]
                              exact ⟨shaped, tail, tailSource, root, frontier,
                                rootPresent, frontierPresent, rfl⟩
              | orchardAppend =>
                  cases rootPresent : receipt.orchardRoot with
                  | none => simp [completeReceipts, successful, kind, rootPresent] at accepted
                  | some root =>
                      cases frontierPresent : receipt.orchardFrontier with
                      | none => simp [completeReceipts, successful, kind, rootPresent, frontierPresent] at accepted
                      | some frontier =>
                          cases remainder : completeReceipts prepared jobs receipts
                              (sigops + receipt.sigops) with
                          | error reason =>
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                          | ok tail =>
                              have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                              subst completion
                              simp only [SourceReceiptCompletion, kind]
                              exact ⟨shaped, tail, tailSource, root, frontier,
                                rootPresent, frontierPresent, rfl⟩
              | ironwoodAppend =>
                  cases rootPresent : receipt.ironwoodRoot with
                  | none => simp [completeReceipts, successful, kind, rootPresent] at accepted
                  | some root =>
                      cases frontierPresent : receipt.ironwoodFrontier with
                      | none => simp [completeReceipts, successful, kind, rootPresent, frontierPresent] at accepted
                      | some frontier =>
                          cases remainder : completeReceipts prepared jobs receipts
                              (sigops + receipt.sigops) with
                          | error reason =>
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                          | ok tail =>
                              have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                              simp [completeReceipts, successful, kind, rootPresent, frontierPresent, remainder] at accepted
                              subst completion
                              simp only [SourceReceiptCompletion, kind]
                              exact ⟨shaped, tail, tailSource, root, frontier,
                                rootPresent, frontierPresent, rfl⟩
              | historyAppend =>
                  cases historyPresent : receipt.history with
                  | none => simp [completeReceipts, successful, kind, historyPresent] at accepted
                  | some history =>
                      cases remainder : completeReceipts prepared jobs receipts
                          (sigops + receipt.sigops) with
                      | error reason =>
                          simp [completeReceipts, successful, kind, historyPresent, remainder] at accepted
                      | ok tail =>
                          have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                          simp [completeReceipts, successful, kind, historyPresent, remainder] at accepted
                          subst completion
                          simp only [SourceReceiptCompletion, kind]
                          exact ⟨shaped, tail, tailSource, history, historyPresent, rfl⟩
              | sproutAnchorTrace | coinbaseRecovery | orchardCoinbaseRecovery | ironwoodCoinbaseRecovery
              | historyAuthCommitment | header | scripts | joinSplitSignature | phgr | sproutGroth16
              | sapling | orchardVerify | ironwoodVerify | orchardSignatures | ironwoodSignatures =>
                  cases remainder : completeReceipts prepared jobs receipts
                      (sigops + receipt.sigops) with
                  | error reason => simp [completeReceipts, successful, kind, remainder] at accepted
                  | ok tail =>
                      have tailSource := induction receipts (sigops + receipt.sigops) tail remainder
                      simp [completeReceipts, successful, kind, remainder] at accepted
                      subst completion
                      simp only [SourceReceiptCompletion, kind]
                      exact ⟨shaped, tail, tailSource, rfl⟩

/-- The semantic fold binds shapes in the exact order, with no surplus or
missing receipt slots even when the selected schedule differs from preparation. -/
theorem SourceReceiptCompletion.exactShapes {prepared : Prepared} {jobs : List Job}
    {receipts : List Receipt} {sigops : Nat} {completion : Completion}
    (folded : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    ExactNativeReceiptShapes prepared jobs receipts := by
  induction jobs generalizing receipts sigops completion with
  | nil => cases receipts <;> simp_all [SourceReceiptCompletion, ExactNativeReceiptShapes]
  | cons job jobs ih =>
      cases receipts with
      | nil => exact folded.elim
      | cons receipt receipts =>
          obtain ⟨shape, tail, rest, _⟩ := folded
          exact ⟨shape, ih rest⟩

private theorem completion_except_bind_success {ε α β : Type} (action : Except ε α)
    (next : α → Except ε β) (result : β) :
    (action >>= next) = .ok result ↔ ∃ value, action = .ok value ∧ next value = .ok result := by
  cases action <;> simp [bind, Except.bind]

private theorem completion_except_pure_success {ε α : Type} (value result : α) :
    (pure value : Except ε α) = .ok result ↔ value = result := by
  simp [pure, Except.pure]

private theorem completion_require_success {ε : Type} (condition : Bool) (reason : ε) :
    require condition reason = .ok () ↔ condition = true := by
  cases condition <;> simp [require]

private theorem completion_require_bind_success {ε α : Type} (condition : Bool) (reason : ε)
    (next : Except ε α) (result : α) :
    (require condition reason >>= fun _ => next) = .ok result ↔
      condition = true ∧ next = .ok result := by
  cases condition <;> simp [require, bind, Except.bind]

private theorem completion_exists_unit (predicate : Unit → Prop) :
    (∃ value, predicate value) ↔ predicate () := by
  constructor
  · rintro ⟨⟨⟩, provided⟩
    exact provided
  · intro provided
    exact ⟨(), provided⟩

/-- A successful finalization has a concrete receipt-derived completion; this
is not an arbitrary `Completion` manufactured after acceptance. -/
theorem finalizePrepared_success_receipt_completion (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ∃ completion, SourceReceiptCompletion prepared prepared.jobs receipts 0 completion ∧
      acceptPrepared prepared completion = .ok after := by
  unfold finalizePrepared at accepted
  split at accepted
  · simp_all
  · cases completed : completeReceipts prepared prepared.jobs receipts 0 with
    | error reason => simp [completed] at accepted
    | ok completion =>
        refine ⟨completion,
          completeReceipts_success_source_completion prepared prepared.jobs receipts 0 completion completed, ?_⟩
        simpa [completed] using accepted

/-- Exact accepted-state effects, including the retained-header bound and
original raw-prefix entry, follow from the actual `acceptPrepared` state
constructor. -/
theorem acceptPrepared_success_completion_effects (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceCompletionEffects prepared completion after := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, _, _, _, _, _, _, _, _, _, equal⟩
  subst after
  by_cases retain : prepared.before.headers.size < historicalHeaderCapacity <;>
    simp [SourceCompletionEffects, retainHeaders, retain, Prepared.effective, policy]
/-- The actual successful preparation supplies the independently spelled,
ordered native plan consumed by `SourceReceiptCompletion`. -/
theorem prepareBlock_success_completion_plan (state : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (accepted : prepareBlock state block receivedAt = .ok prepared) :
    CanonicalPlan prepared :=
  (prepareBlock_success_binding state block receivedAt prepared accepted).2.2.2

/-- Receipt provenance and accepted state effects compose without inventing a
raw provider result or a second post-finalization state. -/
theorem finalizePrepared_success_receipt_effects (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ∃ completion, SourceReceiptCompletion prepared prepared.jobs receipts 0 completion ∧
      SourceCompletionEffects prepared completion after := by
  obtain ⟨completion, receiptDerived, acceptedCompletion⟩ :=
    finalizePrepared_success_receipt_completion prepared receipts after accepted
  exact ⟨completion, receiptDerived,
    acceptPrepared_success_completion_effects prepared completion after acceptedCompletion⟩
private theorem expected_commitment_source (prepared : Prepared) (saplingRoot : Hash32)
    (combined : Option Hash32) (accepted : expectedCommitment prepared saplingRoot combined = true) :
    SourceHeaderCommitment prepared saplingRoot combined := by
  cases era : prepared.era with
  | sprout | overwinter =>
      simp [SourceHeaderCommitment, era]
  | sapling | blossom =>
      simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era] using accepted
  | heartwood =>
      by_cases activation : prepared.before.profile.consensus.activations.heartwood =
          some (prepared.before.height + 1)
      · simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, activation] using accepted
      · cases prior : prepared.before.history with
        | none => simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, activation, prior] at accepted
        | some history =>
            simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, activation, prior] using accepted
  | canopy =>
      cases prior : prepared.before.history with
      | none => simp [expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, prior] at accepted
      | some history =>
          simpa [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts, era, prior] using accepted
  | nu5 | nu6 | nu6_1 | nu6_2 | nu6_3 | nu7 | unsupportedNu7 =>
      cases prior : prepared.before.history <;>
        simp_all [SourceHeaderCommitment, expectedCommitment, Prepared.effective, policy, HeaderRoot.accepts]

/-- The commitment selected by actual acceptance has the source era semantics:
Sapling root in Sapling/Blossom, the Heartwood activation sentinel, and
parent history in later eras, combined with authorizing data at NU5 and NU6. -/
theorem acceptPrepared_success_header_commitment (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceHeaderCommitment prepared completion.sapling.root completion.blockCommitment := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  exact expected_commitment_source prepared completion.sapling.root completion.blockCommitment
    ((completion_require_success _ _).mp accepted.2.2.2.2.2.2.2.1)
theorem acceptPrepared_success_sprout_unchanged (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceSproutUnchanged prepared completion := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  intro noCommitments
  simpa [sproutCompletionChecks, noCommitments, require] using accepted.2.1

theorem acceptPrepared_success_sapling_empty_append (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceSaplingEmptyAppend prepared completion := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  intro noCommitments
  simpa [noCommitments] using
    ((completion_require_success _ _).mp accepted.2.2.1)

private theorem expected_history_source (prepared : Prepared) (history : History)
    (accepted : expectedHistory prepared history = true) :
    history.branchId = branchId prepared.era ∧ SourceHistoryWellFormed history ∧
      (if historyResets prepared.before.profile.consensus (prepared.before.height + 1) then
        history.leafCount = 1
      else ∃ prior, prepared.before.history = some prior ∧ history.leafCount = prior.leafCount + 1) := by
  simp only [expectedHistory, HistoryRule.accepts] at accepted
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at accepted
  obtain ⟨branch, wellFormed, continuation⟩ := accepted
  refine ⟨branch, historyWellFormed_success_source history wellFormed, ?_⟩
  cases reset : historyResets prepared.before.profile.consensus (prepared.before.height + 1) with
  | true =>
      simpa [reset] using continuation
  | false =>
      cases priorPicked : prepared.before.history with
      | none => simp [reset, priorPicked] at continuation
      | some prior =>
          refine ⟨prior, rfl, ?_⟩
          simpa [reset, priorPicked] using continuation

private theorem completed_history_source (prepared : Prepared) (completion : Completion)
    (installed : Option History)
    (accepted : completedHistory prepared completion = .ok installed) :
    if historyRequired prepared.before.profile.consensus (prepared.before.height + 1) then
      ∃ history, installed = some history ∧ history.branchId = branchId prepared.era ∧
        SourceHistoryWellFormed history ∧
          (if historyResets prepared.before.profile.consensus (prepared.before.height + 1) then
            history.leafCount = 1
          else ∃ prior, prepared.before.history = some prior ∧
            history.leafCount = prior.leafCount + 1)
    else installed = none := by
  cases required : historyRequired prepared.before.profile.consensus (prepared.before.height + 1) with
  | false =>
      cases supplied : completion.history <;> simp [completedHistory, required, supplied, require] at accepted
      exact accepted.symm
  | true =>
      simp
      cases supplied : completion.history with
      | none => simp [completedHistory, required, supplied] at accepted
      | some history =>
          cases expected : expectedHistory prepared history with
          | false => simp [completedHistory, required, supplied, expected] at accepted
          | true =>
              obtain ⟨branch, wellFormed, continuation⟩ :=
                expected_history_source prepared history expected
              refine ⟨history, ?_, branch, wellFormed, continuation⟩
              simpa [completedHistory, required, supplied, expected] using accepted.symm

/-- The installed history obeys the independent well-formedness, branch, and
reset/handoff relation in every active era. -/
theorem acceptPrepared_success_history_handoff (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceHistoryHandoff prepared after := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, historyReturned, coinbase,
    _, _, _, _, _, _, _, _, _, _, _, equal⟩
  subst after
  simpa [SourceHistoryHandoff] using
    completed_history_source prepared completion history historyReturned
private theorem recovered_outputs_well_formed_source (consensus : Consensus) (height : Nat)
    (outputs : List RecoveredOutput) (accepted : recoveredOutputsWellFormed consensus (plaintextVersionAt consensus height) outputs = true) :
    ∀ output ∈ outputs, SourceRecoveredOutput consensus height output := by
  intro output member
  have checked := List.all_eq_true.mp accepted output member
  simp only [Bool.and_eq_true] at checked
  exact ⟨by simpa [SourceMoney, moneyRange] using checked.1, of_decide_eq_true checked.2⟩

theorem acceptPrepared_success_recovered_outputs (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    ∀ output ∈ completion.recovered,
      SourceRecoveredOutput prepared.before.profile.consensus (prepared.before.height + 1) output := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, recovered, _, _, _, _, _, _, _, _, _⟩
  exact recovered_outputs_well_formed_source prepared.before.profile.consensus
    (prepared.before.height + 1) completion.recovered
    ((completion_require_success _ _).mp recovered)
private theorem turnstile_checks_source (prepared : Prepared)
    (accepted : turnstileChecks prepared
      (prepared.before.sprout.valueBalance + prepared.sproutDelta)
      (prepared.before.sapling.valueBalance + prepared.saplingDelta) = .ok ()) :
    SourceTurnstile prepared := by
  intro enabled
  simp only [turnstileChecks, enabled, ite_true, completion_require_bind_success,
    decide_eq_true_eq] at accepted
  refine ⟨accepted.1, ?_⟩
  have sprout := accepted.2
  cases picked : prepared.before.profile.consensus.exceptions.sproutBalanceCheckpoint with
  | none =>
      exact of_decide_eq_true ((completion_require_success _ _).mp (by simpa [picked] using sprout))
  | some checkpoint =>
      simp only [picked] at sprout ⊢
      by_cases atCheckpoint : checkpoint.height = prepared.before.height + 1
      · simp only [atCheckpoint, ite_true] at sprout ⊢
        simpa using (completion_require_success _ _).mp sprout
      · by_cases pastCheckpoint : checkpoint.height < prepared.before.height + 1
        · simp only [atCheckpoint, pastCheckpoint, ite_true, ite_false] at sprout ⊢
          simpa using (completion_require_success _ _).mp sprout
        · simp [atCheckpoint, pastCheckpoint]

theorem acceptPrepared_success_turnstile (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceTurnstile prepared := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, _, _, _, turnstile, _, _, _, _, _⟩
  exact turnstile_checks_source prepared turnstile

private theorem canopy_old_root_from_header_and_history (prepared : Prepared) (completion : Completion)
    (after : State) (header : SourceHeaderCommitment prepared completion.sapling.root completion.blockCommitment)
    (handoff : SourceHistoryHandoff prepared after) :
    SourceCanopyOldRootBeforeReset prepared after := by
  intro required reset
  intro canopyActivation canopyEra oldHistory prior
  have committed : prepared.block.commitment = oldHistory.root := by
    simpa [SourceHeaderCommitment, canopyEra, prior] using header
  simp only [SourceHistoryHandoff, required, ite_true] at handoff
  obtain ⟨newHistory, installed, branch, wellFormed, continuation⟩ := handoff
  have leafCount : newHistory.leafCount = 1 := by
    simpa [reset] using continuation
  exact ⟨committed, newHistory, installed, canopyEra ▸ branch, leafCount⟩

theorem acceptPrepared_success_canopy_old_root_before_reset (prepared : Prepared)
    (completion : Completion) (after : State)
    (accepted : acceptPrepared prepared completion = .ok after) :
    SourceCanopyOldRootBeforeReset prepared after :=
  canopy_old_root_from_header_and_history prepared completion after
    (acceptPrepared_success_header_commitment prepared completion after accepted)
    (acceptPrepared_success_history_handoff prepared completion after accepted)

theorem acceptPrepared_success_sprout_completion (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceSproutCompletion prepared completion := by
  constructor
  · exact acceptPrepared_success_sprout_unchanged prepared completion after accepted
  · intro commitments
    simp only [acceptPrepared, completion_except_bind_success,
      completion_except_pure_success, completion_exists_unit] at accepted
    have traced : checkTrace prepared.before (allJoinSplits prepared.block.transactions)
        completion.trace = .ok () := by
      simpa [sproutCompletionChecks, commitments] using accepted.2.1
    simpa only [allJoinSplits_matches_source] using
      checkTrace_success_source_sprout_trace prepared.before _ completion.trace traced



theorem acceptPrepared_success_funding (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    ∃ coinbase, prepared.block.transactions.head? = some coinbase ∧
      SourceFundingSatisfied prepared.before.profile.consensus (prepared.before.height + 1)
        prepared.totalSubsidy coinbase completion.recovered := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, coinbaseKnown, _, _, _, funding, _⟩
  refine ⟨coinbase, ?_, ?_⟩
  · cases picked : prepared.block.transactions.head? <;> simp [completionCoinbase, picked] at coinbaseKnown
    simpa using coinbaseKnown
  · exact fundingSatisfied_source prepared.before.profile.consensus
      (prepared.before.height + 1) prepared.totalSubsidy coinbase completion.recovered
      ((completion_require_success _ _).mp funding)

private theorem acceptPrepared_success_sigops (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    completion.sigops ≤ Zcash.Types.maxBlockSigops := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  simpa using ((completion_require_success _ _).mp accepted.1)

private theorem acceptPrepared_success_orchard_recovery (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    ∀ output ∈ completion.orchardRecovered,
      SourceMoney prepared.before.profile.consensus output.value ∧ output.plaintextVersion = 2 := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, recovery, _, _, _, _, _, _, _, _⟩
  intro output member
  have sound := List.all_eq_true.mp
    ((completion_require_success _ _).mp recovery) output member
  simpa [SourceMoney, moneyRange, and_assoc] using sound

private theorem acceptPrepared_success_ironwood_recovery (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    ∀ output ∈ completion.ironwoodRecovered,
      SourceMoney prepared.before.profile.consensus output.value ∧ output.plaintextVersion = 3 := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, _, recovery, _, _, _, _, _, _, _⟩
  intro output member
  have sound := List.all_eq_true.mp
    ((completion_require_success _ _).mp recovery) output member
  simpa [SourceMoney, moneyRange, and_assoc] using sound

/-- Under the ordinary nonnegative amount domain, the independent source
predicate is exactly ZIP-271's `D ≥ L` pre-debit condition. It is not an
execution premise. -/
theorem sourceDeferredPreDebit_iff (prepared : Prepared)
    (balance : SourceMoney prepared.before.profile.consensus prepared.before.deferredValueBalance)
    (disbursement : SourceMoney prepared.before.profile.consensus
      (sourceDeferredDisbursement prepared.before.profile.consensus (prepared.before.height + 1))) :
    SourceDeferredPreDebit prepared ↔
      sourceDeferredDisbursement prepared.before.profile.consensus (prepared.before.height + 1) ≤
        prepared.before.deferredValueBalance := by
  constructor
  · rintro ⟨remaining, bounded, equation⟩
    unfold SourceMoney at bounded
    omega
  · intro enough
    refine ⟨prepared.before.deferredValueBalance -
      sourceDeferredDisbursement prepared.before.profile.consensus (prepared.before.height + 1), ?_, ?_⟩
    · unfold SourceMoney at balance disbursement ⊢
      omega
    · omega

private theorem acceptPrepared_success_deferred_balance (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceMoney prepared.before.profile.consensus
      (prepared.before.deferredValueBalance + prepared.deferredNetChange) := by
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, _, _, _, _, _, _, deferred, _⟩
  simpa [SourceMoney, moneyRange] using (completion_require_success _ _).mp deferred

theorem acceptPrepared_success_installed_pool_amounts (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceInstalledPoolAmounts prepared := by
  have orchard := (acceptPrepared_success_orchard prepared completion after accepted).2
  have ironwood := (acceptPrepared_success_ironwood prepared completion after accepted).2
  have deferred := acceptPrepared_success_deferred_balance prepared completion after accepted
  intro inScope
  have enabled := (checkedChainPoolsAt_source _ _).mpr inScope
  simp only [acceptPrepared, completion_except_bind_success,
    completion_except_pure_success, completion_exists_unit] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, history, _, coinbase, _, _, _, _, _, _, _, _, _, _, pools, _⟩
  have amounts := (completion_require_success _ _).mp pools
  simp only [enabled, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at amounts
  exact ⟨by simpa [SourceMoney, moneyRange] using amounts.1,
    by simpa [SourceMoney, moneyRange] using amounts.2.1,
    by simpa [SourceMoney, moneyRange] using amounts.2.2.1, orchard, ironwood, deferred, amounts.2.2.2⟩

/-- Deferred state is installed by the same accepted record as every pool and
index; no receipt can independently alter the signed net delta. -/
theorem acceptPrepared_success_deferred_recurrence (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    after.deferredValueBalance =
      prepared.before.deferredValueBalance + prepared.deferredNetChange := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, deferred, _⟩ :=
    acceptPrepared_success_completion_effects prepared completion after accepted
  exact deferred

theorem acceptPrepared_success_orchard_epoch_commitment_before_reset (prepared : Prepared)
    (completion : Completion) (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceOrchardEpochCommitmentBeforeReset prepared completion after := by
  intro orchard required reset
  have header := acceptPrepared_success_header_commitment prepared completion after accepted
  have next := acceptPrepared_success_history_handoff prepared completion after accepted
  constructor
  · cases era : prepared.era <;> simp [Era.hasOrchard, era] at orchard
    all_goals simpa [SourceHeaderCommitment, era] using header
  · obtain ⟨installed, history, branch, _, leaves⟩ :=
      (by simpa [SourceHistoryHandoff, required, reset] using next :
        ∃ h, after.history = some h ∧ h.branchId = branchId prepared.era ∧
          SourceHistoryWellFormed h ∧ h.leafCount = 1)
    exact ⟨installed, history, branch, leaves⟩

/-- Actual completion refines every receipt-independent completion clause.  No
claim here is a successful-guard alias: the conclusion is assembled from
separate source relations for tree traces, history, recovery, funding,
turnstile cases, and installed state effects. -/
theorem acceptPrepared_success_completion_rules (prepared : Prepared) (completion : Completion)
    (after : State) (accepted : acceptPrepared prepared completion = .ok after) :
    SourceCompletionRules prepared completion after := by
  have orchard := acceptPrepared_success_orchard prepared completion after accepted
  have ironwood := acceptPrepared_success_ironwood prepared completion after accepted
  have deferred := acceptPrepared_success_deferred_balance prepared completion after accepted
  refine ⟨acceptPrepared_success_sigops prepared completion after accepted,
    acceptPrepared_success_sprout_completion prepared completion after accepted,
    acceptPrepared_success_sapling_empty_append prepared completion after accepted,
    acceptPrepared_success_header_commitment prepared completion after accepted,
    acceptPrepared_success_history_handoff prepared completion after accepted,
    acceptPrepared_success_canopy_old_root_before_reset prepared completion after accepted,
    acceptPrepared_success_recovered_outputs prepared completion after accepted,
    acceptPrepared_success_funding prepared completion after accepted,
    acceptPrepared_success_turnstile prepared completion after accepted,
    acceptPrepared_success_completion_effects prepared completion after accepted, orchard.1, orchard.2,
    deferred, acceptPrepared_success_installed_pool_amounts prepared completion after accepted,
    acceptPrepared_success_orchard_recovery prepared completion after accepted,
    acceptPrepared_success_orchard_epoch_commitment_before_reset prepared completion after accepted,
    ironwood.1, ironwood.2, acceptPrepared_success_ironwood_recovery prepared completion after accepted,
    (acceptPrepared_success_nsm prepared completion after accepted).2⟩

/-- A real successful finalization produces one receipt-derived completion and
that same completion satisfies the independent completion-side transition
rules for the installed state. -/
theorem finalizePrepared_success_completion (prepared : Prepared) (receipts : List Receipt)
    (after : State) (accepted : finalizePrepared prepared receipts = .ok after) :
    ∃ completion, SourceReceiptCompletion prepared prepared.jobs receipts 0 completion ∧
      SourceCompletionRules prepared completion after := by
  obtain ⟨completion, receiptDerived, acceptedCompletion⟩ :=
    finalizePrepared_success_receipt_completion prepared receipts after accepted
  exact ⟨completion, receiptDerived,
    acceptPrepared_success_completion_rules prepared completion after acceptedCompletion⟩

end Zcash.Validation.Historical
