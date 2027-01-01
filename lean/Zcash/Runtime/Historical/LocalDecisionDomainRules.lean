module

public import Zcash.Runtime.Historical.LocalDecisionDomainPreparation
public import Zcash.Validation.Historical.V5SignatureDigestProofs
public import Zcash.Runtime.Historical.LocalSourceBlock
import all Zcash.Validation.Historical.AdmissionProofs
import all Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical

/-- The selected preparation is exactly equivalent to the original-source
preparation judgment, independently of everything after preparation. In
particular, absence of preparation can now be decided via reached failures
without assuming a source-case judgment. -/
theorem DecisionFrame.preparation_iff {sdk parent input era commitments scope}
    (domain : DecisionFrame sdk parent input era commitments) (valid : StateInvariant parent) :
    Preparation parent input scope ↔
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .ok scope := by
  constructor
  · intro source
    exact (domain.prepare valid).symm.trans source.prepare
  · intro passed
    let block := scope.commitments.projection.block
    have original := MixedBlockValidation.prepareFromResult_success_source Sha256.hash Blake2b256.hash parent
      (cursor input) input.receivedAt commitments scope domain.original passed
    have ordinary := MixedBlockValidation.prepareFromResult_success_preparation parent commitments input.receivedAt scope passed
    have fold := V5SignatureDigest.prepareBlock_success_sourceFold parent block input.receivedAt scope.prepared valid ordinary
    have vacant := prepareBlock_success_vacant parent block input.receivedAt scope.prepared ordinary
    have transactions := prepareBlock_success_transactions parent block input.receivedAt scope.prepared ordinary
    obtain ⟨_,next,_⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
    have policyEq : scope.selected = policy parent.profile.consensus (parent.height + 1) era := by
      apply Except.ok.inj (α := Policy) (ε := MixedBlockValidation.Error)
      exact ((show MixedBlockValidation.selectNextPolicy parent = .ok scope.selected from
        by simp [MixedBlockValidation.selectNextPolicy, original.selectedPolicy]).symm.trans next)
    exact ⟨original,fold,vacant,by simpa only [original.binding.2.1] using transactions,
      policyEq.symm ▸ domain.geometry⟩

/-- A wrong claimed root at the exact original projection prevents source
preparation; no later rule, authorizer or clock answer is needed. -/
theorem DecisionFrame.badTransactionRoot {sdk parent input era commitments}
    (domain : DecisionFrame sdk parent input era commitments) (valid : StateInvariant parent)
    (wrong : commitments.transactionTree.root ≠ commitments.projection.block.merkleRoot) :
    MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error .transactionRoot ∧
      (¬ ∃ scope, Preparation parent input scope) := by
  obtain ⟨_,_,early⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  have stop : MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error .transactionRoot := by
    simp [MixedBlockValidation.prepareFromResult, early, wrong, bind, Except.bind]
  refine ⟨stop, ?_⟩
  rintro ⟨scope,reached⟩
  have passed := (domain.preparation_iff valid).mp reached
  rw [stop] at passed
  cases passed

/-- The semantic categories that can be emitted by local preparation with a
supported context. This is not a classification of arbitrary worker
errors: parent identity and clock are checked separately at the source. -/
def PreparationConsensus : MixedBlockValidation.Error → Prop
  | .transactionRoot => True
  | .prepare (.rejected .prepare reason) =>
      reason ≠ .parent ∧ reason ≠ .profile ∧ reason ≠ .receipt
  | _ => False

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private abbrev CandidateRule (r : RejectReason) : Prop := r ≠ .parent ∧ r ≠ .profile ∧ r ≠ .receipt

private theorem guardError {ε : Type} {b : Bool} {r e : ε}
    (hit : require b r = .error e) : r = e := by
  cases b <;> simp [require] at hit
  exact hit

private theorem mappedError {ε δ α : Type} {a : Except ε α} {map : ε → δ} {e : δ}
    (hit : a.mapError map = .error e) : ∃ r, a = .error r ∧ map r = e := by
  cases a <;> simp_all

private theorem spendRules {consensus height transaction table inputs reason}
    (stop : spendInputs consensus height transaction table inputs = .error reason) : CandidateRule reason := by
  induction inputs generalizing table reason with
  | nil => simp [spendInputs] at stop
  | cons input rest ih =>
    simp only [spendInputs] at stop
    split at stop
    · cases Except.error.inj stop; decide
    · simp only [bind,Except.bind] at stop
      split at stop
      · cases Except.error.inj stop; decide
      · split at stop
        · rename_i err exactStop
          cases Except.error.inj stop
          exact ih exactStop
        · split at stop
          · cases Except.error.inj stop; decide
          · cases stop

private theorem transactionRules {consensus selected height time tx reason}
    (stop : transactionChecks consensus selected height time tx = .error reason) : CandidateRule reason := by
  unfold transactionChecks at stop
  simp only [orchardCrossAddressCheck, bind, Except.bind] at stop
  repeat' first
    | (have eq := guardError stop; rw [←eq]; decide)
    | (rename_i _ hit; have eq := (guardError hit).trans (Except.error.inj stop); rw [←eq]; decide)
    | split at stop

private theorem orchardFoldRules {table : HashSet} {actions : List Zcash.Pools.Orchard.Historical.Action}
    {reason : RejectReason}
    (stop : actions.foldlM (fun (acc : HashSet) a =>
      if acc.contains a.nullifier then (Except.error .duplicateNullifier : Except RejectReason HashSet)
      else .ok (acc.insert a.nullifier a.nullifier)) table = .error reason) : CandidateRule reason := by
  induction actions generalizing table with
  | nil => cases stop
  | cons a rest ih =>
    simp only [List.foldlM_cons] at stop
    by_cases duplicate : table.contains a.nullifier = true
    · simp [duplicate] at stop
      cases stop
      decide
    · exact ih (by simpa [duplicate] using stop)

private theorem nullifierRules {table bundle reason}
    (stop : addOrchardNullifiers table bundle = .error reason) : CandidateRule reason := by
  cases bundle with
  | none => cases stop
  | some value => exact orchardFoldRules (actions := value.actions) stop

private theorem sproutNullifierRules {table joinsplits reason}
    (stop : addSproutNullifiers RejectReason.duplicateNullifier table joinsplits = .error reason) : CandidateRule reason := by
  induction joinsplits generalizing table with
  | nil => cases stop
  | cons first rest ih =>
    simp only [addSproutNullifiers, bind, Except.bind] at stop
    repeat' first | (cases Except.error.inj stop; decide) | (solve | exact ih stop) | split at stop

private theorem saplingNullifierRules {table spends reason}
    (stop : addSaplingNullifiers RejectReason.duplicateNullifier table spends = .error reason) : CandidateRule reason := by
  induction spends generalizing table with
  | nil => cases stop
  | cons first rest ih =>
    simp only [addSaplingNullifiers, bind, Except.bind] at stop
    repeat' first | (cases Except.error.inj stop; decide) | (solve | exact ih stop) | split at stop

private theorem ordinaryRules {parent selected height time init tx reason}
    (stop : applyOrdinary parent selected height time init tx = .error reason) : CandidateRule reason := by
  unfold applyOrdinary at stop
  simp only [bind, Except.bind, pure, Except.pure] at stop
  repeat' first
    | (cases Except.error.inj stop; decide)
    | contradiction
    | (rename_i _ hit; have eq := (guardError hit).trans (Except.error.inj stop); rw [←eq]; decide)
    | (rw [← Except.error.inj stop]; exact transactionRules (by assumption))
    | (rw [← Except.error.inj stop]; exact spendRules (by assumption))
    | (rw [← Except.error.inj stop]; exact sproutNullifierRules (by assumption))
    | (rw [← Except.error.inj stop]; exact saplingNullifierRules (by assumption))
    | (rw [← Except.error.inj stop]; exact nullifierRules (by assumption))
    | split at stop

private theorem ordinariesRules {parent selected height time init txs reason}
    (stop : applyOrdinaries parent selected height time init txs = .error reason) : CandidateRule reason := by
  induction txs generalizing init with
  | nil => cases stop
  | cons tx rest ih =>
    simp only [applyOrdinaries, bind, Except.bind] at stop
    split at stop
    · have eq := Except.error.inj stop
      subst reason
      apply ordinaryRules
      assumption
    · exact ih stop

private theorem headerRules {parent : State} {input : Input} {block : Block} {reason}
    (same : block.parentHash = parent.tip)
    (time : SourceLocalFuture block.time input.receivedAt parent.profile.consensus.exceptions.localFutureSeconds)
    (stop : headerChecks parent block input.receivedAt = .error reason) :
    ∃ r, reason = .rejected .prepare r ∧ CandidateRule r := by
  have clock := time
  change block.time ≤ input.receivedAt + parent.profile.consensus.exceptions.localFutureSeconds at clock
  have yes (r : RuleError) : require true r = .ok () := rfl
  simp only [headerChecks, bind, Except.bind, same, decide_true, clock, yes] at stop
  repeat' first
    | (exact ⟨_,(guardError stop).symm,by decide⟩)
    | (rename_i _ hit; exact ⟨_,((guardError hit).trans (Except.error.inj stop)).symm,by decide⟩)
    | split at stop

set_option maxHeartbeats 900000 in
private theorem ordinaryBlockRules {parent : State} {input : Input} {block : Block} {era reason}
    (selected : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era))
    (same : block.parentHash = parent.tip)
    (time : SourceLocalFuture block.time input.receivedAt parent.profile.consensus.exceptions.localFutureSeconds)
    (stop : prepareBlock parent block input.receivedAt = .error reason) :
    ∃ r, reason = .rejected .prepare r ∧ CandidateRule r := by
  simp only [prepareBlock, selected, bind, Except.bind, pure, Except.pure] at stop
  repeat' first
    | contradiction
    | (cases Except.error.inj stop; exact ⟨_,rfl,by decide⟩)
    | (rename_i _ hit; exact ⟨_,((guardError hit).trans (Except.error.inj stop)).symm,by decide⟩)
    | (rename_i _ hit; exact (headerRules same time hit).imp (fun r ⟨eq,h⟩ => ⟨(Except.error.inj stop).symm.trans eq,h⟩))
    | (rename_i _ hit; obtain ⟨r,inner,eq⟩ := mappedError hit
       exact ⟨r,(eq.trans (Except.error.inj stop)).symm,transactionRules inner⟩)
    | (rename_i _ hit; obtain ⟨r,inner,eq⟩ := mappedError hit
       exact ⟨r,(eq.trans (Except.error.inj stop)).symm,nullifierRules inner⟩)
    | (rename_i _ hit; obtain ⟨r,inner,eq⟩ := mappedError hit
       exact ⟨r,(eq.trans (Except.error.inj stop)).symm,ordinariesRules inner⟩)
    | split at stop

private theorem preparedSelection {parent block time era prepared}
    (selected : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) era))
    (passed : prepareBlock parent block time = .ok prepared) :
    prepared.era = era ∧ prepared.effective = policy parent.profile.consensus (parent.height + 1) era := by
  obtain ⟨before,_,_,_⟩ := prepareBlock_success_binding parent block time prepared passed
  have admission := prepareBlock_success_admission parent block time prepared passed
  have actual := (eraAt_matches_source parent.profile.consensus (parent.height + 1)).trans admission.eraSelected
  have chosen : selectAt parent.profile.consensus ⟨⟨parent.height⟩, parent.height + 1⟩ =
      .selected (policy parent.profile.consensus (parent.height + 1) prepared.era) := by
    rw [selectAt_next, actual]
    have supported := admission.supportedNext.1
    cases h : prepared.era <;> first | rfl | exact (supported h).elim
  have policyEq := PolicySelection.selected.inj (chosen.symm.trans selected)
  exact ⟨congrArg Policy.era policyEq, by rw [Prepared.effective, before, policyEq]⟩

/-- A scoped, exhaustive dichotomy for preparation, derived by running the
actual deployment and original preparation. Every operational preparation
exit is ruled out by the independent input/state domain, not by assuming a
positive or negative answer. No analogous claim is made here about later
proof, script or completion stages. -/
theorem LocalDecisionDomain.prepare_cases {sdk parent input era commitments}
    (domain : LocalDecisionDomain sdk parent input era commitments) (valid : StateInvariant parent) :
    (∃ scope, Preparation parent input scope) ∨ ∃ reason, PreparationConsensus reason ∧
      MixedBlockValidation.prepareFromResult parent commitments input.receivedAt = .error reason := by
  obtain ⟨selected,next,early⟩ := header_policy_of_source valid.profile domain.deployment.1 domain.deployment.2.1.1
  by_cases root : commitments.transactionTree.root = commitments.projection.block.merkleRoot
  · cases ran : prepareBlock parent commitments.projection.block input.receivedAt with
    | error err =>
      obtain ⟨r,rfl,good⟩ := ordinaryBlockRules selected domain.parentHash domain.clock ran
      exact .inr ⟨.prepare (.rejected .prepare r),good,
        by simp [MixedBlockValidation.prepareFromResult, early, root, next, domain.geometry.check, ran]⟩
    | ok prepared =>
      obtain ⟨eraEq,policyEq⟩ := preparedSelection selected ran
      have passed : MixedBlockValidation.prepareFromResult parent commitments input.receivedAt =
          .ok ⟨commitments, policy parent.profile.consensus (parent.height + 1) era,prepared⟩ := by
        simp [MixedBlockValidation.prepareFromResult, early, root, next, domain.geometry.check, ran, eraEq, policyEq]
      exact .inl ⟨_,(domain.toDecisionFrame.preparation_iff valid).mpr passed⟩
  · exact .inr ⟨.transactionRoot, trivial, by simp [MixedBlockValidation.prepareFromResult,early,root]⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
