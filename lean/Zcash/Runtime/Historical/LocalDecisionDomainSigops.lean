import Zcash.Runtime.Historical.LocalDecisionDomainRules
import Zcash.Runtime.Historical.LocalSourceLateFailure

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open JoinSplitPlan (Ed25519Deployment)

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- The non-sigops semantic effects and admissibility facts at the original
scope. The zero-count view checks the rest of the same installation relation
without asserting that the original count was admissible or that the installer
was actually reached. No checker, preparation or installation result is a field. -/
structure CompletionExceptSigops (sdk : Ed25519Deployment) (scope : MixedBlockValidation.Prepared)
    (sprout : SproutConstruction.Result) (completion : Completion) (child : State) : Prop where
  sproutFrontiers : SproutConstruction.FrontierSource scope.prepared.before.sprout
    (SproutSource.fromOriginal scope.commitments.projection) sprout
  sproutTree : completion.sprout = sprout.current
  sproutTrace : completion.trace = sprout.trace
  sapling : WorkerCompletion.SaplingSource (treeInterpreters Sha256.hash Blake2b256.hash)
    scope.prepared scope.commitments.projection completion
  note : WorkerCompletion.NoteSource (treeInterpreters Sha256.hash Blake2b256.hash)
    scope.prepared scope.commitments.projection completion
  inactive : InactiveActionTrees scope completion
  history : HistorySource scope.prepared completion child
  counts : completion.sigops = (sigopsPlan scope).total
  combined : completion.blockCommitment = if scope.selected.headerRoot = .historyAndAuthorization
    then some scope.prepared.block.commitment else none
  otherRules : SourceCompletionRules scope.prepared { completion with sigops := 0 } child
  recovered : WorkerCompletion.LocalSourceRecovery.OriginalOutputs scope
    completion.recovered completion.orchardRecovered completion.ironwoodRecovered
  rows : ∀ (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey),
    LocalOriginalRows.Source sdk phgr groth scope
  authorization : ∀ keys : SaplingGroth16.Keys, LocalOriginalGates.Source keys scope

/-- The non-sigops components do not substitute a different completion for a
healthy original. At a permitted count the same exact completion is source-valid. -/
theorem CompletionExceptSigops.allowed {sdk parent input scope sprout completion child}
    (tail : CompletionExceptSigops sdk scope sprout completion child) (prep : Preparation parent input scope)
    (era : sdk.supports scope.prepared.era = true) (bounded : (sigopsPlan scope).total ≤ Zcash.Types.maxBlockSigops) :
    Allowed sdk parent input child := by
  have all : SourceCompletionRules scope.prepared completion child :=
    ⟨tail.counts ▸ bounded, tail.otherRules.2⟩
  exact ⟨scope,sprout,completion,⟨⟨prep,era,tail.sproutFrontiers,tail.sproutTree,tail.sproutTrace,
    tail.sapling,tail.note,tail.inactive,tail.history,tail.counts,tail.combined,all⟩,
    tail.recovered,tail.rows,tail.authorization⟩⟩

/-- Primitive prefix through history and the exact folded original Script
count; only the final installer guard remains. In particular there is no
premise about the count's being excessive, an `Allowed` successor, or the
answer of either validator. This applies only where these earlier components
can actually be supported, not to arbitrary authorizer failures. -/
def SigopsSchedule (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat), MixedBlockValidation.prepareSprout scope = .ok ready →
    job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound →
    ∃ completed, Nonempty (WorkerCompletion.SigopsPrefix Concrete p.receiptMode job noteJob scope
      rows.finishedRows ready completed) ∧ completed.sigops = (sigopsPlan scope).total

/-- Positivity of the semantic count is not a domain condition: reached
excess is derived from the exact selected schedule on the same source. -/
theorem SigopsSchedule.excess {p scope} (turns : SigopsSchedule p scope)
    (excess : Zcash.Types.maxBlockSigops < (sigopsPlan scope).total) : ExcessSigops p scope := by
  intro rows ready job noteJob sprouted historyABI noteABI
  obtain ⟨completed, prior, count⟩ := turns rows ready job noteJob sprouted historyABI noteABI
  exact ⟨completed,prior,count ▸ excess⟩

/-- The chosen scope is determined by the deployed original preparation,
not picked separately for a hypothetical `Allowed` successor. -/
theorem Preparation.eq {parent input a b} (left : Preparation parent input a)
    (right : Preparation parent input b) : a = b :=
  Except.ok.inj (left.prepare.symm.trans right.prepare)

/-- Excess in the exact original count excludes every `Allowed` successor,
independently of IO worlds, capture readiness and spool availability. -/
theorem Preparation.noAllowed_of_excess_sigops {sdk parent input scope}
    (prep : Preparation parent input scope) (excess : Zcash.Types.maxBlockSigops < (sigopsPlan scope).total) :
    ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child,other,sprout,completed,edge⟩
  cases prep.eq edge.preparation
  exact (Nat.not_lt_of_ge (edge.counts ▸ edge.installed.1)) excess

private theorem DecisionFrame.eraSupported {sdk parent input era commitments scope}
    (frame : DecisionFrame sdk parent input era commitments) (prep : Preparation parent input scope) :
    sdk.supports scope.prepared.era = true := by
  have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans frame.deployment.1)
  exact same ▸ frame.deployment.2.2

/-- The derived late source cause uses the same successful preparation,
selected keys, and original Sprout/authorization/state components. -/
theorem CompletionExceptSigops.reachedExcess {sdk providers parent input scope era commitments sprout completed child}
    (tail : CompletionExceptSigops sdk scope sprout completed child) (prep : Preparation parent input scope)
    (frame : DecisionFrame sdk parent input era commitments) (selected : StartupSelection sdk providers)
    (schedule : SigopsSchedule providers scope)
    (excess : Zcash.Types.maxBlockSigops < (sigopsPlan scope).total) :
    LateInvalid sdk providers parent input (.finish (.completion .sigops)) := by
  let eraOk := frame.eraSupported prep
  let core : AuthorizationPrefix sdk parent input scope := ⟨prep,eraOk,⟨sprout,tail.sproutFrontiers⟩⟩
  have exactFold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared :=
    prep.original.binding.1.symm ▸ prep.original.binding.2.1.symm ▸ prep.fold
  let plan := tail.sproutFrontiers.planSource prep.original exactFold
  obtain ⟨inputSource,_,_⟩ := trees_of_source prep.original exactFold plan
    (sproutWriterParent_of_frontiers tail.sproutFrontiers) tail.note tail.sapling tail.inactive tail.history.localTree
  let auth := tail.authorization selected.saplingKey
  exact .sigops ⟨core,auth.action,inputSource,tail.rows selected.phgr selected.groth16,selected.proofRoute⟩
    selected.sapling (auth.sapling.realize prep.original prep.fold prep.transactions) (schedule.excess excess)

/-- Conditional facts about the original post-preparation stages. This admits
preparation failures without demanding a fictitious later scope. On a prepared
scope it admits both results of the *derived* count decision, rather than
supplying a positive/negative case judgment. -/
def SigopsDecisionSupply (sdk : Ed25519Deployment) (p : Providers) (parent : State) (input : Input) : Prop :=
  ∀ scope, Preparation parent input scope → SigopsSchedule p scope ∧
    ∃ sprout completion child, CompletionExceptSigops sdk scope sprout completion child

/-- At the independently supported scope the admission question is decided
at preparation and, only when reached, at the exact original sigops count. -/
theorem LocalDecisionDomain.noAllowed_iff {sdk providers parent input era commitments}
    (domain : LocalDecisionDomain sdk parent input era commitments)
    (tail : SigopsDecisionSupply sdk providers parent input) :
    (¬ ∃ child, Allowed sdk parent input child) ↔
      (¬ ∃ scope, Preparation parent input scope) ∨
        ∃ scope, Preparation parent input scope ∧ Zcash.Types.maxBlockSigops < (sigopsPlan scope).total := by
  constructor
  · intro no
    by_cases prepared : ∃ scope, Preparation parent input scope
    · obtain ⟨scope,prep⟩ := prepared
      refine .inr ⟨scope,prep,Nat.lt_of_not_ge ?_⟩
      intro count
      obtain ⟨_,_,_,child,cert⟩ := tail scope prep
      exact no ⟨child,cert.allowed prep (domain.toDecisionFrame.eraSupported prep) count⟩
    · exact .inl prepared
  · rintro (unprepared | ⟨scope,prep,excess⟩)
    · rintro ⟨child,allowed⟩
      obtain ⟨scope,passed,_⟩ := allowed.preparation
      exact unprepared ⟨scope,passed⟩
    · exact prep.noAllowed_of_excess_sigops excess

/-- The two old history rules compare the original header to the
activation sentinel or the retained parent's root. Neither depends on
which valid note-tree result or final completion is used. Missing parent
history is intentionally not a mismatch. -/
inductive RetainedCommitmentMismatch (prepared : Zcash.Validation.Historical.Prepared) : Prop where
  | activation : prepared.effective.headerRoot = .activationZero →
      prepared.block.commitment ≠ Zcash.Types.Hash32.zero → RetainedCommitmentMismatch prepared
  | retained {history} : prepared.effective.headerRoot = .parentHistory →
      prepared.before.history = some history → prepared.block.commitment ≠ history.root →
      RetainedCommitmentMismatch prepared

/-- The expected value of a supported old history rule, without claiming
that the submitted header agrees with it. -/
inductive RetainedCommitmentTarget (prepared : Zcash.Validation.Historical.Prepared) : Zcash.Types.Hash32 → Prop where
  | activation : prepared.effective.headerRoot = .activationZero →
      RetainedCommitmentTarget prepared Zcash.Types.Hash32.zero
  | retained {history} : prepared.effective.headerRoot = .parentHistory →
      prepared.before.history = some history → RetainedCommitmentTarget prepared history.root

theorem RetainedCommitmentTarget.check {prepared root}
    (target : RetainedCommitmentTarget prepared root) (sapling combined) :
    expectedCommitment prepared sapling combined = decide (prepared.block.commitment = root) := by
  cases target with
  | activation rule => simp [expectedCommitment, rule, Zcash.Commitments.Historical.HeaderRoot.accepts]
  | retained rule kept => simp [expectedCommitment, rule, Zcash.Commitments.Historical.HeaderRoot.accepts, kept]

theorem RetainedCommitmentTarget.cases_of_original {prepared root}
    (target : RetainedCommitmentTarget prepared root) :
    (∀ sapling combined, expectedCommitment prepared sapling combined = true) ∨
      RetainedCommitmentMismatch prepared := by
  by_cases same : prepared.block.commitment = root
  · exact .inl (fun sapling combined => by rw [target.check]; exact decide_eq_true same)
  · right
    cases target with
    | activation rule => exact .activation rule same
    | retained rule kept => exact .retained rule kept same

theorem RetainedCommitmentMismatch.mismatch {prepared} (bad : RetainedCommitmentMismatch prepared) (root) :
    WorkerCompletion.OriginalCommitmentMismatch prepared root := by
  apply WorkerCompletion.OriginalCommitmentMismatch.of_check (combined := none)
  · cases bad with
    | activation rule _ | retained rule _ _ => rw [rule]; decide
  · intro rule
    cases bad with
    | activation selected _ => rw [selected] at rule; cases rule
    | retained _ kept _ => simp [kept]
  · cases bad with
    | activation rule wrong => simp [expectedCommitment, rule, Zcash.Commitments.Historical.HeaderRoot.accepts, wrong]
    | retained rule kept wrong =>
      simp [expectedCommitment, rule, Zcash.Commitments.Historical.HeaderRoot.accepts, kept, wrong]

/-- Every allowed completion must satisfy the original commitment, even if
its Sapling frontier or recovered outputs are left existential. -/
theorem Preparation.noAllowed_of_retained_commitment {sdk parent input scope}
    (prep : Preparation parent input scope) (bad : RetainedCommitmentMismatch scope.prepared) :
    ¬ ∃ child, Allowed sdk parent input child := by
  rintro ⟨child,other,sprout,completed,edge⟩
  cases prep.eq edge.preparation
  have passed := edge.installed.2.2.2.1.checked
  rw [(bad.mismatch completed.sapling.root).check.1] at passed
  cases passed

/-- Only the stages strictly prior to the original commitment comparison
are needed. History hashing and all installation, funding, and balance
rules are absent. The exact prefix count is kept rather than replaced by
a zero-count completion. -/
def BeforeCommitmentSchedule (p : Providers) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ (rows : LocalOriginalRows.Realization p scope) (ready : MixedBlockValidation.SproutReady scope)
    (job noteJob : Nat), MixedBlockValidation.prepareSprout scope = .ok ready →
    job < HistoryStaged.jobBound → noteJob < NoteTree.Wire.jobBound →
    ∃ (completed : Completion) (prior : WorkerCompletion.BeforeHistory Concrete p.receiptMode job noteJob
        scope rows.finishedRows ready completed),
      completed.sigops = (sigopsPlan scope).total ∧
        prior.header.combined.all (fun value => completed.blockCommitment == some value) = true

/-- The selected original comparison rejects before either history or
installer work, even with an ordinary sigops count. No completion or
authorization after that guard is postulated. -/
theorem BeforeCommitmentSchedule.retainedMismatch {sdk p parent input scope phgr groth keys}
    (schedule : BeforeCommitmentSchedule p scope)
    (earlier : LatePrefix sdk p parent input scope phgr groth)
    (selected : p.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (bad : RetainedCommitmentMismatch scope.prepared) :
    LateInvalid sdk p parent input (.finish (.completion .commitment)) := by
  refine .finalization earlier selected sapling ⟨.inl rfl, ?_⟩
  intro rows ready job noteJob sprouted historyABI noteABI
  obtain ⟨completed,prior,_,agreement⟩ := schedule rows ready job noteJob sprouted historyABI noteABI
  exact ⟨completed,prior,.commitment agreement (bad.mismatch completed.sapling.root)⟩

/-- Decide this reached, independently selected late gate. Passing it is
not a valid/invalid classification for the rest of the block. The rejecting
side identifies the original failure and independently excludes all
possible source successors. -/
theorem BeforeCommitmentSchedule.retainedCases {sdk p parent input scope phgr groth keys root}
    (schedule : BeforeCommitmentSchedule p scope)
    (earlier : LatePrefix sdk p parent input scope phgr groth)
    (selected : p.localSapling = some keys) (sapling : SaplingGroth16.Source keys scope)
    (target : RetainedCommitmentTarget scope.prepared root) :
    (∀ saplingRoot combined, expectedCommitment scope.prepared saplingRoot combined = true) ∨
      (LateInvalid sdk p parent input (.finish (.completion .commitment)) ∧
        ¬ ∃ child, Allowed sdk parent input child) := by
  rcases target.cases_of_original with passed | bad
  · exact .inl passed
  · exact .inr ⟨schedule.retainedMismatch earlier selected sapling bad,
      earlier.prior.preparation.noAllowed_of_retained_commitment bad⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
